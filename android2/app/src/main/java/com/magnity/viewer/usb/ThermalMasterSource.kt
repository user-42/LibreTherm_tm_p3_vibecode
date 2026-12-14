package com.magnity.viewer.usb

import android.content.Context
import android.hardware.usb.UsbConstants
import android.hardware.usb.UsbDevice
import android.hardware.usb.UsbDeviceConnection
import android.hardware.usb.UsbEndpoint
import android.hardware.usb.UsbInterface
import android.hardware.usb.UsbManager
import android.util.Log
import kotlin.math.pow
import kotlin.math.roundToInt

/**
 * Thermal Master P3 (256x192) / P1 (160x120): vendor-class USB (not UVC), no vendor SDK.
 * Protocol as implemented in github.com/ferrolho/thermal-master-viewer (web/js/usb.js,
 * Apache-2.0), based on jvdillon/p3-ir-camera.
 *
 * A frame is a 12-byte marker, (2h+2) x w little-endian u16 words, a 12-byte marker.
 * Temperatures are the last h rows, in 1/64 K. Low gain is not offered: jvdillon reports
 * wrong readings in it on a P3 firmware.
 */
class ThermalMasterSource(val device: UsbDevice) : ThermalSource {

    companion object {
        private const val TAG = "ThermalMaster"
        private const val VID = 0x3474
        private const val PID_P3 = 0x45A2
        private const val PID_P1 = 0x45C2
        private const val MARKER = 12
        private const val CHUNK = 16384
        private const val TIMEOUT_MS = 1000
        /** Assumed temperature of the surroundings for the emissivity correction. */
        private const val REFLECTED_K = 296.15

        fun isKnown(device: UsbDevice): Boolean =
            device.vendorId == VID && (device.productId == PID_P3 || device.productId == PID_P1)
    }

    private val p1 = device.productId == PID_P1
    override val kind = if (p1) "tm-p1" else "tm-p3"
    override val width = if (p1) 160 else 256
    override val height = if (p1) 120 else 192
    override val fps = 25
    /** P3: 40 deg across 256 px = 128 / tan(20 deg). For the P1 an unverified guess. */
    override val focalPx = if (p1) 220f else 351.7f
    @Volatile override var frameCount = 0L; private set
    override val frameSignal = FrameSignal()

    private var conn: UsbDeviceConnection? = null
    private var ctrlIf: UsbInterface? = null
    private var streamIdle: UsbInterface? = null
    private var streamOn: UsbInterface? = null
    private var epIn: UsbEndpoint? = null
    private val cmdLock = Any()

    @Volatile private var running = false
    private var reader: Thread? = null
    @Volatile private var latest: IntArray? = null
    /** raw (1/64 K) -> milli-C at the current emissivity. */
    @Volatile private var lut = buildLut(1f)
    @Volatile private var resyncs = 0L

    override fun open(context: Context, onCaliProgress: (Int) -> Unit) {
        val usb = context.getSystemService(Context.USB_SERVICE) as UsbManager
        check(usb.hasPermission(device)) { "no USB permission" }
        // alternate settings show up as separate UsbInterface entries with the same id
        val all = (0 until device.interfaceCount).map { device.getInterface(it) }
        val ctrl = all.first { it.id == 0 }
        val idle = all.first { it.id == 1 && it.alternateSetting == 0 }
        val on = all.first { it.id == 1 && it.alternateSetting == 1 }
        epIn = (0 until on.endpointCount).map { on.getEndpoint(it) }.first {
            it.direction == UsbConstants.USB_DIR_IN && it.type == UsbConstants.USB_ENDPOINT_XFER_BULK
        }
        val c = usb.openDevice(device) ?: throw RuntimeException("openDevice failed")
        conn = c
        ctrlIf = ctrl; streamIdle = idle; streamOn = on
        if (!c.claimInterface(ctrl, true) || !c.claimInterface(idle, true)) {
            close()
            throw RuntimeException("claimInterface failed")
        }
    }

    // ---- commands ------------------------------------------------------------

    /** 18 bytes: type big-endian, the rest little-endian, CRC16-CCITT over 16. */
    private fun command(type: Int, param: Int, register: Int, respLen: Int): ByteArray {
        val b = ByteArray(18)
        fun le(at: Int, v: Int) { b[at] = v.toByte(); b[at + 1] = (v shr 8).toByte() }
        b[0] = (type shr 8).toByte(); b[1] = type.toByte()
        le(2, param); le(4, register); le(12, respLen)
        var crc = 0
        for (i in 0 until 16) {
            crc = crc xor ((b[i].toInt() and 0xff) shl 8)
            repeat(8) {
                crc = (if (crc and 0x8000 != 0) (crc shl 1) xor 0x1021 else crc shl 1) and 0xffff
            }
        }
        le(16, crc)
        return b
    }

    private fun control(dir: Int, request: Int, data: ByteArray) {
        val c = conn ?: throw IllegalStateException("camera not open")
        val r = c.controlTransfer(dir or UsbConstants.USB_TYPE_VENDOR or 0x01 /* interface */,
            request, 0, 0, data, data.size, TIMEOUT_MS)
        if (r < 0) throw RuntimeException("control transfer 0x%02x failed".format(request))
    }

    /** send -> status, plus response -> status when the command returns data. */
    private fun run(type: Int, param: Int, register: Int, respLen: Int) = synchronized(cmdLock) {
        control(UsbConstants.USB_DIR_OUT, 0x20, command(type, param, register, respLen))
        control(UsbConstants.USB_DIR_IN, 0x22, ByteArray(1))
        if (respLen > 0) {
            control(UsbConstants.USB_DIR_IN, 0x21, ByteArray(respLen))
            control(UsbConstants.USB_DIR_IN, 0x22, ByteArray(1))
        }
    }

    private fun startCommand() = run(0x012F, 0x0081, 0, 1)

    // ---- streaming -----------------------------------------------------------

    /** The sleeps are required: without them the camera never sends a frame. */
    override fun start() {
        val c = conn ?: throw IllegalStateException("camera not open")
        val ep = epIn ?: throw IllegalStateException("no endpoint")
        run(0x012F, 0x0041, 1, 0)            // high gain
        startCommand()
        Thread.sleep(1000)
        check(c.setInterface(streamOn!!)) { "setInterface failed" }
        c.controlTransfer(UsbConstants.USB_DIR_OUT or UsbConstants.USB_TYPE_VENDOR,
            0xEE, 0, 1, null, 0, TIMEOUT_MS)
        Thread.sleep(2000)
        c.bulkTransfer(ep, ByteArray(CHUNK), CHUNK, TIMEOUT_MS)
        startCommand()
        running = true
        reader = Thread({ readLoop(c, ep) }, "tm-reader").also { it.start() }
    }

    private fun readLoop(c: UsbDeviceConnection, ep: UsbEndpoint) {
        val rows = 2 * height + 2
        val total = 2 * rows * width + 2 * MARKER
        val frame = ByteArray(total)
        val chunk = ByteArray(CHUNK)
        val first = MARKER + 2 * (height + 2) * width
        var pos = 0
        while (running) {
            val n = c.bulkTransfer(ep, chunk, CHUNK, TIMEOUT_MS)
            if (n <= 0) { pos = 0; Thread.sleep(2); continue }
            val end = pos + n
            // a frame ends with a lone 12-byte transfer; anything else is out of step
            if ((n == MARKER && end < total) || (end >= total && n != MARKER) || end > total) {
                pos = 0; resyncs++; continue
            }
            chunk.copyInto(frame, pos, 0, n)
            pos = end
            if (pos < total) continue
            pos = 0
            if ((2 until 6).any { frame[it] != frame[total - MARKER + it] }) { resyncs++; continue }
            val table = lut
            val out = IntArray(width * height)
            var o = first
            for (i in out.indices) {
                val raw = (frame[o].toInt() and 0xff) or ((frame[o + 1].toInt() and 0xff) shl 8)
                out[i] = table[raw]
                o += 2
            }
            latest = out
            frameCount++
            frameSignal.post()
        }
    }

    override fun stop() {
        running = false
        reader?.join(2L * TIMEOUT_MS)
        reader = null
        val c = conn ?: return
        streamIdle?.let { c.setInterface(it) }
    }

    override fun close() {
        runCatching { stop() }.onFailure { Log.w(TAG, "stop failed", it) }
        conn?.let { c ->
            streamIdle?.let { c.releaseInterface(it) }
            ctrlIf?.let { c.releaseInterface(it) }
            c.close()
        }
        conn = null
        latest = null
    }

    // ---- the rest of ThermalSource -------------------------------------------

    override fun getTemperatureData(): IntArray? = latest

    override fun sensorTemp(): Int? = null

    /** Done on the phone (Stefan-Boltzmann), nothing is written to the camera. */
    override fun setEmissivity(e: Float): Boolean {
        lut = buildLut(e.coerceIn(0.1f, 1f))
        return true
    }

    private fun buildLut(e: Float): IntArray {
        val reflected = (1.0 - e) * REFLECTED_K.pow(4)
        return IntArray(65536) { raw ->
            var k = raw / 64.0
            if (e < 0.999f) k = ((k.pow(4) - reflected) / e).coerceAtLeast(0.0).pow(0.25)
            ((k - 273.15) * 1000).roundToInt()
        }
    }

    override fun triggerFfc(): Boolean =
        runCatching { run(0x0136, 0x0043, 0, 0) }.isSuccess

    override fun diag(): String = "$kind frames=$frameCount resyncs=$resyncs"
}
