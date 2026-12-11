import { type ChildProcessWithoutNullStreams, spawn } from "node:child_process"
import { existsSync } from "node:fs"
import { resolve as resolvePath } from "node:path"
import { StringDecoder } from "node:string_decoder"

export const DEFAULT_HADAL_ORACLE_BIN = resolvePath(
	import.meta.dirname,
	"../../../hadal/build/dev/tests/grammar/engine_oracle_grammar"
)

export function resolveHadalOracleBin(overridePath?: string): string {
	return overridePath ?? process.env["HADAL_ORACLE_BIN"] ?? DEFAULT_HADAL_ORACLE_BIN
}

export function isHadalOracleAvailable(overridePath?: string): boolean {
	return existsSync(resolveHadalOracleBin(overridePath))
}

export interface HadalOracleRequest {
	readonly lark: string
	readonly inputs: readonly string[]
	readonly tape?: boolean
}

export interface HadalOracleInputResult {
	readonly accepted: boolean
	readonly tapeBase64?: string
}

export type HadalOracleResponse =
	| {
			readonly compiled: true
			readonly sha256: string
			readonly results: readonly HadalOracleInputResult[]
	  }
	| {
			readonly compiled: false
			readonly code: string
			readonly message: string
	  }

export interface DecodedHdt1Tape {
	readonly magic: string
	readonly flags: number
	readonly unambiguous: boolean
	readonly sha256Hex: string
	readonly eventCount: number
	/** Raw 4-word event stream (`eventCount * 4` u32s) suitable for `evalTape()`. */
	readonly events: Uint32Array
	/** Full header + events `Uint32Array` (`11 + eventCount * 4` u32s). */
	readonly fullWords: Uint32Array
}

const HDT1_HEADER_BYTES = 44
const HDT1_RECORD_BYTES = 16

/** Decodes a base64 `"HDT1"` Derivation Tape returned by `hadal` into header metadata + raw event words. */
export function decodeHdt1Base64(tapeBase64: string): DecodedHdt1Tape {
	const buf = Buffer.from(tapeBase64, "base64")
	if (buf.length < HDT1_HEADER_BYTES) {
		throw new Error(`HDT1 tape too short: ${buf.length} bytes`)
	}
	const magic = buf.subarray(0, 4).toString("ascii")
	if (magic !== "HDT1") {
		throw new Error(`Invalid HDT1 magic: ${JSON.stringify(magic)}`)
	}
	const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength)
	const flags = view.getUint32(4, true)
	const sha256Hex = buf.subarray(8, 40).toString("hex")
	const eventCount = view.getUint32(40, true)
	const expectedBytes = HDT1_HEADER_BYTES + eventCount * HDT1_RECORD_BYTES
	if (buf.length !== expectedBytes) {
		throw new Error(`HDT1 tape length mismatch: got ${buf.length}, expected ${expectedBytes}`)
	}

	const eventWordCount = eventCount * 4
	const events = new Uint32Array(eventWordCount)
	for (let i = 0; i < eventWordCount; i += 1) {
		events[i] = view.getUint32(HDT1_HEADER_BYTES + i * 4, true)
	}

	const fullWordCount = 11 + eventWordCount
	const fullWords = new Uint32Array(fullWordCount)
	for (let i = 0; i < fullWordCount; i += 1) {
		fullWords[i] = view.getUint32(i * 4, true)
	}

	return {
		magic,
		flags,
		unambiguous: (flags & 1) !== 0,
		sha256Hex,
		eventCount,
		events,
		fullWords
	}
}

interface PendingQuery {
	readonly resolve: (res: HadalOracleResponse) => void
	readonly reject: (err: Error) => void
}

/**
 * Persistent NDJSON subprocess client for `hadal`'s live C++26 `engine_oracle_grammar` binary.
 * Reuses a single spawned process across hundreds of batch queries via line-buffered stdin/stdout.
 */
export class HadalOracle {
	private readonly binaryPath: string
	private child: ChildProcessWithoutNullStreams | null = null
	private readonly decoder = new StringDecoder("utf8")
	private lineBuffer = ""
	private stderrTail = ""
	private readonly pending: PendingQuery[] = []
	private closed = false

	constructor(binaryPath?: string) {
		this.binaryPath = resolveHadalOracleBin(binaryPath)
	}

	static isAvailable(binaryPath?: string): boolean {
		return isHadalOracleAvailable(binaryPath)
	}

	isAvailable(): boolean {
		return existsSync(this.binaryPath)
	}

	private ensureStarted(): ChildProcessWithoutNullStreams {
		if (this.closed) {
			throw new Error("HadalOracle has already been closed")
		}
		if (this.child !== null) {
			return this.child
		}
		if (!existsSync(this.binaryPath)) {
			throw new Error(`hadal oracle binary not found at ${this.binaryPath}`)
		}

		const proc = spawn(this.binaryPath, [], {
			stdio: ["pipe", "pipe", "pipe"]
		})
		this.child = proc

		proc.stdout.on("data", (chunk: Buffer) => {
			this.lineBuffer += this.decoder.write(chunk)
			let nlIdx = this.lineBuffer.indexOf("\n")
			while (nlIdx >= 0) {
				const rawLine = this.lineBuffer.slice(0, nlIdx).trim()
				this.lineBuffer = this.lineBuffer.slice(nlIdx + 1)
				if (rawLine.length > 0) {
					this.handleResponseLine(rawLine)
				}
				nlIdx = this.lineBuffer.indexOf("\n")
			}
		})

		proc.stderr.on("data", (chunk: Buffer) => {
			this.stderrTail += chunk.toString("utf8")
			if (this.stderrTail.length > 4096) {
				this.stderrTail = this.stderrTail.slice(-4096)
			}
		})

		proc.on("error", (err) => {
			this.failAllPending(new Error(`hadal oracle process error: ${err.message}`))
			this.child = null
		})

		proc.on("close", (code, signal) => {
			const tail = this.decoder.end().trim()
			if (tail.length > 0) {
				this.lineBuffer += tail
				const rem = this.lineBuffer.trim()
				this.lineBuffer = ""
				if (rem.length > 0) {
					this.handleResponseLine(rem)
				}
			}
			this.child = null
			if (this.pending.length > 0) {
				const detail = this.stderrTail.trim()
				const suffix = detail.length > 0 ? ` (stderr: ${detail})` : ""
				this.failAllPending(
					new Error(
						`hadal oracle exited unexpectedly (code=${String(code)}, signal=${String(signal)})${suffix}`
					)
				)
			}
		})

		return proc
	}

	private handleResponseLine(line: string): void {
		const next = this.pending.shift()
		if (next === undefined) return
		try {
			const parsed = JSON.parse(line) as HadalOracleResponse
			next.resolve(parsed)
		} catch (err) {
			const msg = err instanceof Error ? err.message : String(err)
			next.reject(new Error(`Failed to parse hadal oracle JSON (${msg}): ${line.slice(0, 200)}`))
		}
	}

	private failAllPending(err: Error): void {
		while (this.pending.length > 0) {
			const next = this.pending.shift()
			next?.reject(err)
		}
	}

	query(request: HadalOracleRequest): Promise<HadalOracleResponse> {
		const proc = this.ensureStarted()
		const payload = `${JSON.stringify({
			lark: request.lark,
			inputs: request.inputs,
			tape: request.tape ?? false
		})}\n`

		return new Promise<HadalOracleResponse>((resolve, reject) => {
			this.pending.push({ resolve, reject })
			proc.stdin.write(payload, "utf8", (err) => {
				if (err !== null && err !== undefined) {
					const idx = this.pending.findIndex((p) => p.resolve === resolve)
					if (idx >= 0) {
						this.pending.splice(idx, 1)
					}
					reject(new Error(`Failed writing to hadal oracle stdin: ${err.message}`))
				}
			})
		})
	}

	async close(): Promise<void> {
		this.closed = true
		const proc = this.child
		if (proc === null) {
			return
		}
		this.child = null
		await new Promise<void>((resolve) => {
			let settled = false
			const finish = (): void => {
				if (settled) return
				settled = true
				resolve()
			}
			const timer = setTimeout(() => {
				proc.kill("SIGTERM")
				finish()
			}, 2000)
			timer.unref()
			proc.once("close", () => {
				clearTimeout(timer)
				finish()
			})
			proc.stdin.end()
		})
	}
}
