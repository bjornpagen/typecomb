// Freestanding idris2ts-compatible Wasm64 + SIMD128 host (zero external runtime deps).
import { asObjectRecord, asWasmExportFn } from "./internal/erased.ts"

export type IdrcShape = string | { readonly list: IdrcShape } | { readonly maybe: IdrcShape }
export interface IdrcField {
	readonly name: string
	readonly type: IdrcShape
}
export interface IdrcConstructor {
	readonly name: string
	readonly fields: readonly IdrcField[]
}
export interface IdrcDefinition {
	readonly name: string
	readonly constructors: readonly [IdrcConstructor, ...IdrcConstructor[]]
}
export interface IdrcOperation {
	readonly name: string
	readonly id: number
	readonly args: readonly IdrcField[]
	readonly result: IdrcShape
	readonly failure?: IdrcShape
}
export interface IdrcContract {
	readonly module: string
	readonly types: readonly IdrcDefinition[]
	readonly operations: readonly IdrcOperation[]
}
export type IdrisCallResult =
	| { readonly _tag: "Ok"; readonly value: unknown }
	| { readonly _tag: "Refused"; readonly error: unknown }
export interface IdrisModuleInstance {
	readonly contract: IdrcContract
	readonly contractSha256: string
	readonly closed: boolean
	call(opName: string, ...args: readonly unknown[]): IdrisCallResult
	close(): void
	[Symbol.dispose](): void
}
export interface LoadIdrisModuleOptions {
	readonly expectedSha256?: string
	readonly signal?: AbortSignal
}
export type WasmModuleSource = WebAssembly.Module | Uint8Array | ArrayBuffer | URL | string

/** Pinned SHA-256 of the bundled `Typecomb.Wasm.Kernel` IDRC v1 contract section. */
export const KERNEL_CONTRACT_SHA256 =
	"cf6f479126f419788547ce61af5ff579ea1c2428167f01fc19ba1e85925ef9cb"

const SCALARS: readonly (string | undefined)[] = [
	"Unit",
	"Bool",
	"Int",
	"Int8",
	"Int16",
	"Int32",
	"Int64",
	"Bits8",
	"Bits16",
	"Bits32",
	"Bits64",
	"Double",
	"String",
	undefined,
	undefined,
	undefined,
	"Bytes"
]
const UTF8_DEC = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true })
const UTF8_ENC = new TextEncoder()
const isRecordDef = (d: IdrcDefinition): boolean =>
	d.constructors.length === 1 && d.constructors[0].fields.length !== 0

function distinct<T extends { readonly name: string }>(
	xs: readonly T[],
	key: (x: T) => string | number = (x) => x.name
): readonly T[] {
	const seen = new Set<string | number>()
	for (const x of xs) {
		const k = key(x)
		if (!x.name || seen.has(k)) throw new Error(`Duplicate IDRC entry "${x.name}"`)
		seen.add(k)
	}
	return xs
}

function sectionReader(bytes: Uint8Array, fmt: string) {
	let i = 0
	const bad = (msg: string): never => {
		throw new Error(`${fmt}@${i}: ${msg}`)
	}
	const byte = (): number => bytes[i++] ?? bad("truncated")
	const u32 = (): number => {
		let n = 0
		for (let sh = 0; ; sh += 7) {
			const p = byte()
			if ((sh === 28 && p > 15) || (sh > 0 && p === 0)) bad("invalid u32")
			n += (p & 127) * 2 ** sh
			if (p < 128) return n
		}
	}
	const text = (): string => {
		const n = u32()
		if (n > bytes.length - i) bad("truncated text")
		const s = UTF8_DEC.decode(bytes.subarray(i, i + n))
		i += n
		return s
	}
	return {
		bad,
		byte,
		u32,
		text,
		list: <T>(fn: () => T): T[] => Array.from({ length: u32() }, fn),
		pos: () => i
	}
}

function oneSection(mod: WebAssembly.Module, name: string): ArrayBuffer {
	const secs = WebAssembly.Module.customSections(mod, name)
	if (secs.length !== 1 || secs[0] === undefined) throw new Error(`Expected one "${name}" section`)
	return secs[0]
}

/** Validates Wasm64 + SIMD128 freestanding invariants and returns raw `idris2ts` section bytes. */
export function extractIdrcSection(mod: WebAssembly.Module): ArrayBuffer {
	if (WebAssembly.Module.imports(mod).length !== 0) throw new TypeError("Unexpected Wasm imports")
	const raw = new Uint8Array(oneSection(mod, "target_features"))
	const r = sectionReader(raw, "target_features")
	const feats = new Map<string, boolean>(
		r.list(() => {
			const f = r.byte()
			if (f !== 43 && f !== 45) r.bad("invalid feature flag")
			return [r.text(), f === 43]
		})
	)
	if (r.pos() !== raw.length) r.bad("trailing data")
	if (!feats.get("memory64") || !feats.get("simd128")) r.bad("expected +memory64 and +simd128")
	return oneSection(mod, "idris2ts")
}

/** Parses an `IDRC` v1 release custom section into its typed contract schema. */
export function parseIdrcSection(sectionBytes: ArrayBuffer): IdrcContract {
	const bytes = new Uint8Array(sectionBytes)
	const r = sectionReader(bytes, "IDRC")
	if (r.byte() !== 73 || r.byte() !== 68 || r.byte() !== 82 || r.byte() !== 67) r.bad("bad magic")
	if (r.byte() !== 1 || r.byte() !== 0) r.bad("unsupported IDRC version/kind")
	const shape = (): IdrcShape => {
		const tag = r.byte()
		if (tag === 13) return { list: shape() }
		if (tag === 14) return { maybe: shape() }
		if (tag === 15) {
			const ref = r.text()
			if (!ref.includes(".")) r.bad("unqualified type ref")
			return ref
		}
		return SCALARS[tag] ?? r.bad("unsupported shape")
	}
	const fields = (): readonly IdrcField[] =>
		distinct(r.list(() => ({ name: r.text(), type: shape() })))
	const op = (): IdrcOperation => {
		const base = { name: r.text(), id: r.u32(), args: fields(), result: shape() }
		const fl = r.byte()
		if (fl !== 0 && fl !== 1) r.bad("invalid presence tag")
		return fl === 1 ? { ...base, failure: shape() } : base
	}
	const defn = (): IdrcDefinition => {
		const name = r.text()
		const ctors = distinct(r.list(() => ({ name: r.text(), fields: fields() })))
		const first = ctors[0]
		if (first === undefined) return r.bad("empty data type")
		const d: IdrcDefinition = { name, constructors: [first, ...ctors.slice(1)] }
		if (!isRecordDef(d) && d.constructors.some((c) => c.fields.some((f) => f.name === "_tag"))) {
			throw new Error(`${d.name} reserves _tag`)
		}
		return d
	}
	const moduleName = r.text()
	const operations = distinct(r.list(op))
	if (!moduleName || operations.length === 0) r.bad("empty interface")
	distinct(operations, (o) => o.id)
	const types = distinct(r.list(defn))
	if (r.pos() !== bytes.length) r.bad("trailing contract data")
	return { module: moduleName, operations, types }
}

class WireWriter {
	view = new DataView(new ArrayBuffer(64))
	pos = 0
	take(sz: number): number {
		const start = this.pos
		this.pos += sz
		if (!Number.isSafeInteger(this.pos)) throw new RangeError("Input exceeds JS memory")
		if (this.pos > this.view.byteLength) {
			const buf = new Uint8Array(Math.max(this.pos, this.view.byteLength * 2))
			buf.set(new Uint8Array(this.view.buffer))
			this.view = new DataView(buf.buffer)
		}
		return start
	}
	u8(x: number): void {
		const i = this.take(1)
		this.view.setUint8(i, x)
	}
	u32(x: number): void {
		const i = this.take(4)
		this.view.setUint32(i, x, true)
	}
	writeBytes(b: Uint8Array): void {
		this.u32(b.length)
		const i = this.take(b.length)
		new Uint8Array(this.view.buffer, i, b.length).set(b)
	}
	bytes(): Uint8Array {
		return new Uint8Array(this.view.buffer, 0, this.pos)
	}
}

class WireReader {
	readonly view: DataView
	pos = 0
	constructor(view: DataView) {
		this.view = view
	}
	take(sz: number): number {
		const start = this.pos
		this.pos += sz
		if (this.pos > this.view.byteLength) throw new RangeError("Truncated wire result")
		return start
	}
	u8(): number {
		return this.view.getUint8(this.take(1))
	}
	u32(): number {
		return this.view.getUint32(this.take(4), true)
	}
	readBytes(): Uint8Array {
		const n = this.u32()
		return new Uint8Array(this.view.buffer, this.view.byteOffset + this.take(n), n).slice()
	}
}

interface WireCodec {
	readonly write: (w: WireWriter, x: unknown) => void
	readonly read: (r: WireReader) => unknown
}

const numCodec = (
	sz: number,
	lo: number,
	hi: number,
	put: (v: DataView, i: number, x: number) => void,
	get: (v: DataView, i: number) => number
): WireCodec => ({
	write(w, x) {
		if (typeof x !== "number" || !Number.isInteger(x) || x < lo || x > hi)
			throw new RangeError(`Expected int in [${lo}, ${hi}]`)
		const i = w.take(sz)
		put(w.view, i, x)
	},
	read: (r) => get(r.view, r.take(sz))
})

const bigCodec = (
	lo: bigint,
	hi: bigint,
	put: (v: DataView, i: number, x: bigint) => void,
	get: (v: DataView, i: number) => bigint
): WireCodec => ({
	write(w, x) {
		if (typeof x !== "bigint" || x < lo || x > hi)
			throw new RangeError(`Expected bigint in [${lo}, ${hi}]`)
		const i = w.take(8)
		put(w.view, i, x)
	},
	read: (r) => get(r.view, r.take(8))
})

const BYTES_CODEC: WireCodec = {
	write(w, x) {
		if (!(x instanceof Uint8Array)) throw new TypeError("Expected Uint8Array")
		w.writeBytes(x)
	},
	read: (r) => r.readBytes()
}

const PRIMITIVES: ReadonlyMap<string, WireCodec> = new Map<string, WireCodec>([
	[
		"Unit",
		{
			write: (_w, x) => {
				if (x !== undefined) throw new TypeError("Expected undefined")
			},
			read: () => undefined
		}
	],
	[
		"Bool",
		{
			write: (w, x) => {
				if (typeof x !== "boolean") throw new TypeError("Expected boolean")
				w.u8(x ? 1 : 0)
			},
			read: (r) => {
				const t = r.u8()
				if (t > 1) throw new TypeError("Invalid bool")
				return t === 1
			}
		}
	],
	["Bytes", BYTES_CODEC],
	[
		"String",
		{
			write: (w, x) => {
				if (typeof x !== "string" || !x.isWellFormed()) throw new TypeError("Expected string")
				w.writeBytes(UTF8_ENC.encode(x))
			},
			read: (r) => UTF8_DEC.decode(r.readBytes())
		}
	],
	[
		"Bits8",
		numCodec(
			1,
			0,
			255,
			(v, i, x) => v.setUint8(i, x),
			(v, i) => v.getUint8(i)
		)
	],
	[
		"Int8",
		numCodec(
			1,
			-128,
			127,
			(v, i, x) => v.setInt8(i, x),
			(v, i) => v.getInt8(i)
		)
	],
	[
		"Bits16",
		numCodec(
			2,
			0,
			65535,
			(v, i, x) => v.setUint16(i, x, true),
			(v, i) => v.getUint16(i, true)
		)
	],
	[
		"Int16",
		numCodec(
			2,
			-32768,
			32767,
			(v, i, x) => v.setInt16(i, x, true),
			(v, i) => v.getInt16(i, true)
		)
	],
	[
		"Bits32",
		numCodec(
			4,
			0,
			0xffff_ffff,
			(v, i, x) => v.setUint32(i, x, true),
			(v, i) => v.getUint32(i, true)
		)
	],
	[
		"Int32",
		numCodec(
			4,
			-2147483648,
			2147483647,
			(v, i, x) => v.setInt32(i, x, true),
			(v, i) => v.getInt32(i, true)
		)
	],
	[
		"Int",
		bigCodec(
			-(1n << 63n),
			(1n << 63n) - 1n,
			(v, i, x) => v.setBigInt64(i, x, true),
			(v, i) => v.getBigInt64(i, true)
		)
	],
	[
		"Int64",
		bigCodec(
			-(1n << 63n),
			(1n << 63n) - 1n,
			(v, i, x) => v.setBigInt64(i, x, true),
			(v, i) => v.getBigInt64(i, true)
		)
	],
	[
		"Bits64",
		bigCodec(
			0n,
			(1n << 64n) - 1n,
			(v, i, x) => v.setBigUint64(i, x, true),
			(v, i) => v.getBigUint64(i, true)
		)
	],
	[
		"Double",
		{
			write: (w, x) => {
				if (typeof x !== "number") throw new TypeError("Expected double")
				const i = w.take(8)
				w.view.setFloat64(i, x, true)
			},
			read: (r) => r.view.getFloat64(r.take(8), true)
		}
	]
])

function readField(x: unknown, name: string): unknown {
	if (x === null || typeof x !== "object" || !Object.hasOwn(x, name))
		throw new TypeError(`Missing field "${name}"`)
	return asObjectRecord(x)[name]
}

interface CompiledOp {
	readonly id: number
	readonly name: string
	encode(args: readonly unknown[]): Uint8Array
	decode(status: number, view: DataView): IdrisCallResult
}

function buildCodecs(contract: IdrcContract): ReadonlyMap<string, CompiledOp> {
	const named = new Map<string, WireCodec>()
	const shape = (s: IdrcShape): WireCodec => {
		if (typeof s === "string") {
			const c = named.get(s) ?? PRIMITIVES.get(s)
			if (c === undefined) throw new TypeError(`Unknown wire type "${s}"`)
			return c
		}
		if ("list" in s) {
			if (s.list === "Bits8") return BYTES_CODEC
			if (s.list === "Bits32") {
				return {
					write(w, xs) {
						if (!Array.isArray(xs)) throw new TypeError("Expected list")
						w.u32(xs.length)
						for (let i = 0; i < xs.length; i += 1) {
							const x = xs[i]
							if (typeof x !== "number" || !Number.isInteger(x) || x < 0 || x > 0xffff_ffff)
								throw new RangeError("Expected Bits32")
							w.u32(x)
						}
					},
					read(r) {
						const len = r.u32()
						const start = r.take(len * 4)
						const out: number[] = []
						const dv = r.view
						for (let i = 0; i < len; i += 1) out.push(dv.getUint32(start + i * 4, true))
						return out
					}
				}
			}
			const item = shape(s.list)
			return {
				write(w, xs) {
					if (!Array.isArray(xs)) throw new TypeError("Expected list")
					w.u32(xs.length)
					for (const x of xs) item.write(w, x)
				},
				read: (r) => Array.from({ length: r.u32() }, () => item.read(r))
			}
		}
		const item = shape(s.maybe)
		return {
			write(w, x) {
				const tag = readField(x, "_tag")
				if (tag !== "Nothing" && tag !== "Just") throw new TypeError("Expected Nothing or Just")
				w.u8(tag === "Just" ? 1 : 0)
				if (tag === "Just") item.write(w, readField(x, "value"))
			},
			read(r) {
				const t = r.u8()
				if (t > 1) throw new TypeError("Invalid Maybe tag")
				return t === 1 ? { _tag: "Just", value: item.read(r) } : { _tag: "Nothing" }
			}
		}
	}
	for (const d of contract.types) {
		if (PRIMITIVES.has(d.name)) throw new TypeError(`Reserved wire type "${d.name}"`)
		named.set(d.name, {
			write: (w, x) => named.get(d.name)?.write(w, x),
			read: (r) => named.get(d.name)?.read(r)
		})
	}
	for (const d of contract.types) {
		const tagged = !isRecordDef(d)
		const variants = d.constructors.map((c) => ({
			name: c.name,
			slots: c.fields.map((f) => ({ name: f.name, codec: shape(f.type) }))
		}))
		named.set(d.name, {
			write(w, x) {
				const idx = tagged ? variants.findIndex((v) => v.name === readField(x, "_tag")) : 0
				const v = variants[idx]
				if (v === undefined) throw new TypeError(`Unknown constructor for ${d.name}`)
				if (tagged) w.u32(idx)
				for (const s of v.slots) s.codec.write(w, readField(x, s.name))
			},
			read(r) {
				const v = variants[tagged ? r.u32() : 0]
				if (v === undefined) throw new TypeError(`Unknown constructor for ${d.name}`)
				const out: Record<string, unknown> = tagged ? { _tag: v.name } : {}
				for (const s of v.slots) out[s.name] = s.codec.read(r)
				return out
			}
		})
	}
	const ops = new Map<string, CompiledOp>()
	for (const op of contract.operations) {
		const args = op.args.map((a) => shape(a.type))
		const res = shape(op.result)
		const fail = op.failure === undefined ? undefined : shape(op.failure)
		ops.set(op.name, {
			id: op.id,
			name: op.name,
			encode(xs) {
				if (xs.length !== args.length)
					throw new TypeError(`Expected ${args.length} args for ${op.name}`)
				const w = new WireWriter()
				for (let i = 0; i < args.length; i += 1) args[i]?.write(w, xs[i])
				return w.bytes()
			},
			decode(status, view) {
				const codec = status === 0 ? res : status === 1 ? fail : undefined
				if (codec === undefined) throw new Error(`${op.name}: unexpected status ${status}`)
				const r = new WireReader(view)
				const value = codec.read(r)
				if (r.pos !== view.byteLength) throw new TypeError(`${op.name}: trailing bytes`)
				return status === 1 ? { _tag: "Refused", error: value } : { _tag: "Ok", value }
			}
		})
	}
	return ops
}

type WasmFn = (...args: readonly (number | bigint)[]) => unknown
interface BoundAbi {
	readonly memory: WebAssembly.Memory
	readonly begin: WasmFn
	readonly input: WasmFn
	readonly run: WasmFn
	readonly output: WasmFn
	readonly length: WasmFn
	readonly end: WasmFn
}

function bindAbi(instance: WebAssembly.Instance): BoundAbi {
	const exp = instance.exports
	const memory = exp["memory"]
	if (
		!(memory instanceof WebAssembly.Memory) ||
		typeof Reflect.apply(memory.grow, memory, [0n]) !== "bigint"
	) {
		throw new TypeError("Idris module requires Memory64")
	}
	const fn = (name: string, arity = 1): WasmFn => {
		const f = exp[name]
		if (typeof f !== "function" || f.length !== arity)
			throw new TypeError(`Invalid export "${name}"`)
		return asWasmExportFn(f)
	}
	return {
		memory,
		begin: fn("begin", 2),
		input: fn("input"),
		run: fn("run"),
		output: fn("output"),
		length: fn("length"),
		end: fn("end")
	}
}

const toSize = (v: unknown): number => {
	if (typeof v !== "bigint" || v < 0n || v > BigInt(Number.MAX_SAFE_INTEGER))
		throw new RangeError("Memory64 overflow")
	return Number(v)
}

function invokeAbi(abi: BoundAbi, op: CompiledOp, inputBytes: Uint8Array): IdrisCallResult {
	const h = abi.begin(op.id, BigInt(inputBytes.length))
	if (typeof h !== "number" || h === 0) throw new Error(`${op.name}: call context refused`)
	const inPtr = toSize(abi.input(h))
	if (inPtr === 0 && inputBytes.length > 0) {
		abi.end(h)
		throw new Error(`${op.name}: invalid input`)
	}
	if (inputBytes.length > 0)
		new Uint8Array(abi.memory.buffer, inPtr, inputBytes.length).set(inputBytes)
	const status = abi.run(h)
	if (status !== 0 && status !== 1) {
		abi.end(h)
		throw new Error(`${op.name}: status ${String(status)}`)
	}
	const outPtr = toSize(abi.output(h))
	const outLen = toSize(abi.length(h))
	if (outPtr === 0 && outLen > 0) {
		abi.end(h)
		throw new Error(`${op.name}: invalid output`)
	}
	const out = op.decode(status, new DataView(abi.memory.buffer, outPtr, outLen))
	abi.end(h)
	return out
}

interface ValidatedModule {
	readonly module: WebAssembly.Module
	readonly contract: IdrcContract
	readonly contractSha256: string
	readonly ops: ReadonlyMap<string, CompiledOp>
}

function instantiate(v: ValidatedModule): IdrisModuleInstance {
	let live: BoundAbi | null = bindAbi(new WebAssembly.Instance(v.module))
	return {
		contract: v.contract,
		contractSha256: v.contractSha256,
		get closed(): boolean {
			return live === null
		},
		call(opName: string, ...args: readonly unknown[]): IdrisCallResult {
			const op = v.ops.get(opName)
			if (op === undefined) throw new TypeError(`Unknown op "${opName}" in ${v.contract.module}`)
			const encoded = op.encode(args)
			if (live === null) throw new Error(`Idris instance (${v.contract.module}) is closed`)
			try {
				return invokeAbi(live, op, encoded)
			} catch (err) {
				live = null
				throw err
			}
		},
		close(): void {
			live = null
		},
		[Symbol.dispose](): void {
			live = null
		}
	}
}

const copyBuf = (b: Uint8Array): Uint8Array<ArrayBuffer> => {
	const c = new Uint8Array(b.byteLength)
	c.set(b)
	return c
}
function readLocalSync(pathOrUrl: URL | string): Uint8Array {
	if (typeof process === "undefined" || typeof process.getBuiltinModule !== "function") {
		throw new Error("Sync loading requires Node 26+; call await initTypecomb(url) in browsers")
	}
	const buf = process.getBuiltinModule("node:fs").readFileSync(pathOrUrl)
	return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength)
}
const sha256Sync = (data: ArrayBuffer): string =>
	typeof process !== "undefined" && typeof process.getBuiltinModule === "function"
		? process
				.getBuiltinModule("node:crypto")
				.createHash("sha256")
				.update(new Uint8Array(data))
				.digest("hex")
		: ""
async function sha256Async(data: ArrayBuffer): Promise<string> {
	return Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", data)), (b) =>
		b.toString(16).padStart(2, "0")
	).join("")
}
function finalizeValidated(
	mod: WebAssembly.Module,
	hash: string,
	expected?: string
): ValidatedModule {
	const sec = extractIdrcSection(mod)
	if (expected !== undefined && expected !== hash)
		throw new Error(`IDRC SHA-256 mismatch: expected ${expected}, got ${hash}`)
	const contract = parseIdrcSection(sec)
	return { module: mod, contract, contractSha256: hash, ops: buildCodecs(contract) }
}

/** Synchronously loads & validates any freestanding `.idr.wasm` module (Node 26+ or compiled Module). */
export function loadIdrisModuleSync(
	source: WasmModuleSource,
	options?: LoadIdrisModuleOptions
): IdrisModuleInstance {
	const mod =
		source instanceof WebAssembly.Module
			? source
			: source instanceof ArrayBuffer
				? new WebAssembly.Module(source)
				: new WebAssembly.Module(
						copyBuf(source instanceof Uint8Array ? source : readLocalSync(source))
					)
	return instantiate(
		finalizeValidated(mod, sha256Sync(extractIdrcSection(mod)), options?.expectedSha256)
	)
}

async function validateAsync(
	source: WasmModuleSource,
	options?: LoadIdrisModuleOptions
): Promise<ValidatedModule> {
	let mod: WebAssembly.Module
	if (source instanceof WebAssembly.Module) mod = source
	else if (source instanceof Uint8Array) mod = await WebAssembly.compile(copyBuf(source))
	else if (source instanceof ArrayBuffer) mod = await WebAssembly.compile(source)
	else if (
		(source instanceof URL && source.protocol === "file:") ||
		(typeof source === "string" && !/^https?:\/\//u.test(source))
	) {
		mod = await WebAssembly.compile(copyBuf(readLocalSync(source)))
	} else {
		const res = await fetch(source, options?.signal !== undefined ? { signal: options.signal } : {})
		if (!res.ok) throw new Error(`Failed to fetch ${String(source)} (HTTP ${res.status})`)
		mod = await WebAssembly.compile(await res.arrayBuffer())
	}
	return finalizeValidated(mod, await sha256Async(extractIdrcSection(mod)), options?.expectedSha256)
}

/** Asynchronously loads & validates any freestanding `.idr.wasm` module (Browser + Node 26+). */
export async function openIdrisModule(
	source: WasmModuleSource,
	options?: LoadIdrisModuleOptions
): Promise<IdrisModuleInstance> {
	return instantiate(await validateAsync(source, options))
}
export const loadIdrisModule = openIdrisModule

const DEFAULT_KERNEL_URL = new URL("./wasm/Kernel.idr.wasm", import.meta.url)
let cachedKernelMod: ValidatedModule | null = null
let cachedKernelInst: IdrisModuleInstance | null = null

const kernelOpts = (
	source: WasmModuleSource,
	options?: LoadIdrisModuleOptions
): LoadIdrisModuleOptions => {
	const expectedSha256 =
		options?.expectedSha256 ?? (source === DEFAULT_KERNEL_URL ? KERNEL_CONTRACT_SHA256 : undefined)
	return { ...options, ...(expectedSha256 !== undefined ? { expectedSha256 } : {}) }
}

/** Pre-initializes `Kernel.idr.wasm` (required in browsers; automatic in Node 26+). */
export async function initTypecomb(
	source: WasmModuleSource = DEFAULT_KERNEL_URL,
	options?: LoadIdrisModuleOptions
): Promise<void> {
	cachedKernelMod = await validateAsync(source, kernelOpts(source, options))
	cachedKernelInst = instantiate(cachedKernelMod)
}

/** Opens an isolated `[Symbol.dispose]` session against `Kernel.idr.wasm`. */
export async function openKernel(
	source: WasmModuleSource = DEFAULT_KERNEL_URL,
	options?: LoadIdrisModuleOptions
): Promise<IdrisModuleInstance> {
	if (
		source === DEFAULT_KERNEL_URL &&
		options?.expectedSha256 === undefined &&
		cachedKernelMod !== null
	) {
		return instantiate(cachedKernelMod)
	}
	return openIdrisModule(source, kernelOpts(source, options))
}

/** Returns the shared synchronous `Kernel.idr.wasm` instance (auto-loads in Node 26+). */
export function getKernelSync(): IdrisModuleInstance {
	if (cachedKernelInst !== null && !cachedKernelInst.closed) return cachedKernelInst
	if (cachedKernelMod === null) {
		const mod = new WebAssembly.Module(copyBuf(readLocalSync(DEFAULT_KERNEL_URL)))
		cachedKernelMod = finalizeValidated(
			mod,
			sha256Sync(extractIdrcSection(mod)),
			KERNEL_CONTRACT_SHA256
		)
	}
	cachedKernelInst = instantiate(cachedKernelMod)
	return cachedKernelInst
}
