import { type CompiledIR, evalBuild } from "../compile/ir.ts"
import type { LarkTapeMap } from "../compile/types.ts"
import { recoverValue } from "../internal/erased.ts"
import { createToken } from "../lex/utf8.ts"
import type { ParseResult } from "../results.ts"
import type { Span } from "../span.ts"

/** Little-endian ASCII `"HDT1"` magic word (`0x31544448`). */
export const HDT1_MAGIC = 0x31544448
/** Self-contained HDT1 header size in bytes: 4 magic + 4 flags + 32 SHA-256 + 4 event_count + 4 text_byte_len. */
export const HDT1_HEADER_BYTES = 48
/** Size in bytes of each post-order HDT1 event record (4 little-endian uint32 words). */
export const HDT1_RECORD_BYTES = 16
/** Bit 0 of the HDT1 flags word: 1 when the parse is unambiguous, 0 when ambiguous. */
export const HDT1_FLAG_UNAMBIGUOUS = 1
export const TAPE_TAG_TOK = 0
export const TAPE_TAG_REDUCE = 1

export function packTapeTagId(tag: 0 | 1, id: number): number {
	return (((tag & 1) << 31) | (id & 0x7fffffff)) >>> 0
}

export interface Hdt1Header {
	readonly flags: number
	readonly ambiguous: boolean
	readonly sha256Hex: string
	readonly eventCount: number
	readonly textByteLen: number
}

/** Decodes and bounds-checks a self-contained binary `"HDT1"` buffer header. */
export function decodeHdt1Header(tape: Uint8Array): Hdt1Header | null {
	if (tape.byteLength < HDT1_HEADER_BYTES) return null
	const view = new DataView(tape.buffer, tape.byteOffset, tape.byteLength)
	if (view.getUint32(0, true) !== HDT1_MAGIC) return null
	const flags = view.getUint32(4, true)
	const eventCount = view.getUint32(40, true)
	const textByteLen = view.getUint32(44, true)
	const expectedBytes = HDT1_HEADER_BYTES + eventCount * HDT1_RECORD_BYTES + textByteLen
	if (tape.byteLength !== expectedBytes) return null

	const hexChars = "0123456789abcdef"
	let sha256Hex = ""
	for (let i = 8; i < 40; i += 1) {
		const b = tape[i] ?? 0
		sha256Hex += (hexChars[b >>> 4] ?? "0") + (hexChars[b & 0x0f] ?? "0")
	}

	return {
		flags,
		ambiguous: (flags & HDT1_FLAG_UNAMBIGUOUS) === 0,
		sha256Hex,
		eventCount,
		textByteLen
	}
}

/** Returns a zero-copy view of the UTF-8 source bytes embedded at the tail of an `"HDT1"` tape. */
export function extractHdt1Text(tape: Uint8Array, header: Hdt1Header): Uint8Array {
	const eventsEnd = HDT1_HEADER_BYTES + header.eventCount * HDT1_RECORD_BYTES
	return tape.subarray(eventsEnd, eventsEnd + header.textByteLen)
}

/**
 * Zero-parse Derivation Tape evaluator (§12.6):
 * Walks a self-contained binary `"HDT1"` buffer (48-byte header + post-order 16-byte event records +
 * embedded UTF-8 source bytes) in ONE flat iterative loop — ZERO lexing, ZERO GLL, ZERO SPPF!
 */
export function evalTape<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	tape: Uint8Array,
	tapeMap: LarkTapeMap
): ParseResult<K, T> {
	const header = decodeHdt1Header(tape)
	if (header === null) {
		return {
			_tag: "Rejected",
			error: {
				_tag: "UnexpectedEnd",
				offset: 0,
				expected: [],
				context: []
			}
		}
	}

	const input = extractHdt1Text(tape, header)
	const inputLen = input.byteLength

	if (header.ambiguous) {
		return {
			_tag: "Ambiguous",
			ambiguity: {
				rule: entry,
				span: { start: 0, end: inputLen },
				reason: "no_resolver"
			}
		}
	}

	const view = new DataView(tape.buffer, tape.byteOffset, tape.byteLength)
	const valStack: unknown[] = []
	const spanStack: Span[] = []

	const parseTokens = ir.tokens.parseTokens
	const terminalToKind = tapeMap.terminalToKind
	const ruleBranchOffset = tapeMap.ruleBranchOffset
	const ruleBranchCount = tapeMap.ruleBranchCount
	const branchMap = tapeMap.branchMap

	for (let e = 0; e < header.eventCount; e += 1) {
		const base = HDT1_HEADER_BYTES + e * HDT1_RECORD_BYTES
		const tagAndId = view.getUint32(base, true)
		const branchIdx = view.getUint32(base + 4, true)
		const startByte = view.getUint32(base + 8, true)
		const endByte = view.getUint32(base + 12, true)

		if (startByte > endByte || endByte > inputLen) {
			return {
				_tag: "Rejected",
				error: {
					_tag: "UnexpectedEnd",
					offset: Math.min(startByte, inputLen),
					expected: [],
					context: []
				}
			}
		}

		const tag = (tagAndId >>> 31) & 1
		const id = tagAndId & 0x7fffffff
		const span: Span = { start: startByte, end: endByte }

		if (tag === TAPE_TAG_TOK) {
			const kindId = terminalToKind[id] ?? -1
			if (kindId < 0) continue // ignored/skip terminal
			const meta = parseTokens[kindId]
			if (meta === undefined) {
				return {
					_tag: "Rejected",
					error: {
						_tag: "UnexpectedEnd",
						offset: startByte,
						expected: [],
						context: []
					}
				}
			}
			const tok = createToken(meta.name, span, "source", input.subarray(startByte, endByte))
			valStack.push(tok)
			spanStack.push(span)
		} else {
			const offset = ruleBranchOffset[id] ?? -1
			const count = ruleBranchCount[id] ?? 0
			if (offset < 0 || branchIdx >= count) continue // synthetic wrapper/separator rule
			const branchId = branchMap[offset + branchIdx] ?? -1
			if (branchId < 0) continue // synthetic rule
			const branch = ir.branches[branchId]
			if (branch === undefined) {
				return {
					_tag: "Rejected",
					error: {
						_tag: "UnexpectedEnd",
						offset: startByte,
						expected: [],
						context: []
					}
				}
			}
			const arity = branch.items.length
			if (valStack.length < arity) {
				return {
					_tag: "Rejected",
					error: {
						_tag: "UnexpectedEnd",
						offset: startByte,
						expected: [],
						context: []
					}
				}
			}

			const values = arity > 0 ? valStack.splice(valStack.length - arity, arity) : []
			const itemSpans = arity > 0 ? spanStack.splice(spanStack.length - arity, arity) : []
			for (let i = 0; i < arity; i += 1) {
				const item = branch.items[i]
				if (item !== undefined && item.tag === "Tok" && item.mapFn !== null) {
					const iSpan = itemSpans[i] ?? span
					values[i] = item.mapFn(values[i], iSpan)
				}
			}

			const built = evalBuild(branch.build, values, span)
			valStack.push(built)
			spanStack.push(span)
		}
	}

	if (valStack.length !== 1) {
		return {
			_tag: "Rejected",
			error: {
				_tag: "UnexpectedEnd",
				offset: inputLen,
				expected: [],
				context: []
			}
		}
	}

	const rootSpan = spanStack[0] ?? { start: 0, end: inputLen }
	return {
		_tag: "Parsed",
		value: recoverValue<T>(valStack[0]),
		span: rootSpan
	}
}
