import { type CompiledIR, evalBuild } from "../compile/ir.ts"
import type { LarkTapeMap } from "../compile/types.ts"
import { recoverValue } from "../internal/erased.ts"
import { createToken } from "../lex/utf8.ts"
import type { ParseResult } from "../results.ts"
import type { Span } from "../span.ts"

/** Little-endian ASCII `"HDT1"` magic word (`0x31544448`). */
export const HDT1_MAGIC = 0x31544448
export const HDT1_HEADER_WORDS = 11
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
}

export function decodeHdt1Header(tape: Uint32Array): Hdt1Header | null {
	if (tape.length < HDT1_HEADER_WORDS) return null
	if ((tape[0] ?? 0) !== HDT1_MAGIC) return null
	const flags = tape[1] ?? 0
	const eventCount = tape[10] ?? 0
	if (tape.length !== HDT1_HEADER_WORDS + eventCount * 4) return null

	// Extract 32-byte SHA-256 digest from words 2..9 (little-endian byte order)
	const hexChars = "0123456789abcdef"
	let sha256Hex = ""
	for (let w = 2; w < 10; w += 1) {
		const word = tape[w] ?? 0
		for (let shift = 0; shift < 32; shift += 8) {
			const b = (word >>> shift) & 0xff
			sha256Hex += (hexChars[b >>> 4] ?? "0") + (hexChars[b & 0x0f] ?? "0")
		}
	}

	return {
		flags,
		ambiguous: (flags & HDT1_FLAG_UNAMBIGUOUS) === 0,
		sha256Hex,
		eventCount
	}
}

/**
 * Zero-parse Derivation Tape evaluator (§12.6):
 * Walks a post-order binary `"HDT1"` buffer or raw 4-word event stream
 * `(tag_and_id, branch_idx, start_byte, end_byte)` in ONE flat iterative loop —
 * ZERO lexing, ZERO GLL, ZERO SPPF!
 */
export function evalTape<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	input: Uint8Array,
	tape: Uint32Array,
	tapeMap: LarkTapeMap
): ParseResult<K, T> {
	const inputLen = input.length
	let startWord = 0
	let eventCount = 0

	const header = decodeHdt1Header(tape)
	if (header !== null) {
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
		startWord = HDT1_HEADER_WORDS
		eventCount = header.eventCount
	} else {
		if (tape.length % 4 !== 0) {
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
		startWord = 0
		eventCount = tape.length >>> 2
	}

	const valStack: unknown[] = []
	const spanStack: Span[] = []

	const parseTokens = ir.tokens.parseTokens
	const terminalToKind = tapeMap.terminalToKind
	const ruleBranchOffset = tapeMap.ruleBranchOffset
	const ruleBranchCount = tapeMap.ruleBranchCount
	const branchMap = tapeMap.branchMap

	for (let e = 0; e < eventCount; e += 1) {
		const base = startWord + (e << 2)
		const tagAndId = tape[base] ?? 0
		const branchIdx = tape[base + 1] ?? 0
		const startByte = tape[base + 2] ?? 0
		const endByte = tape[base + 3] ?? 0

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
