import { recoverKind, recoverValue } from "../internal/erased.ts"
import type { ParseResult } from "../results.ts"
import type { Span } from "../span.ts"
import { createToken, type TokenSetInternal } from "../tokens.ts"
import type { BranchAction } from "../wire-tgs1.ts"

export const HDT1_MAGIC = 0x31544448 // LE "HDT1"
export const HDT1_HEADER_BYTES = 48
export const HDT1_RECORD_BYTES = 16
export const HDT1_FLAG_UNAMBIGUOUS = 1
export const TAPE_TAG_TOK = 0
export const TAPE_TAG_REDUCE = 1

export const packTapeTagId = (tag: 0 | 1, id: number): number =>
	(((tag & 1) << 31) | (id & 0x7fffffff)) >>> 0
export const larkBranchKey = (larkRuleIdx: number, larkBranchIdx: number): number =>
	larkRuleIdx * 0x10000 + larkBranchIdx

export interface Hdt1Header {
	readonly flags: number
	readonly ambiguous: boolean
	readonly sha256Hex: string
	readonly eventCount: number
	readonly textByteLen: number
}

export interface LarkTapeMap {
	readonly terminalToTok: Int32Array
	readonly branchLookup: ReadonlyMap<number, readonly [number, number]>
}

/** Decodes and bounds-checks a self-contained 48-byte `"HDT1"` buffer header. */
export function decodeHdt1Header(tape: Uint8Array): Hdt1Header | null {
	if (tape.byteLength < HDT1_HEADER_BYTES) return null
	const view = new DataView(tape.buffer, tape.byteOffset, tape.byteLength)
	if (view.getUint32(0, true) !== HDT1_MAGIC) return null
	const flags = view.getUint32(4, true)
	const eventCount = view.getUint32(40, true)
	const textByteLen = view.getUint32(44, true)
	if (tape.byteLength !== HDT1_HEADER_BYTES + eventCount * HDT1_RECORD_BYTES + textByteLen)
		return null
	let sha256Hex = ""
	for (let i = 8; i < 40; i += 1) sha256Hex += (tape[i] ?? 0).toString(16).padStart(2, "0")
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
	const off = HDT1_HEADER_BYTES + header.eventCount * HDT1_RECORD_BYTES
	return tape.subarray(off, off + header.textByteLen)
}

const rejectEnd = <K extends string>(offset: number): ParseResult<K, never> => ({
	_tag: "Rejected",
	error: { _tag: "UnexpectedEnd", offset, expected: [], context: [] }
})

/** Walks a binary `"HDT1"` tape (from `Kernel.parseToHdt1` or Hadal LLM) in one flat V8 loop. */
export function evalTape<K extends string, T>(
	tokens: TokenSetInternal,
	actions: readonly (readonly BranchAction[])[],
	entry: string,
	tape: Uint8Array,
	tapeMap?: LarkTapeMap
): ParseResult<K, T> {
	const header = decodeHdt1Header(tape)
	if (header === null) return rejectEnd<K>(0)
	const input = extractHdt1Text(tape, header)
	const inputLen = input.byteLength
	if (header.ambiguous) {
		return {
			_tag: "Ambiguous",
			ambiguity: { rule: entry, span: { start: 0, end: inputLen }, reason: "no_resolver" }
		}
	}

	const view = new DataView(tape.buffer, tape.byteOffset, tape.byteLength)
	const vals: unknown[] = []
	const spans: Span[] = []
	for (let e = 0; e < header.eventCount; e += 1) {
		const base = HDT1_HEADER_BYTES + e * HDT1_RECORD_BYTES
		const tagId = view.getUint32(base, true)
		const branchIdx = view.getUint32(base + 4, true)
		const start = view.getUint32(base + 8, true)
		const end = view.getUint32(base + 12, true)
		if (start > end || end > inputLen) return rejectEnd<K>(Math.min(start, inputLen))

		const id = tagId & 0x7fffffff
		const span: Span = { start, end }
		if (((tagId >>> 31) & 1) === TAPE_TAG_TOK) {
			const decl = tapeMap !== undefined ? (tapeMap.terminalToTok[id] ?? -1) : id
			if (decl < 0) continue
			const meta = tokens.allTokens[decl]
			if (meta === undefined) return rejectEnd<K>(start)
			if (meta.isSkip) continue
			vals.push(createToken(recoverKind<K>(meta.name), span, input.subarray(start, end)))
			spans.push(span)
		} else {
			let rId = id
			let bId = branchIdx
			if (tapeMap !== undefined) {
				const mapped = tapeMap.branchLookup.get(larkBranchKey(id, branchIdx))
				if (mapped === undefined) continue
				;[rId, bId] = mapped
			}
			const br = actions[rId]?.[bId]
			if (br === undefined || vals.length < br.arity) return rejectEnd<K>(start)
			const args = br.arity > 0 ? vals.splice(vals.length - br.arity, br.arity) : []
			const itemSpans = br.arity > 0 ? spans.splice(spans.length - br.arity, br.arity) : []
			vals.push(br.run(args, itemSpans, span))
			spans.push(span)
		}
	}
	if (vals.length !== 1) return rejectEnd<K>(inputLen)
	return {
		_tag: "Parsed",
		value: recoverValue<T>(vals[0]),
		span: spans[0] ?? { start: 0, end: inputLen }
	}
}
