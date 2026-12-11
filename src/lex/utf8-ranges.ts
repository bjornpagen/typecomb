import type { CharClass } from "./types.ts"

export interface ByteRange {
	readonly lo: number
	readonly hi: number
}

export type Utf8ByteSequence = readonly ByteRange[]

const MAX_1_BYTE = 0x7f
const MAX_2_BYTE = 0x7ff
const MAX_3_BYTE = 0xffff
const SURROGATE_LO = 0xd800
const SURROGATE_HI = 0xdfff
const MAX_SCALAR = 0x10ffff

/** Exact UTF-8 byte-range sequences matching every well-formed Unicode scalar value. */
export const VALID_UTF8_SEQUENCES: readonly Utf8ByteSequence[] = [
	[{ lo: 0x00, hi: 0x7f }],
	[
		{ lo: 0xc2, hi: 0xdf },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xe0, hi: 0xe0 },
		{ lo: 0xa0, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xe1, hi: 0xec },
		{ lo: 0x80, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xed, hi: 0xed },
		{ lo: 0x80, hi: 0x9f },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xee, hi: 0xef },
		{ lo: 0x80, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xf0, hi: 0xf0 },
		{ lo: 0x90, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xf1, hi: 0xf3 },
		{ lo: 0x80, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf }
	],
	[
		{ lo: 0xf4, hi: 0xf4 },
		{ lo: 0x80, hi: 0x8f },
		{ lo: 0x80, hi: 0xbf },
		{ lo: 0x80, hi: 0xbf }
	]
]

/** Encodes a single valid Unicode scalar value into 1..4 UTF-8 bytes. */
export function encodeScalarUtf8(cp: number): readonly number[] {
	if (cp <= MAX_1_BYTE) {
		return [cp]
	}
	if (cp <= MAX_2_BYTE) {
		return [0xc0 | (cp >>> 6), 0x80 | (cp & 0x3f)]
	}
	if (cp <= MAX_3_BYTE) {
		return [0xe0 | (cp >>> 12), 0x80 | ((cp >>> 6) & 0x3f), 0x80 | (cp & 0x3f)]
	}
	return [
		0xf0 | (cp >>> 18),
		0x80 | ((cp >>> 12) & 0x3f),
		0x80 | ((cp >>> 6) & 0x3f),
		0x80 | (cp & 0x3f)
	]
}

function utf8ByteLength(cp: number): 1 | 2 | 3 | 4 {
	if (cp <= MAX_1_BYTE) return 1
	if (cp <= MAX_2_BYTE) return 2
	if (cp <= MAX_3_BYTE) return 3
	return 4
}

function maxScalarForLength(len: 1 | 2 | 3 | 4): number {
	switch (len) {
		case 1:
			return MAX_1_BYTE
		case 2:
			return MAX_2_BYTE
		case 3:
			return MAX_3_BYTE
		case 4:
			return MAX_SCALAR
	}
}

/**
 * Converts a single inclusive Unicode scalar range `[lo, hi]` into exact UTF-8 byte-range
 * sequences (Ken Thompson / Rust `regex-syntax` algorithm). Surrogates are excluded and every
 * accepted byte sequence is guaranteed to be well-formed UTF-8.
 */
export function scalarRangeToUtf8Sequences(lo: number, hi: number): Utf8ByteSequence[] {
	const out: Utf8ByteSequence[] = []
	const clampedLo = Math.max(0, lo)
	const clampedHi = Math.min(MAX_SCALAR, hi)
	if (clampedLo > clampedHi) return out

	const stack: [number, number][] = [[clampedLo, clampedHi]]

	while (stack.length > 0) {
		const top = stack.pop()
		if (top === undefined) break
		const s = top[0]
		const e = top[1]
		if (s > e) continue

		// Exclude UTF-16 surrogate code points U+D800..U+DFFF defensively
		if (s <= SURROGATE_HI && e >= SURROGATE_LO) {
			if (e > SURROGATE_HI) stack.push([SURROGATE_HI + 1, e])
			if (s < SURROGATE_LO) stack.push([s, SURROGATE_LO - 1])
			continue
		}

		// Split across UTF-8 byte-length boundaries (0x7F, 0x7FF, 0xFFFF)
		const lenS = utf8ByteLength(s)
		const lenE = utf8ByteLength(e)
		if (lenS !== lenE) {
			const split = maxScalarForLength(lenS)
			stack.push([split + 1, e])
			stack.push([s, split])
			continue
		}

		if (lenS === 1) {
			out.push([{ lo: s, hi: e }])
			continue
		}

		// Check if [s, e] can be represented as a single Cartesian byte-range product:
		// sb[0..j-1] === eb[0..j-1], sb[j] <= eb[j], and for all i > j: sb[i] === 0x80 && eb[i] === 0xBF.
		const sb = encodeScalarUtf8(s)
		const eb = encodeScalarUtf8(e)
		let diffIdx = 0
		while (diffIdx < lenS && sb[diffIdx] === eb[diffIdx]) {
			diffIdx += 1
		}
		let direct = true
		for (let i = diffIdx + 1; i < lenS; i += 1) {
			if (sb[i] !== 0x80 || eb[i] !== 0xbf) {
				direct = false
				break
			}
		}
		if (direct) {
			const seq: ByteRange[] = []
			for (let i = 0; i < lenS; i += 1) {
				seq.push({ lo: sb[i] ?? 0, hi: eb[i] ?? 0 })
			}
			out.push(seq)
			continue
		}

		// Otherwise split on the lowest non-aligned 6-bit continuation boundary
		let didSplit = false
		for (let n = 1; n < lenS; n += 1) {
			const mask = (1 << (6 * n)) - 1
			if ((s & ~mask) !== (e & ~mask)) {
				if ((s & mask) !== 0) {
					const mid = s | mask
					stack.push([mid + 1, e])
					stack.push([s, mid])
					didSplit = true
					break
				}
				if ((e & mask) !== mask) {
					const mid = (e & ~mask) - 1
					stack.push([mid + 1, e])
					stack.push([s, mid])
					didSplit = true
					break
				}
			}
		}
		if (!didSplit) {
			// Unreachable for valid same-length scalar ranges, fallback defensively
			const seq: ByteRange[] = []
			for (let i = 0; i < lenS; i += 1) {
				seq.push({ lo: sb[i] ?? 0, hi: eb[i] ?? 0 })
			}
			out.push(seq)
		}
	}

	return out
}

/** Converts a normalized `CharClass` into exact UTF-8 byte-range sequences. */
export function charClassToUtf8Sequences(ranges: CharClass): Utf8ByteSequence[] {
	const out: Utf8ByteSequence[] = []
	for (let i = 0; i < ranges.length; i += 1) {
		const pair = ranges[i]
		if (pair === undefined) continue
		const seqs = scalarRangeToUtf8Sequences(pair[0], pair[1])
		for (let j = 0; j < seqs.length; j += 1) {
			const seq = seqs[j]
			if (seq !== undefined) out.push(seq)
		}
	}
	return out
}
