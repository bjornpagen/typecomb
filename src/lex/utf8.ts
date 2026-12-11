import type { Token } from "../errors.ts"
import type { Span } from "../span.ts"
import type { TriviaPiece } from "./types.ts"

const UTF8_DECODER = new TextDecoder("utf-8", { ignoreBOM: true })
const UTF8_ENCODER = new TextEncoder()

export const EMPTY_BYTES = new Uint8Array(0)

/**
 * Returns the byte length (1..4) if `bytes` at `offset` begins a well-formed UTF-8 Unicode scalar
 * value (rejecting overlong encodings, UTF-16 surrogates U+D800..U+DFFF, values > U+10FFFF,
 * truncated sequences, stray continuation bytes, and bytes F5..FF).
 * Otherwise returns `1` so invalid-byte recovery steps by a single byte without swallowing a
 * following valid token.
 */
export function utf8ScalarWidth(bytes: Uint8Array, offset: number): number {
	const len = bytes.length
	if (offset < 0 || offset >= len) return 1
	const b0 = bytes[offset]
	if (b0 === undefined) return 1
	if (b0 <= 0x7f) return 1
	if (b0 >= 0xc2 && b0 <= 0xdf) {
		if (offset + 1 >= len) return 1
		const b1 = bytes[offset + 1]
		if (b1 !== undefined && (b1 & 0xc0) === 0x80) return 2
		return 1
	}
	if (b0 === 0xe0) {
		if (offset + 2 >= len) return 1
		const b1 = bytes[offset + 1]
		const b2 = bytes[offset + 2]
		if (b1 !== undefined && b2 !== undefined && b1 >= 0xa0 && b1 <= 0xbf && (b2 & 0xc0) === 0x80) {
			return 3
		}
		return 1
	}
	if ((b0 >= 0xe1 && b0 <= 0xec) || (b0 >= 0xee && b0 <= 0xef)) {
		if (offset + 2 >= len) return 1
		const b1 = bytes[offset + 1]
		const b2 = bytes[offset + 2]
		if (b1 !== undefined && b2 !== undefined && (b1 & 0xc0) === 0x80 && (b2 & 0xc0) === 0x80) {
			return 3
		}
		return 1
	}
	if (b0 === 0xed) {
		if (offset + 2 >= len) return 1
		const b1 = bytes[offset + 1]
		const b2 = bytes[offset + 2]
		if (b1 !== undefined && b2 !== undefined && b1 >= 0x80 && b1 <= 0x9f && (b2 & 0xc0) === 0x80) {
			return 3
		}
		return 1
	}
	if (b0 === 0xf0) {
		if (offset + 3 >= len) return 1
		const b1 = bytes[offset + 1]
		const b2 = bytes[offset + 2]
		const b3 = bytes[offset + 3]
		if (
			b1 !== undefined &&
			b2 !== undefined &&
			b3 !== undefined &&
			b1 >= 0x90 &&
			b1 <= 0xbf &&
			(b2 & 0xc0) === 0x80 &&
			(b3 & 0xc0) === 0x80
		) {
			return 4
		}
		return 1
	}
	if (b0 >= 0xf1 && b0 <= 0xf3) {
		if (offset + 3 >= len) return 1
		const b1 = bytes[offset + 1]
		const b2 = bytes[offset + 2]
		const b3 = bytes[offset + 3]
		if (
			b1 !== undefined &&
			b2 !== undefined &&
			b3 !== undefined &&
			(b1 & 0xc0) === 0x80 &&
			(b2 & 0xc0) === 0x80 &&
			(b3 & 0xc0) === 0x80
		) {
			return 4
		}
		return 1
	}
	if (b0 === 0xf4) {
		if (offset + 3 >= len) return 1
		const b1 = bytes[offset + 1]
		const b2 = bytes[offset + 2]
		const b3 = bytes[offset + 3]
		if (
			b1 !== undefined &&
			b2 !== undefined &&
			b3 !== undefined &&
			b1 >= 0x80 &&
			b1 <= 0x8f &&
			(b2 & 0xc0) === 0x80 &&
			(b3 & 0xc0) === 0x80
		) {
			return 4
		}
		return 1
	}
	return 1
}

export function decodeUtf8(bytes: Uint8Array): string {
	return UTF8_DECODER.decode(bytes)
}

export function encodeUtf8(text: string): Uint8Array {
	return UTF8_ENCODER.encode(text)
}

/** Creates a Token with a lazily decoded, cached `text` getter. */
export function createToken<K extends string>(
	kind: K,
	span: Span,
	origin: "source" | "inserted" | "replaced",
	bytes: Uint8Array,
	altKinds?: readonly K[]
): Token<K> {
	let cached: string | undefined
	if (altKinds !== undefined) {
		return {
			kind,
			altKinds,
			span,
			origin,
			bytes,
			get text(): string {
				if (cached === undefined) {
					cached = decodeUtf8(bytes)
				}
				return cached
			}
		}
	}
	return {
		kind,
		span,
		origin,
		bytes,
		get text(): string {
			if (cached === undefined) {
				cached = decodeUtf8(bytes)
			}
			return cached
		}
	}
}

/** Creates a TriviaPiece with a lazily decoded, cached `text` getter. */
export function createTriviaPiece<SK extends string>(
	kind: SK,
	span: Span,
	bytes: Uint8Array
): TriviaPiece<SK> {
	let cached: string | undefined
	return {
		kind,
		span,
		bytes,
		get text(): string {
			if (cached === undefined) {
				cached = decodeUtf8(bytes)
			}
			return cached
		}
	}
}
