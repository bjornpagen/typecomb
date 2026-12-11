/** Half-open range of byte offsets into the UTF-8 input: [start, end). Empty when start === end. */
export interface Span {
	readonly start: number
	readonly end: number
}

export interface ByteEdit {
	readonly startByte: number
	readonly oldEndByte: number
	readonly newEndByte: number
}

export interface TokenSpanLike {
	readonly span: Span
}

export function spanOf(
	tokens: { readonly length: number; get(index: number): TokenSpanLike },
	startPos: number,
	endPos: number,
	endOffset: number
): Span {
	if (startPos < endPos) {
		return {
			start: tokens.get(startPos).span.start,
			end: tokens.get(endPos - 1).span.end
		}
	}
	const offset = startPos < tokens.length ? tokens.get(startPos).span.start : endOffset
	return { start: offset, end: offset }
}

export function spanOfArray(
	tokens: readonly TokenSpanLike[],
	startPos: number,
	endPos: number,
	endOffset: number
): Span {
	if (startPos < endPos) {
		const first = tokens[startPos]
		const last = tokens[endPos - 1]
		if (first !== undefined && last !== undefined) {
			return { start: first.span.start, end: last.span.end }
		}
	}
	const next = tokens[startPos]
	const offset = next !== undefined ? next.span.start : endOffset
	return { start: offset, end: offset }
}
