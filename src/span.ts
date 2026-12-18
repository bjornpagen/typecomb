/** Half-open range of byte offsets into the UTF-8 input: [start, end). Empty when start === end. */
export interface Span {
	readonly start: number
	readonly end: number
}
