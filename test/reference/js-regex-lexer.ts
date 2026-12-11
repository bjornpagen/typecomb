import type { Span } from "../../src/span.ts"

export interface JsOracleTokenSpec {
	readonly name: string
	readonly pattern: RegExp
	readonly skip?: boolean
	readonly overlap?: boolean
}

export interface JsOracleToken {
	readonly kind: string
	readonly altKinds?: readonly string[]
	readonly span: Span
	readonly text: string
}

export interface JsOracleLexResult {
	readonly tokens: readonly JsOracleToken[]
	readonly invalid: readonly Span[]
}

const DECODER = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true })

/**
 * Reference maximal-munch lexer using JS sticky `RegExp`s (`y`) over decoded UTF-8 text,
 * mapping UTF-16 code unit indices back to exact UTF-8 byte offsets.
 */
export function jsRegexLex(
	specs: readonly JsOracleTokenSpec[],
	input: Uint8Array
): JsOracleLexResult {
	const text = DECODER.decode(input)
	const utf16ToByte = new Int32Array(text.length + 1)
	let bytePos = 0
	for (let i = 0; i < text.length;) {
		utf16ToByte[i] = bytePos
		const cp = text.codePointAt(i) ?? 0
		const cuLen = cp > 0xffff ? 2 : 1
		const bLen = cp <= 0x7f ? 1 : cp <= 0x7ff ? 2 : cp <= 0xffff ? 3 : 4
		if (cuLen === 2) {
			utf16ToByte[i + 1] = bytePos
		}
		i += cuLen
		bytePos += bLen
	}
	utf16ToByte[text.length] = bytePos

	const compiled = specs.map((spec) => ({
		spec,
		sticky: new RegExp(spec.pattern.source, `${spec.pattern.flags}y`)
	}))
	const hasAnyOverlap = specs.some((s) => s.overlap === true)

	const tokens: JsOracleToken[] = []
	const invalid: Span[] = []

	let pos = 0
	let invStartByte = -1

	const flushInvalid = (endByte: number): void => {
		if (invStartByte >= 0) {
			invalid.push({ start: invStartByte, end: endByte })
			invStartByte = -1
		}
	}

	while (pos < text.length) {
		let bestEnd = pos
		const winners: JsOracleTokenSpec[] = []

		for (const { spec, sticky } of compiled) {
			sticky.lastIndex = pos
			const m = sticky.exec(text)
			if (m !== null && sticky.lastIndex > pos) {
				if (sticky.lastIndex > bestEnd) {
					bestEnd = sticky.lastIndex
					winners.length = 0
					winners.push(spec)
				} else if (sticky.lastIndex === bestEnd) {
					winners.push(spec)
				}
			}
		}

		if (winners.length > 0 && bestEnd > pos) {
			const startByte = utf16ToByte[pos] ?? 0
			const endByte = utf16ToByte[bestEnd] ?? 0
			flushInvalid(startByte)

			const first = winners[0]!
			if (!first.skip) {
				if (!hasAnyOverlap) {
					tokens.push({
						kind: first.name,
						span: { start: startByte, end: endByte },
						text: text.slice(pos, bestEnd)
					})
				} else {
					const selected: string[] = []
					let tookNonOverlap = false
					for (const w of winners) {
						if (w.skip) continue
						if (w.overlap) {
							selected.push(w.name)
						} else if (!tookNonOverlap) {
							tookNonOverlap = true
							selected.push(w.name)
						}
					}
					const primary = selected[0] ?? first.name
					if (selected.length >= 2) {
						tokens.push({
							kind: primary,
							altKinds: selected,
							span: { start: startByte, end: endByte },
							text: text.slice(pos, bestEnd)
						})
					} else {
						tokens.push({
							kind: primary,
							span: { start: startByte, end: endByte },
							text: text.slice(pos, bestEnd)
						})
					}
				}
			}
			pos = bestEnd
		} else {
			const curByte = utf16ToByte[pos] ?? 0
			if (invStartByte < 0) invStartByte = curByte
			const cp = text.codePointAt(pos) ?? 0
			pos += cp > 0xffff ? 2 : 1
		}
	}

	flushInvalid(bytePos)
	return { tokens, invalid }
}
