import { assertNever } from "../errors.ts"
import type { GrammarProblem, RegexFeature } from "../errors.ts"
import type { CharClass, RegexAst, TokenPattern } from "./types.ts"
import { UNICODE_PROPERTIES } from "./unicode-tables.ts"

const SURROGATE_LO = 0xd800
const SURROGATE_HI = 0xdfff
const MAX_SCALAR = 0x10ffff

const DIGIT_RANGES: CharClass = [[0x30, 0x39]]
const WORD_RANGES: CharClass = [
	[0x30, 0x39],
	[0x41, 0x5a],
	[0x5f, 0x5f],
	[0x61, 0x7a]
]
/** Exact ECMAScript `u`-mode `\s` (WhiteSpace ∪ LineTerminator: includes U+FEFF, excludes U+0085). */
export const ECMASCRIPT_SPACE_RANGES: CharClass = [
	[0x0009, 0x000d],
	[0x0020, 0x0020],
	[0x00a0, 0x00a0],
	[0x1680, 0x1680],
	[0x2000, 0x200a],
	[0x2028, 0x2029],
	[0x202f, 0x202f],
	[0x205f, 0x205f],
	[0x3000, 0x3000],
	[0xfeff, 0xfeff]
]
const LINE_TERMINATOR_RANGES: CharClass = [
	[0x000a, 0x000a],
	[0x000d, 0x000d],
	[0x2028, 0x2029]
]

const EMPTY_CLASS_AST: RegexAst = { tag: "Class", ranges: [], negated: false }
const ANY_SCALAR_AST: RegexAst = { tag: "Class", ranges: [], negated: true }

/** Sorts, clamps to Unicode scalars (excluding surrogates), and merges overlapping/adjacent ranges. */
export function normalizeCharClass(input: readonly (readonly [number, number])[]): CharClass {
	const split: [number, number][] = []
	for (let i = 0; i < input.length; i += 1) {
		const pair = input[i]
		if (pair === undefined) continue
		const lo = Math.max(0, pair[0])
		const hi = Math.min(MAX_SCALAR, pair[1])
		if (lo > hi) continue
		if (lo <= SURROGATE_HI && hi >= SURROGATE_LO) {
			if (lo < SURROGATE_LO) split.push([lo, SURROGATE_LO - 1])
			if (hi > SURROGATE_HI) split.push([SURROGATE_HI + 1, hi])
		} else {
			split.push([lo, hi])
		}
	}
	if (split.length <= 1) return split
	split.sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]))
	const merged: [number, number][] = []
	for (let i = 0; i < split.length; i += 1) {
		const cur = split[i]
		if (cur === undefined) continue
		const prev = merged[merged.length - 1]
		if (prev !== undefined && cur[0] <= prev[1] + 1) {
			if (cur[1] > prev[1]) prev[1] = cur[1]
		} else {
			merged.push([cur[0], cur[1]])
		}
	}
	return merged
}

/** Complement of a normalized `CharClass` over all valid Unicode scalar values. */
export function negateCharClass(ranges: CharClass): CharClass {
	const out: [number, number][] = []
	let cursor = 0
	for (let i = 0; i < ranges.length; i += 1) {
		const pair = ranges[i]
		if (pair === undefined) continue
		const lo = pair[0]
		const hi = pair[1]
		if (cursor < lo) {
			pushWithoutSurrogates(out, cursor, lo - 1)
		}
		cursor = hi + 1
	}
	if (cursor <= MAX_SCALAR) {
		pushWithoutSurrogates(out, cursor, MAX_SCALAR)
	}
	return out
}

function pushWithoutSurrogates(out: [number, number][], lo: number, hi: number): void {
	if (lo > hi) return
	if (lo <= SURROGATE_HI && hi >= SURROGATE_LO) {
		if (lo < SURROGATE_LO) out.push([lo, SURROGATE_LO - 1])
		if (hi > SURROGATE_HI) out.push([SURROGATE_HI + 1, hi])
	} else {
		out.push([lo, hi])
	}
}

export function effectiveCharClass(ranges: CharClass, negated: boolean): CharClass {
	return negated ? negateCharClass(ranges) : ranges
}

/** Folds ASCII letters `[A-Za-z]` in `ranges` into both cases, leaving non-ASCII untouched. */
export function foldAsciiCharClass(ranges: CharClass): CharClass {
	const expanded: [number, number][] = []
	for (let i = 0; i < ranges.length; i += 1) {
		const pair = ranges[i]
		if (pair === undefined) continue
		const lo = pair[0]
		const hi = pair[1]
		expanded.push([lo, hi])
		const uLo = Math.max(lo, 0x41)
		const uHi = Math.min(hi, 0x5a)
		if (uLo <= uHi) {
			expanded.push([uLo + 32, uHi + 32])
		}
		const lLo = Math.max(lo, 0x61)
		const lHi = Math.min(hi, 0x7a)
		if (lLo <= lHi) {
			expanded.push([lLo - 32, lHi - 32])
		}
	}
	return normalizeCharClass(expanded)
}

function isAsciiLetter(cp: number): boolean {
	return (cp >= 0x41 && cp <= 0x5a) || (cp >= 0x61 && cp <= 0x7a)
}

function makeLiteralAst(cp: number, asciiCaseInsensitive: boolean): RegexAst {
	if (cp >= SURROGATE_LO && cp <= SURROGATE_HI) {
		return EMPTY_CLASS_AST
	}
	if (asciiCaseInsensitive && isAsciiLetter(cp)) {
		const upper = cp >= 0x61 ? cp - 32 : cp
		const lower = upper + 32
		return {
			tag: "Class",
			ranges: [
				[upper, upper],
				[lower, lower]
			],
			negated: false
		}
	}
	return { tag: "Literal", codePoint: cp }
}

function lookupUnicodeProperty(name: string): CharClass | null {
	if (!Object.prototype.hasOwnProperty.call(UNICODE_PROPERTIES, name)) {
		return null
	}
	const flat = UNICODE_PROPERTIES[name]
	if (flat === undefined) return null
	const ranges: [number, number][] = []
	for (let i = 0; i + 1 < flat.length; i += 2) {
		const lo = flat[i]
		const hi = flat[i + 1]
		if (lo !== undefined && hi !== undefined) {
			ranges.push([lo, hi])
		}
	}
	return normalizeCharClass(ranges)
}

function isHexDigit(ch: number): boolean {
	return (ch >= 0x30 && ch <= 0x39) || (ch >= 0x41 && ch <= 0x46) || (ch >= 0x61 && ch <= 0x66)
}

function hexValue(ch: number): number {
	if (ch >= 0x30 && ch <= 0x39) return ch - 0x30
	if (ch >= 0x41 && ch <= 0x46) return ch - 0x41 + 10
	return ch - 0x61 + 10
}

function isAsciiDigit(ch: number): boolean {
	return ch >= 0x30 && ch <= 0x39
}

function isSyntaxChar(ch: number): boolean {
	switch (ch) {
		case 0x5e: // ^
		case 0x24: // $
		case 0x5c: // \
		case 0x2e: // .
		case 0x2a: // *
		case 0x2b: // +
		case 0x3f: // ?
		case 0x28: // (
		case 0x29: // )
		case 0x5b: // [
		case 0x5d: // ]
		case 0x7b: // {
		case 0x7d: // }
		case 0x7c: // |
		case 0x2f: // /
			return true
		default:
			return false
	}
}

type ClassAtomResult =
	| { readonly kind: "char"; readonly codePoint: number }
	| { readonly kind: "class"; readonly ranges: CharClass }
	| { readonly kind: "error" }

class RegexParser {
	private readonly kind: string
	private readonly source: string
	private readonly dotAll: boolean
	private readonly asciiCaseInsensitive: boolean
	private readonly problems: GrammarProblem[]
	private pos = 0

	constructor(
		kind: string,
		source: string,
		dotAll: boolean,
		asciiCaseInsensitive: boolean,
		problems: GrammarProblem[]
	) {
		this.kind = kind
		this.source = source
		this.dotAll = dotAll
		this.asciiCaseInsensitive = asciiCaseInsensitive
		this.problems = problems
	}

	parse(): RegexAst {
		const ast = this.parseDisjunction()
		if (this.pos < this.source.length) {
			this.syntaxError("Unexpected trailing character", this.pos)
		}
		return ast
	}

	private syntaxError(message: string, at: number): void {
		this.problems.push({ _tag: "RegexSyntax", kind: this.kind, message, at })
	}

	private unsupportedFeature(feature: RegexFeature, at: number): void {
		this.problems.push({ _tag: "UnsupportedRegexFeature", kind: this.kind, feature, at })
	}

	private peekCodeUnit(offset = 0): number {
		const idx = this.pos + offset
		if (idx >= this.source.length) return -1
		return this.source.charCodeAt(idx)
	}

	private readCodePoint(): number {
		const cp = this.source.codePointAt(this.pos)
		if (cp === undefined) return -1
		this.pos += cp > 0xffff ? 2 : 1
		return cp
	}

	private parseDisjunction(): RegexAst {
		const options: RegexAst[] = [this.parseAlternative()]
		while (this.peekCodeUnit() === 0x7c) {
			// '|'
			this.pos += 1
			options.push(this.parseAlternative())
		}
		if (options.length === 1) {
			return options[0] ?? { tag: "Empty" }
		}
		return { tag: "Alt", options }
	}

	private parseAlternative(): RegexAst {
		const parts: RegexAst[] = []
		while (this.pos < this.source.length) {
			const cu = this.peekCodeUnit()
			if (cu === 0x7c || cu === 0x29) {
				// '|' or ')'
				break
			}
			const term = this.parseTerm()
			if (term !== null) {
				parts.push(term)
			}
		}
		if (parts.length === 0) return { tag: "Empty" }
		if (parts.length === 1) return parts[0] ?? { tag: "Empty" }
		return { tag: "Concat", parts }
	}

	private parseTerm(): RegexAst | null {
		const cu = this.peekCodeUnit()
		if (cu === 0x5e || cu === 0x24) {
			// '^' or '$'
			this.unsupportedFeature("anchor", this.pos)
			this.pos += 1
			return null
		}
		if (cu === 0x5c) {
			const next = this.peekCodeUnit(1)
			if (next === 0x62 || next === 0x42) {
				// \b or \B
				this.unsupportedFeature("wordBoundary", this.pos)
				this.pos += 2
				return null
			}
		}
		const atom = this.parseAtom()
		if (atom === null) return null
		return this.parseQuantifier(atom)
	}

	private parseQuantifier(atom: RegexAst): RegexAst {
		const cu = this.peekCodeUnit()
		let min: number
		let max: number | null
		if (cu === 0x2a) {
			// '*'
			this.pos += 1
			min = 0
			max = null
		} else if (cu === 0x2b) {
			// '+'
			this.pos += 1
			min = 1
			max = null
		} else if (cu === 0x3f) {
			// '?'
			this.pos += 1
			min = 0
			max = 1
		} else if (cu === 0x7b) {
			// '{'
			const openPos = this.pos
			this.pos += 1
			const minVal = this.readDecimalDigits()
			if (minVal === null) {
				this.syntaxError("Invalid quantifier", openPos)
				return atom
			}
			min = minVal
			const sep = this.peekCodeUnit()
			if (sep === 0x7d) {
				// '{n}'
				this.pos += 1
				max = min
			} else if (sep === 0x2c) {
				// '{n,' or '{n,m}'
				this.pos += 1
				if (this.peekCodeUnit() === 0x7d) {
					this.pos += 1
					max = null
				} else {
					const maxVal = this.readDecimalDigits()
					if (maxVal === null || this.peekCodeUnit() !== 0x7d) {
						this.syntaxError("Invalid quantifier", openPos)
						return atom
					}
					this.pos += 1
					if (maxVal < min) {
						this.syntaxError("Quantifier range out of order", openPos)
						return atom
					}
					max = maxVal
				}
			} else {
				this.syntaxError("Unterminated quantifier", openPos)
				return atom
			}
		} else {
			return atom
		}

		// Reject lazy quantifiers (*?, +?, ??, {...}?)
		if (this.peekCodeUnit() === 0x3f) {
			this.unsupportedFeature("lazyQuantifier", this.pos)
			this.pos += 1
		}

		if (min === 1 && max === 1) return atom
		return { tag: "Repeat", inner: atom, min, max }
	}

	private readDecimalDigits(): number | null {
		const start = this.pos
		let val = 0
		while (this.pos < this.source.length) {
			const cu = this.peekCodeUnit()
			if (!isAsciiDigit(cu)) break
			val = val * 10 + (cu - 0x30)
			this.pos += 1
		}
		if (this.pos === start) return null
		return val
	}

	private parseAtom(): RegexAst | null {
		const cu = this.peekCodeUnit()
		if (cu === -1) return null
		if (cu === 0x2e) {
			// '.'
			this.pos += 1
			if (this.dotAll) return ANY_SCALAR_AST
			return { tag: "Class", ranges: LINE_TERMINATOR_RANGES, negated: true }
		}
		if (cu === 0x28) {
			// '('
			return this.parseGroup()
		}
		if (cu === 0x5b) {
			// '['
			return this.parseCharClass()
		}
		if (cu === 0x5c) {
			// '\'
			return this.parseAtomEscape()
		}
		if (
			cu === 0x2a ||
			cu === 0x2b ||
			cu === 0x3f ||
			cu === 0x7b ||
			cu === 0x7d ||
			cu === 0x5d ||
			cu === 0x29
		) {
			this.syntaxError(`Unexpected "${String.fromCharCode(cu)}"`, this.pos)
			this.pos += 1
			return null
		}
		const cp = this.readCodePoint()
		return makeLiteralAst(cp, this.asciiCaseInsensitive)
	}

	private parseGroup(): RegexAst {
		const openPos = this.pos
		this.pos += 1 // consume '('
		if (this.peekCodeUnit() === 0x3f) {
			// '(?'
			const next = this.peekCodeUnit(1)
			if (next === 0x3a) {
				// '(?:' non-capturing group
				this.pos += 2
			} else if (next === 0x3d || next === 0x21) {
				// '(?=' or '(?!' lookahead
				this.unsupportedFeature("lookaround", openPos)
				this.pos += 2
			} else if (next === 0x3c) {
				// '(?<'
				const after = this.peekCodeUnit(2)
				if (after === 0x3d || after === 0x21) {
					// '(?<=' or '(?<!' lookbehind
					this.unsupportedFeature("lookaround", openPos)
					this.pos += 3
				} else {
					// '(?<name>...)' named capture group
					this.pos += 2
					const nameStart = this.pos
					while (this.pos < this.source.length && this.peekCodeUnit() !== 0x3e) {
						this.pos += 1
					}
					if (this.pos === nameStart || this.peekCodeUnit() !== 0x3e) {
						this.syntaxError("Invalid named capturing group", openPos)
					} else {
						this.pos += 1 // consume '>'
					}
				}
			} else {
				this.syntaxError("Invalid group specifier", openPos)
				this.pos += 1
			}
		}
		const inner = this.parseDisjunction()
		if (this.peekCodeUnit() !== 0x29) {
			this.syntaxError("Unterminated group", openPos)
		} else {
			this.pos += 1 // consume ')'
		}
		return inner
	}

	private parseAtomEscape(): RegexAst | null {
		const escPos = this.pos
		this.pos += 1 // consume '\'
		const cu = this.peekCodeUnit()
		if (cu === -1) {
			this.syntaxError("Trailing backslash", escPos)
			return null
		}

		// Decimal backreferences \1..\9 (or \12...)
		if (cu >= 0x31 && cu <= 0x39) {
			this.unsupportedFeature("backreference", escPos)
			while (isAsciiDigit(this.peekCodeUnit())) {
				this.pos += 1
			}
			return null
		}
		// Named backreference \k<name>
		if (cu === 0x6b) {
			this.unsupportedFeature("backreference", escPos)
			this.pos += 1
			if (this.peekCodeUnit() === 0x3c) {
				this.pos += 1
				while (this.pos < this.source.length && this.peekCodeUnit() !== 0x3e) {
					this.pos += 1
				}
				if (this.peekCodeUnit() === 0x3e) this.pos += 1
			}
			return null
		}
		// \0 (only valid when NOT followed by an ASCII digit in u-mode)
		if (cu === 0x30) {
			if (isAsciiDigit(this.peekCodeUnit(1))) {
				this.syntaxError("Invalid decimal escape", escPos)
				this.pos += 1
				return null
			}
			this.pos += 1
			return { tag: "Literal", codePoint: 0 }
		}

		// Character class escapes
		const cls = this.tryParseClassEscape(escPos, cu)
		if (cls !== undefined) return cls

		// Single-character escapes
		const cp = this.parseCharEscapeAfterBackslash(escPos, cu, false)
		if (cp === null) return null
		return makeLiteralAst(cp, this.asciiCaseInsensitive)
	}

	private tryParseClassEscape(escPos: number, cu: number): RegexAst | null | undefined {
		if (cu === 0x64) {
			// \d
			this.pos += 1
			return { tag: "Class", ranges: DIGIT_RANGES, negated: false }
		}
		if (cu === 0x44) {
			// \D
			this.pos += 1
			return { tag: "Class", ranges: DIGIT_RANGES, negated: true }
		}
		if (cu === 0x77) {
			// \w
			this.pos += 1
			return { tag: "Class", ranges: WORD_RANGES, negated: false }
		}
		if (cu === 0x57) {
			// \W
			this.pos += 1
			return { tag: "Class", ranges: WORD_RANGES, negated: true }
		}
		if (cu === 0x73) {
			// \s
			this.pos += 1
			return { tag: "Class", ranges: ECMASCRIPT_SPACE_RANGES, negated: false }
		}
		if (cu === 0x53) {
			// \S
			this.pos += 1
			return { tag: "Class", ranges: ECMASCRIPT_SPACE_RANGES, negated: true }
		}
		if (cu === 0x70 || cu === 0x50) {
			// \p{...} or \P{...}
			const negated = cu === 0x50
			this.pos += 1
			if (this.peekCodeUnit() !== 0x7b) {
				this.syntaxError("Expected '{' after \\p or \\P", escPos)
				return null
			}
			this.pos += 1
			const nameStart = this.pos
			while (this.pos < this.source.length && this.peekCodeUnit() !== 0x7d) {
				this.pos += 1
			}
			if (this.peekCodeUnit() !== 0x7d) {
				this.syntaxError("Unterminated Unicode property escape", escPos)
				return null
			}
			const name = this.source.slice(nameStart, this.pos)
			this.pos += 1 // consume '}'
			const rawRanges = lookupUnicodeProperty(name)
			if (rawRanges === null) {
				this.problems.push({ _tag: "UnknownUnicodeProperty", kind: this.kind, name })
				return null
			}
			const ranges = this.asciiCaseInsensitive ? foldAsciiCharClass(rawRanges) : rawRanges
			return { tag: "Class", ranges, negated }
		}
		return undefined
	}

	private parseCharEscapeAfterBackslash(
		escPos: number,
		cu: number,
		inClass: boolean
	): number | null {
		switch (cu) {
			case 0x6e: // \n
				this.pos += 1
				return 0x0a
			case 0x72: // \r
				this.pos += 1
				return 0x0d
			case 0x74: // \t
				this.pos += 1
				return 0x09
			case 0x66: // \f
				this.pos += 1
				return 0x0c
			case 0x76: // \v
				this.pos += 1
				return 0x0b
			case 0x62: // \b (inside class only)
				if (inClass) {
					this.pos += 1
					return 0x08
				}
				this.syntaxError("Invalid escape", escPos)
				this.pos += 1
				return null
			case 0x63: {
				// \cA..\cZ, \ca..\cz
				const letter = this.peekCodeUnit(1)
				if ((letter >= 0x41 && letter <= 0x5a) || (letter >= 0x61 && letter <= 0x7a)) {
					this.pos += 2
					return letter % 32
				}
				this.syntaxError("Invalid control escape", escPos)
				this.pos += 1
				return null
			}
			case 0x78: {
				// \xHH
				this.pos += 1
				const val = this.readFixedHex(2)
				if (val === null) {
					this.syntaxError("Invalid hex escape", escPos)
					return null
				}
				return val
			}
			case 0x75: {
				// \uHHHH or \u{H...}
				this.pos += 1
				if (this.peekCodeUnit() === 0x7b) {
					this.pos += 1
					const start = this.pos
					let val = 0
					let overflow = false
					while (this.pos < this.source.length && this.peekCodeUnit() !== 0x7d) {
						const h = this.peekCodeUnit()
						if (!isHexDigit(h)) {
							this.syntaxError("Invalid Unicode code point escape", escPos)
							return null
						}
						val = val * 16 + hexValue(h)
						if (val > MAX_SCALAR) overflow = true
						this.pos += 1
					}
					if (this.pos === start || this.peekCodeUnit() !== 0x7d || overflow) {
						this.syntaxError("Invalid Unicode code point escape", escPos)
						if (this.peekCodeUnit() === 0x7d) this.pos += 1
						return null
					}
					this.pos += 1 // consume '}'
					return val
				}
				const hi = this.readFixedHex(4)
				if (hi === null) {
					this.syntaxError("Invalid Unicode escape", escPos)
					return null
				}
				// Combine UTF-16 surrogate pair escapes \uD800..\uDBFF followed by \uDC00..\uDFFF
				if (hi >= 0xd800 && hi <= 0xdbff) {
					if (
						this.peekCodeUnit(0) === 0x5c &&
						this.peekCodeUnit(1) === 0x75 &&
						this.peekCodeUnit(2) !== 0x7b
					) {
						const saved = this.pos
						this.pos += 2
						const lo = this.readFixedHex(4)
						if (lo !== null && lo >= 0xdc00 && lo <= 0xdfff) {
							return 0x10000 + ((hi - 0xd800) << 10) + (lo - 0xdc00)
						}
						this.pos = saved
					}
				}
				return hi
			}
			default: {
				if (isSyntaxChar(cu) || (inClass && cu === 0x2d)) {
					this.pos += 1
					return cu
				}
				this.syntaxError(`Invalid escape "\\${String.fromCharCode(cu)}"`, escPos)
				this.pos += 1
				return null
			}
		}
	}

	private readFixedHex(digits: number): number | null {
		let val = 0
		for (let i = 0; i < digits; i += 1) {
			const cu = this.peekCodeUnit()
			if (cu === -1 || !isHexDigit(cu)) return null
			val = (val << 4) | hexValue(cu)
			this.pos += 1
		}
		return val
	}

	private parseCharClass(): RegexAst {
		const openPos = this.pos
		this.pos += 1 // consume '['
		let negated = false
		if (this.peekCodeUnit() === 0x5e) {
			// '^'
			negated = true
			this.pos += 1
		}
		const collected: [number, number][] = []
		while (this.pos < this.source.length && this.peekCodeUnit() !== 0x5d) {
			const first = this.parseClassAtom()
			if (first.kind === "error") continue

			// Check for character range: `a-b` (when `-` is not immediately before `]`)
			if (
				this.peekCodeUnit() === 0x2d &&
				this.peekCodeUnit(1) !== 0x5d &&
				this.peekCodeUnit(1) !== -1
			) {
				const dashPos = this.pos
				this.pos += 1 // consume '-'
				const second = this.parseClassAtom()
				if (first.kind !== "char" || second.kind !== "char") {
					this.syntaxError("Invalid character class range", dashPos)
					continue
				}
				if (first.codePoint > second.codePoint) {
					this.syntaxError("Character class range out of order", dashPos)
					continue
				}
				collected.push([first.codePoint, second.codePoint])
			} else if (first.kind === "char") {
				collected.push([first.codePoint, first.codePoint])
			} else {
				for (let i = 0; i < first.ranges.length; i += 1) {
					const r = first.ranges[i]
					if (r !== undefined) collected.push([r[0], r[1]])
				}
			}
		}
		if (this.peekCodeUnit() !== 0x5d) {
			this.syntaxError("Unterminated character class", openPos)
		} else {
			this.pos += 1 // consume ']'
		}
		const normalized = normalizeCharClass(collected)
		const ranges = this.asciiCaseInsensitive ? foldAsciiCharClass(normalized) : normalized
		return { tag: "Class", ranges, negated }
	}

	private parseClassAtom(): ClassAtomResult {
		const cu = this.peekCodeUnit()
		if (cu === 0x5c) {
			const escPos = this.pos
			this.pos += 1
			const next = this.peekCodeUnit()
			if (next === -1) {
				this.syntaxError("Trailing backslash in character class", escPos)
				return { kind: "error" }
			}
			if (next === 0x30) {
				if (isAsciiDigit(this.peekCodeUnit(1))) {
					this.syntaxError("Invalid decimal escape in character class", escPos)
					this.pos += 1
					return { kind: "error" }
				}
				this.pos += 1
				return { kind: "char", codePoint: 0 }
			}
			const cls = this.tryParseClassEscape(escPos, next)
			if (cls !== undefined) {
				if (cls === null || cls.tag !== "Class") return { kind: "error" }
				return { kind: "class", ranges: effectiveCharClass(cls.ranges, cls.negated) }
			}
			const cp = this.parseCharEscapeAfterBackslash(escPos, next, true)
			if (cp === null) return { kind: "error" }
			return { kind: "char", codePoint: cp }
		}
		const cp = this.readCodePoint()
		return { kind: "char", codePoint: cp }
	}
}

/** Validates flags and parses a JavaScript `RegExp` into a normalized `RegexAst`. */
export function parseRegExp(
	kind: string,
	re: RegExp,
	asciiCaseInsensitive: boolean,
	problems: GrammarProblem[]
): RegexAst {
	const flags = re.flags
	let hasU = false
	let hasS = false
	let invalidFlag = false
	for (let i = 0; i < flags.length; i += 1) {
		const ch = flags.charCodeAt(i)
		if (ch === 0x75) {
			// 'u'
			hasU = true
		} else if (ch === 0x73) {
			// 's'
			hasS = true
		} else {
			invalidFlag = true
		}
	}
	if (!hasU || invalidFlag) {
		problems.push({ _tag: "UnsupportedRegexFlags", kind, flags })
		return EMPTY_CLASS_AST
	}
	const parser = new RegexParser(kind, re.source, hasS, asciiCaseInsensitive, problems)
	return parser.parse()
}

/** Parses a `TokenPattern` tree (`RegExp`, `And`, `Not`, `Or`, `Seq`) into a normalized `RegexAst`. */
export function parseTokenPattern(
	kind: string,
	pattern: TokenPattern,
	asciiCaseInsensitive: boolean,
	problems: GrammarProblem[]
): RegexAst {
	if (pattern instanceof RegExp) {
		return parseRegExp(kind, pattern, asciiCaseInsensitive, problems)
	}
	switch (pattern._tag) {
		case "And":
			return {
				tag: "And",
				left: parseTokenPattern(kind, pattern.left, asciiCaseInsensitive, problems),
				right: parseTokenPattern(kind, pattern.right, asciiCaseInsensitive, problems)
			}
		case "Not":
			return {
				tag: "Not",
				inner: parseTokenPattern(kind, pattern.inner, asciiCaseInsensitive, problems)
			}
		case "Or":
			return {
				tag: "Alt",
				options: pattern.options.map((opt) =>
					parseTokenPattern(kind, opt, asciiCaseInsensitive, problems)
				)
			}
		case "Seq":
			return {
				tag: "Concat",
				parts: pattern.parts.map((part) =>
					parseTokenPattern(kind, part, asciiCaseInsensitive, problems)
				)
			}
		default:
			return assertNever(pattern)
	}
}

/**
 * Returns the exact single UTF-8 string if `ast` matches exactly one string, otherwise `null`.
 */
export function extractConstantString(ast: RegexAst): string | null {
	switch (ast.tag) {
		case "Empty":
			return ""
		case "Literal":
			if (ast.codePoint >= SURROGATE_LO && ast.codePoint <= SURROGATE_HI) return null
			return String.fromCodePoint(ast.codePoint)
		case "Class": {
			const eff = effectiveCharClass(ast.ranges, ast.negated)
			if (eff.length === 1) {
				const r = eff[0]
				if (r !== undefined && r[0] === r[1]) {
					return String.fromCodePoint(r[0])
				}
			}
			return null
		}
		case "Concat": {
			let out = ""
			for (let i = 0; i < ast.parts.length; i += 1) {
				const part = ast.parts[i]
				if (part === undefined) continue
				const sub = extractConstantString(part)
				if (sub === null) return null
				out += sub
			}
			return out
		}
		case "Alt": {
			let agreed: string | null = null
			for (let i = 0; i < ast.options.length; i += 1) {
				const opt = ast.options[i]
				if (opt === undefined) continue
				const sub = extractConstantString(opt)
				if (sub === null) return null
				if (agreed === null) {
					agreed = sub
				} else if (agreed !== sub) {
					return null
				}
			}
			return agreed
		}
		case "Repeat": {
			const inner = extractConstantString(ast.inner)
			if (inner === null) return null
			if (inner === "") return ""
			if (ast.max === null || ast.min !== ast.max) return null
			if (ast.min === 0) return ""
			if (ast.min > 4096) return null
			return inner.repeat(ast.min)
		}
		case "And":
		case "Not":
			return null
		default:
			return assertNever(ast)
	}
}
