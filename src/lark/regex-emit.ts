import { assertNever } from "../errors.ts"
import { effectiveCharClass, extractConstantString, negateCharClass } from "../lex/regex-parse.ts"
import type { CharClass, RegexAst } from "../lex/types.ts"

/** Character classes larger than this byte size are factored into shared `U_k` helper terminals. */
export const LARGE_CLASS_THRESHOLD = 512

const VALID_UTF8_STAR = "/(?s:.*)/"
const IMPOSSIBLE_TERMINAL = '("a" & "b")'

export interface SharedClassHelper {
	readonly name: string
	readonly regexBody: string
	readonly byteLength: number
}

interface EmittedRegex {
	readonly text: string
	/** 0 = Alt, 1 = Concat, 2 = Repeat, 3 = Atom */
	readonly prec: 0 | 1 | 2 | 3
}

interface EmittedTerm {
	readonly text: string
	/** 0 = Alt, 1 = And, 2 = Concat, 3 = Repeat, 4 = Atom */
	readonly prec: 0 | 1 | 2 | 3 | 4
}

type SerializedClass =
	| { readonly kind: "empty" }
	| { readonly kind: "any" }
	| { readonly kind: "single"; readonly codePoint: number }
	| { readonly kind: "class"; readonly text: string }

function hex2(cp: number): string {
	return cp.toString(16).padStart(2, "0")
}

function hex4(cp: number): string {
	return cp.toString(16).padStart(4, "0")
}

/**
 * Formats a constant UTF-8 string as an OpenAI/`hadal`-compatible Lark quoted string literal `"..."`.
 * Escapes `\"`, `\\`, `\n`, `\r`, `\t`, `\xHH` for C0 controls `< 0x20` and DEL `0x7f`,
 * and `\uHHHH` for C1 controls / Unicode line separators. Supplementary scalars emit as valid UTF-8.
 */
export function formatLarkString(str: string): string {
	let out = '"'
	for (let i = 0; i < str.length;) {
		const cp = str.codePointAt(i)
		if (cp === undefined) break
		i += cp > 0xffff ? 2 : 1
		if (cp === 0x22) {
			out += '\\"'
		} else if (cp === 0x5c) {
			out += "\\\\"
		} else if (cp === 0x0a) {
			out += "\\n"
		} else if (cp === 0x0d) {
			out += "\\r"
		} else if (cp === 0x09) {
			out += "\\t"
		} else if (cp < 0x20 || cp === 0x7f) {
			out += `\\x${hex2(cp)}`
		} else if ((cp >= 0x80 && cp <= 0x9f) || cp === 0x2028 || cp === 0x2029) {
			out += `\\u${hex4(cp)}`
		} else {
			out += String.fromCodePoint(cp)
		}
	}
	out += '"'
	return out
}

/** Formats one scalar inside a regex character class `[...]`, escaping all hadal/llguidance class metachars and `/`. */
export function formatClassChar(cp: number): string {
	if (cp === 0x09) return "\\t"
	if (cp === 0x0a) return "\\n"
	if (cp === 0x0d) return "\\r"
	if (cp < 0x20 || cp === 0x7f) return `\\x${hex2(cp)}`
	switch (cp) {
		case 0x5c: // \
			return "\\\\"
		case 0x5d: // ]
			return "\\]"
		case 0x5b: // [
			return "\\["
		case 0x2d: // -
			return "\\-"
		case 0x5e: // ^
			return "\\^"
		case 0x26: // &
			return "\\&"
		case 0x7e: // ~
			return "\\~"
		case 0x2f: // /
			return "\\/"
		default:
			break
	}
	if (cp >= 0x20 && cp <= 0x7e) {
		return String.fromCharCode(cp)
	}
	if (cp <= 0xffff) {
		return `\\u${hex4(cp)}`
	}
	return `\\u{${cp.toString(16)}}`
}

/** Formats one scalar outside `[...]` inside `/.../`, escaping all regex syntax characters and `/`. */
export function formatAtomChar(cp: number): string {
	if (cp === 0x09) return "\\t"
	if (cp === 0x0a) return "\\n"
	if (cp === 0x0d) return "\\r"
	if (cp < 0x20 || cp === 0x7f) return `\\x${hex2(cp)}`
	switch (cp) {
		case 0x5c: // \
		case 0x2e: // .
		case 0x2b: // +
		case 0x2a: // *
		case 0x3f: // ?
		case 0x28: // (
		case 0x29: // )
		case 0x7c: // |
		case 0x5b: // [
		case 0x5d: // ]
		case 0x7b: // {
		case 0x7d: // }
		case 0x5e: // ^
		case 0x24: // $
		case 0x2f: // /
			return `\\${String.fromCharCode(cp)}`
		default:
			break
	}
	if (cp >= 0x20 && cp <= 0x7e) {
		return String.fromCharCode(cp)
	}
	if (cp <= 0xffff) {
		return `\\u${hex4(cp)}`
	}
	return `\\u{${cp.toString(16)}}`
}

function encodeCharRanges(ranges: CharClass): string {
	let out = ""
	for (let i = 0; i < ranges.length; i += 1) {
		const r = ranges[i]
		if (r === undefined) continue
		const lo = r[0]
		const hi = r[1]
		if (lo === hi) {
			out += formatClassChar(lo)
		} else if (hi === lo + 1) {
			out += formatClassChar(lo) + formatClassChar(hi)
		} else {
			out += `${formatClassChar(lo)}-${formatClassChar(hi)}`
		}
	}
	return out
}

/** Serializes a normalized `CharClass` + polarity into portable OpenAI/`hadal` regex form. */
export function serializeCharClass(ranges: CharClass, negated: boolean): SerializedClass {
	const eff = effectiveCharClass(ranges, negated)
	if (eff.length === 0) {
		return { kind: "empty" }
	}
	const comp = negateCharClass(eff)
	if (comp.length === 0) {
		return { kind: "any" }
	}
	if (eff.length === 1) {
		const only = eff[0]
		if (only !== undefined && only[0] === only[1]) {
			return { kind: "single", codePoint: only[0] }
		}
	}
	const posText = `[${encodeCharRanges(eff)}]`
	const negText = `[^${encodeCharRanges(comp)}]`
	if (negated) {
		return { kind: "class", text: negText.length <= posText.length ? negText : posText }
	}
	return { kind: "class", text: posText.length <= negText.length ? posText : negText }
}

function formatQuantifierSuffix(min: number, max: number | null): string {
	if (min === 0 && max === 1) return "?"
	if (min === 0 && max === null) return "*"
	if (min === 1 && max === null) return "+"
	if (max === min) return `{${min}}`
	if (max === null) return `{${min},}`
	return `{${min},${max}}`
}

/**
 * Stateful portable regex & Lark terminal emitter shared across one `emitLark()` invocation.
 * Factors repeated large `CharClass`es (> 512 bytes) into shared `U_0`, `U_1`, ... helper terminals
 * and tracks `maxRegexBytes` across all emitted `/.../` literals.
 */
export class LarkRegexEmitter {
	private readonly classCache = new Map<string, string>()
	private readonly helpersList: SharedClassHelper[] = []
	private maxRegexBytesSeen = 0

	get helpers(): readonly SharedClassHelper[] {
		return this.helpersList
	}

	get maxRegexBytes(): number {
		return this.maxRegexBytesSeen
	}

	private recordRegexBody(body: string): string {
		const bytes = Buffer.byteLength(body, "utf8")
		if (bytes > this.maxRegexBytesSeen) {
			this.maxRegexBytesSeen = bytes
		}
		return `/${body}/`
	}

	private internLargeClass(classText: string): string {
		const existing = this.classCache.get(classText)
		if (existing !== undefined) return existing
		const name = `U_${this.helpersList.length}`
		const byteLength = Buffer.byteLength(classText, "utf8")
		if (byteLength > this.maxRegexBytesSeen) {
			this.maxRegexBytesSeen = byteLength
		}
		this.classCache.set(classText, name)
		this.helpersList.push({ name, regexBody: classText, byteLength })
		return name
	}

	/**
	 * Emits a token's complete Lark terminal definition RHS, applying optional priority subtraction
	 * `& ~(T_a | T_b)` with guaranteed valid-UTF-8 base operand.
	 */
	emitTokenRhs(
		ast: RegexAst,
		constantString: string | null,
		subtractNames: readonly string[]
	): string {
		const base: EmittedTerm =
			constantString !== null
				? { text: formatLarkString(constantString), prec: 4 }
				: this.emitTerm(ast)

		if (subtractNames.length === 0) {
			return base.text
		}
		const baseStr = base.prec < 1 ? `(${base.text})` : base.text
		const excl = subtractNames.join(" | ")
		return `${baseStr} & ~(${excl})`
	}

	/** Emits a `RegexAst` as a Lark terminal expression (valid UTF-8 by construction). */
	emitTerm(ast: RegexAst): EmittedTerm {
		const constStr = extractConstantString(ast)
		if (constStr !== null) {
			return { text: formatLarkString(constStr), prec: 4 }
		}
		if (this.canEmitPureRegex(ast)) {
			const body = this.emitPureRegex(ast).text
			return { text: this.recordRegexBody(body), prec: 4 }
		}
		return this.emitComplexTerm(ast)
	}

	private canEmitPureRegex(ast: RegexAst): boolean {
		switch (ast.tag) {
			case "Empty":
			case "Literal":
				return true
			case "Class": {
				const ser = serializeCharClass(ast.ranges, ast.negated)
				if (ser.kind === "empty") return false
				if (ser.kind === "class" && Buffer.byteLength(ser.text, "utf8") > LARGE_CLASS_THRESHOLD) {
					return false
				}
				return true
			}
			case "Concat":
				for (const part of ast.parts) {
					if (!this.canEmitPureRegex(part)) return false
				}
				return true
			case "Alt":
				if (ast.options.length === 0) return false
				for (const opt of ast.options) {
					if (!this.canEmitPureRegex(opt)) return false
				}
				return true
			case "Repeat":
				return this.canEmitPureRegex(ast.inner)
			case "And":
			case "Not":
				return false
			default:
				return assertNever(ast)
		}
	}

	private emitPureRegex(ast: RegexAst): EmittedRegex {
		switch (ast.tag) {
			case "Empty":
				return { text: "(?:)", prec: 3 }
			case "Literal":
				return { text: formatAtomChar(ast.codePoint), prec: 3 }
			case "Class": {
				const ser = serializeCharClass(ast.ranges, ast.negated)
				switch (ser.kind) {
					case "any":
						return { text: "(?s:.)", prec: 3 }
					case "single":
						return { text: formatAtomChar(ser.codePoint), prec: 3 }
					case "class":
						return { text: ser.text, prec: 3 }
					case "empty":
						return { text: "(?:)", prec: 3 }
					default:
						return assertNever(ser)
				}
			}
			case "Concat": {
				const nonEmpty: EmittedRegex[] = []
				for (const part of ast.parts) {
					if (part.tag === "Empty") continue
					nonEmpty.push(this.emitPureRegex(part))
				}
				if (nonEmpty.length === 0) return { text: "(?:)", prec: 3 }
				if (nonEmpty.length === 1 && nonEmpty[0] !== undefined) return nonEmpty[0]
				let out = ""
				for (const piece of nonEmpty) {
					out += piece.prec < 1 ? `(?:${piece.text})` : piece.text
				}
				return { text: out, prec: 1 }
			}
			case "Alt": {
				if (ast.options.length === 1 && ast.options[0] !== undefined) {
					return this.emitPureRegex(ast.options[0])
				}
				const parts: string[] = []
				for (const opt of ast.options) {
					parts.push(this.emitPureRegex(opt).text)
				}
				return { text: parts.join("|"), prec: 0 }
			}
			case "Repeat": {
				if (ast.min === 0 && ast.max === 0) {
					return { text: "(?:)", prec: 3 }
				}
				const inner = this.emitPureRegex(ast.inner)
				if (ast.min === 1 && ast.max === 1) {
					return inner
				}
				// Quantifier of quantifier is forbidden in hadal/ECMA-262: require prec === 3 (Atom).
				const atom = inner.prec < 3 ? `(?:${inner.text})` : inner.text
				return { text: `${atom}${formatQuantifierSuffix(ast.min, ast.max)}`, prec: 2 }
			}
			case "And":
			case "Not":
				// Unreachable because canEmitPureRegex returned true.
				return { text: "(?:)", prec: 3 }
			default:
				return assertNever(ast)
		}
	}

	private emitComplexTerm(ast: RegexAst): EmittedTerm {
		switch (ast.tag) {
			case "Empty":
				return { text: '""', prec: 4 }
			case "Literal":
				return { text: formatLarkString(String.fromCodePoint(ast.codePoint)), prec: 4 }
			case "Class": {
				const ser = serializeCharClass(ast.ranges, ast.negated)
				switch (ser.kind) {
					case "empty":
						return { text: IMPOSSIBLE_TERMINAL, prec: 4 }
					case "any":
						return { text: this.recordRegexBody("(?s:.)"), prec: 4 }
					case "single":
						return { text: formatLarkString(String.fromCodePoint(ser.codePoint)), prec: 4 }
					case "class": {
						if (Buffer.byteLength(ser.text, "utf8") > LARGE_CLASS_THRESHOLD) {
							return { text: this.internLargeClass(ser.text), prec: 4 }
						}
						return { text: this.recordRegexBody(ser.text), prec: 4 }
					}
					default:
						return assertNever(ser)
				}
			}
			case "Concat": {
				const pieces: EmittedTerm[] = []
				for (const part of ast.parts) {
					if (part.tag === "Empty") continue
					pieces.push(this.emitTerm(part))
				}
				if (pieces.length === 0) return { text: '""', prec: 4 }
				if (pieces.length === 1 && pieces[0] !== undefined) return pieces[0]
				const rendered = pieces.map((p) => (p.prec < 2 ? `(${p.text})` : p.text))
				return { text: rendered.join(" "), prec: 2 }
			}
			case "Alt": {
				if (ast.options.length === 0) return { text: IMPOSSIBLE_TERMINAL, prec: 4 }
				if (ast.options.length === 1 && ast.options[0] !== undefined) {
					return this.emitTerm(ast.options[0])
				}
				const rendered = ast.options.map((opt) => this.emitTerm(opt).text)
				return { text: rendered.join(" | "), prec: 0 }
			}
			case "Repeat": {
				if (ast.min === 0 && ast.max === 0) return { text: '""', prec: 4 }
				const inner = this.emitTerm(ast.inner)
				if (ast.min === 1 && ast.max === 1) return inner
				// Wrap anything weaker than Atom (including another Repeat or ~(...) & ...) in parens.
				const atom = inner.prec < 4 ? `(${inner.text})` : inner.text
				return { text: `${atom}${formatQuantifierSuffix(ast.min, ast.max)}`, prec: 3 }
			}
			case "And": {
				// Avoid redundant `/(?s:.*)/ &` when the right operand is `Not` and left is already valid UTF-8.
				const left = this.emitTerm(ast.left)
				const leftStr = left.prec < 1 ? `(${left.text})` : left.text
				if (ast.right.tag === "Not") {
					const negInner = this.emitTerm(ast.right.inner)
					return { text: `${leftStr} & ~(${negInner.text})`, prec: 1 }
				}
				const right = this.emitTerm(ast.right)
				const rightStr = right.prec < 1 ? `(${right.text})` : right.text
				return { text: `${leftStr} & ${rightStr}`, prec: 1 }
			}
			case "Not": {
				// Bare `~(...)` in hadal/llguidance is raw-byte complement; intersect with valid UTF-8 `/(?s:.*)/`.
				const inner = this.emitTerm(ast.inner)
				this.recordRegexBody("(?s:.*)")
				return { text: `${VALID_UTF8_STAR} & ~(${inner.text})`, prec: 1 }
			}
			default:
				return assertNever(ast)
		}
	}
}
