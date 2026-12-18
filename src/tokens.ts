import {
	assertNever,
	GrammarError,
	type GrammarProblem,
	type RegexFeature,
	type Token
} from "./errors.ts"
import { recoverKind } from "./internal/erased.ts"
import type { Span } from "./span.ts"

const UTF8_DEC = new TextDecoder("utf-8", { ignoreBOM: true })
const UTF8_ENC = new TextEncoder()

export const decodeUtf8 = (bytes: Uint8Array): string => UTF8_DEC.decode(bytes)
export const encodeUtf8 = (input: string | Uint8Array): Uint8Array =>
	typeof input === "string" ? UTF8_ENC.encode(input) : input

export function createToken<K extends string>(
	kind: K,
	span: Span,
	bytes: Uint8Array,
	origin: "source" | "inserted" | "replaced" = "source"
): Token<K> {
	let cached: string | undefined
	return {
		kind,
		span,
		origin,
		bytes,
		get text(): string {
			cached ??= decodeUtf8(bytes)
			return cached
		}
	}
}

export type EncRx =
	| { readonly tag: "Empty" }
	| { readonly tag: "Eps" }
	| {
			readonly tag: "Bytes"
			readonly w0: bigint
			readonly w1: bigint
			readonly w2: bigint
			readonly w3: bigint
	  }
	| { readonly tag: "Seq"; readonly a: EncRx; readonly b: EncRx }
	| { readonly tag: "Alt"; readonly a: EncRx; readonly b: EncRx }
	| { readonly tag: "Star"; readonly inner: EncRx }
	| { readonly tag: "And"; readonly a: EncRx; readonly b: EncRx }
	| { readonly tag: "Not"; readonly inner: EncRx }
	| { readonly tag: "UnicodeRange"; readonly lo: number; readonly hi: number }

export type TokenPattern =
	| RegExp
	| { readonly _tag: "And"; readonly left: TokenPattern; readonly right: TokenPattern }
	| { readonly _tag: "Not"; readonly inner: TokenPattern }
	| { readonly _tag: "Or"; readonly options: readonly [TokenPattern, ...TokenPattern[]] }
	| { readonly _tag: "Seq"; readonly parts: readonly [TokenPattern, ...TokenPattern[]] }

export type TokenSpec =
	| TokenPattern
	| {
			readonly pattern: TokenPattern
			readonly skip?: true
			readonly asciiCaseInsensitive?: true
			readonly overlap?: true
			readonly display?: string
	  }

export type ParseKind<S> = {
	[N in keyof S & string]: S[N] extends { readonly skip: true } ? never : N
}[keyof S & string]
export type SkipKind<S> = {
	[N in keyof S & string]: S[N] extends { readonly skip: true } ? N : never
}[keyof S & string]

export interface LexResult<K extends string, SK extends string = string> {
	readonly _skipKinds?: () => SK
	readonly tokens: readonly Token<K>[]
	readonly invalid: readonly Span[]
}
export interface CompiledTokenMeta {
	readonly declIndex: number
	readonly name: string
	readonly isSkip: boolean
	readonly parseKindId: number
	readonly overlap: boolean
	readonly display: string | undefined
	readonly rx: EncRx
	readonly constantString: string | null
}
export interface TokenSetInternal {
	readonly allTokens: readonly CompiledTokenMeta[]
	readonly parseTokens: readonly CompiledTokenMeta[]
	readonly skipTokens: readonly CompiledTokenMeta[]
	readonly kindToId: ReadonlyMap<string, number>
	readonly declByParseId: readonly number[]
}
export interface TokenSet<K extends string, SK extends string = string> {
	readonly _kinds?: () => readonly [K, SK]
	readonly kinds: readonly K[]
	readonly skipKinds: readonly SK[]
	lex(input: string | Uint8Array): LexResult<K, SK>
	readonly _internal: TokenSetInternal
}

/** Boolean regular-language combinators compiled by the Idris derivative lexer. */
export const rx = {
	and: (left: TokenPattern, right: TokenPattern): TokenPattern => ({ _tag: "And", left, right }),
	not: (inner: TokenPattern): TokenPattern => ({ _tag: "Not", inner }),
	exclude: (base: TokenPattern, excluded: TokenPattern): TokenPattern => ({
		_tag: "And",
		left: base,
		right: { _tag: "Not", inner: excluded }
	}),
	or: (...options: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern => ({
		_tag: "Or",
		options
	}),
	seq: (...parts: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern => ({
		_tag: "Seq",
		parts
	})
} as const

type ScalarRange = readonly [number, number]
const SURR_LO = 0xd800
const SURR_HI = 0xdfff
const MAX_CP = 0x10ffff
const MASK64 = 0xffff_ffff_ffff_ffffn
const ANY_UTF8_STAR: EncRx = { tag: "Star", inner: { tag: "UnicodeRange", lo: 0, hi: MAX_CP } }

const DIGIT_R: readonly ScalarRange[] = [[0x30, 0x39]]
const WORD_R: readonly ScalarRange[] = [
	[0x30, 0x39],
	[0x41, 0x5a],
	[0x5f, 0x5f],
	[0x61, 0x7a]
]
const SPACE_R: readonly ScalarRange[] = [
	[0x09, 0x0d],
	[0x20, 0x20],
	[0xa0, 0xa0],
	[0x1680, 0x1680],
	[0x2000, 0x200a],
	[0x2028, 0x2029],
	[0x202f, 0x202f],
	[0x205f, 0x205f],
	[0x3000, 0x3000],
	[0xfeff, 0xfeff]
]
const LINE_R: readonly ScalarRange[] = [
	[0x0a, 0x0a],
	[0x0d, 0x0d],
	[0x2028, 0x2029]
]
const ESC_CHAR = new Map<number, number>([
	[0x6e, 10],
	[0x72, 13],
	[0x74, 9],
	[0x66, 12],
	[0x76, 11],
	[0x30, 0]
])
const propCache = new Map<string, readonly ScalarRange[] | null>()

function normalizeRanges(input: readonly ScalarRange[]): readonly ScalarRange[] {
	const split: [number, number][] = []
	for (const [rLo, rHi] of input) {
		const lo = Math.max(0, rLo)
		const hi = Math.min(MAX_CP, rHi)
		if (lo > hi) continue
		if (lo <= SURR_HI && hi >= SURR_LO) {
			if (lo < SURR_LO) split.push([lo, SURR_LO - 1])
			if (hi > SURR_HI) split.push([SURR_HI + 1, hi])
		} else split.push([lo, hi])
	}
	if (split.length <= 1) return split
	const merged: [number, number][] = []
	for (const [lo, hi] of split.toSorted((a, b) => a[0] - b[0] || a[1] - b[1])) {
		const prev = merged[merged.length - 1]
		if (prev !== undefined && lo <= prev[1] + 1) prev[1] = Math.max(prev[1], hi)
		else merged.push([lo, hi])
	}
	return merged
}

function negateRanges(ranges: readonly ScalarRange[]): readonly ScalarRange[] {
	const out: [number, number][] = []
	let cur = 0
	for (const [lo, hi] of ranges) {
		if (cur < lo) out.push([cur, lo - 1])
		cur = hi + 1
	}
	if (cur <= MAX_CP) out.push([cur, MAX_CP])
	return normalizeRanges(out)
}

function foldAscii(ranges: readonly ScalarRange[]): readonly ScalarRange[] {
	const out: ScalarRange[] = [...ranges]
	for (const [lo, hi] of ranges) {
		if (Math.max(lo, 65) <= Math.min(hi, 90))
			out.push([Math.max(lo, 65) + 32, Math.min(hi, 90) + 32])
		if (Math.max(lo, 97) <= Math.min(hi, 122))
			out.push([Math.max(lo, 97) - 32, Math.min(hi, 122) - 32])
	}
	return normalizeRanges(out)
}

function lookupUnicodeProp(name: string): readonly ScalarRange[] | null {
	const cached = propCache.get(name)
	if (cached !== undefined) return cached
	let re: RegExp
	try {
		re = new RegExp(`^\\p{${name}}$`, "u")
	} catch {
		propCache.set(name, null)
		return null
	}
	const out: [number, number][] = []
	let start = -1
	let prev = -1
	for (let cp = 0; cp <= MAX_CP; cp += 1) {
		if (cp >= SURR_LO && cp <= SURR_HI) {
			if (start !== -1) {
				out.push([start, prev])
				start = -1
			}
			continue
		}
		if (re.test(String.fromCodePoint(cp))) {
			if (start === -1) start = cp
			prev = cp
		} else if (start !== -1) {
			out.push([start, prev])
			start = -1
		}
	}
	if (start !== -1) out.push([start, prev])
	propCache.set(name, out)
	return out
}

const ESC_CLASS = new Map<number, readonly ScalarRange[]>([
	[0x64, DIGIT_R],
	[0x44, negateRanges(DIGIT_R)],
	[0x77, WORD_R],
	[0x57, negateRanges(WORD_R)],
	[0x73, SPACE_R],
	[0x53, negateRanges(SPACE_R)]
])

const rxSeq = (a: EncRx, b: EncRx): EncRx =>
	a.tag === "Empty" || b.tag === "Empty"
		? { tag: "Empty" }
		: a.tag === "Eps"
			? b
			: b.tag === "Eps"
				? a
				: { tag: "Seq", a, b }
const rxAlt = (a: EncRx, b: EncRx): EncRx =>
	a.tag === "Empty" ? b : b.tag === "Empty" ? a : { tag: "Alt", a, b }

function rxFromRanges(ranges: readonly ScalarRange[]): EncRx {
	let w0 = 0n
	let w1 = 0n
	const uni: EncRx[] = []
	for (const [lo, hi] of ranges) {
		for (let b = lo; b <= Math.min(hi, 127); b += 1) {
			if (b < 64) w0 |= 1n << BigInt(b)
			else w1 |= 1n << BigInt(b - 64)
		}
		if (hi >= 128) uni.push({ tag: "UnicodeRange", lo: Math.max(lo, 128), hi })
	}
	let res: EncRx =
		(w0 | w1) !== 0n
			? { tag: "Bytes", w0: w0 & MASK64, w1: w1 & MASK64, w2: 0n, w3: 0n }
			: { tag: "Empty" }
	for (const u of uni) res = rxAlt(res, u)
	return res
}

const rxCp = (cp: number, fold: boolean): EncRx =>
	cp >= SURR_LO && cp <= SURR_HI
		? { tag: "Empty" }
		: rxFromRanges(fold ? foldAscii([[cp, cp]]) : [[cp, cp]])

function rxRepeat(inner: EncRx, min: number, max: number | null): EncRx {
	let head: EncRx = { tag: "Eps" }
	for (let i = 0; i < min; i += 1) head = rxSeq(head, inner)
	if (max === null) return rxSeq(head, { tag: "Star", inner })
	let tail: EncRx = { tag: "Eps" }
	for (let i = min; i < max; i += 1) tail = rxAlt({ tag: "Eps" }, rxSeq(inner, tail))
	return rxSeq(head, tail)
}

function parseRegexSource(
	kind: string,
	src: string,
	dotAll: boolean,
	fold: boolean,
	problems: GrammarProblem[]
): EncRx {
	let pos = 0
	const peek = (off = 0): number => (pos + off < src.length ? src.charCodeAt(pos + off) : -1)
	const err = (message: string, at = pos): void => {
		problems.push({ _tag: "RegexSyntax", kind, message, at })
	}
	const unsup = (feature: RegexFeature, at = pos): void => {
		problems.push({ _tag: "UnsupportedRegexFeature", kind, feature, at })
	}
	const readCp = (): number => {
		const cp = src.codePointAt(pos)
		if (cp === undefined) return -1
		pos += cp > 0xffff ? 2 : 1
		return cp
	}
	const readHex = (n: number, at: number): number | null => {
		const s = src.slice(pos, pos + n)
		if (s.length !== n || !/^[0-9a-fA-F]+$/u.test(s)) {
			err(`Expected ${n} hex digits`, at)
			return null
		}
		pos += n
		return Number.parseInt(s, 16)
	}

	function parseEscape(inClass: boolean): number | readonly ScalarRange[] | null {
		const start = pos
		pos += 1
		const cu = peek()
		if (cu < 0) {
			err("Trailing backslash", start)
			return null
		}
		if (cu >= 0x31 && cu <= 0x39 && !inClass) {
			unsup("backreference", start)
			pos += 1
			return null
		}
		pos += 1
		const simple = ESC_CHAR.get(cu)
		if (simple !== undefined) return simple
		const cls = ESC_CLASS.get(cu)
		if (cls !== undefined) return cls
		if (cu === 0x78) return readHex(2, start)
		if (cu === 0x75) {
			if (peek() !== 0x7b) return readHex(4, start)
			const end = src.indexOf("}", pos + 1)
			const hex = end >= 0 ? src.slice(pos + 1, end) : ""
			if (end < 0 || !/^[0-9a-fA-F]+$/u.test(hex)) {
				err("Invalid \\u{...} escape", start)
				return null
			}
			pos = end + 1
			const val = Number.parseInt(hex, 16)
			if (val > MAX_CP) {
				err("Code point out of range", start)
				return null
			}
			return val
		}
		if (cu === 0x70 || cu === 0x50) {
			const end = peek() === 0x7b ? src.indexOf("}", pos + 1) : -1
			if (end < 0) {
				err("Invalid \\p{...} escape", start)
				return null
			}
			const name = src.slice(pos + 1, end)
			pos = end + 1
			const rs = lookupUnicodeProp(name)
			if (rs === null) {
				problems.push({ _tag: "UnknownUnicodeProperty", kind, name })
				return null
			}
			return cu === 0x50 ? negateRanges(rs) : rs
		}
		return cu
	}

	function parseClass(): EncRx {
		const start = pos
		pos += 1
		const neg = peek() === 0x5e
		if (neg) pos += 1
		const ranges: ScalarRange[] = []
		while (pos < src.length && peek() !== 0x5d) {
			const first = peek() === 0x5c ? parseEscape(true) : readCp()
			if (first === null || first === -1) continue
			if (typeof first === "number" && peek() === 0x2d && peek(1) !== 0x5d && peek(1) >= 0) {
				pos += 1
				const second = peek() === 0x5c ? parseEscape(true) : readCp()
				if (typeof second === "number" && second >= first) ranges.push([first, second])
				else err("Invalid character class range", pos)
			} else if (typeof first === "number") ranges.push([first, first])
			else ranges.push(...first)
		}
		if (peek() === 0x5d) pos += 1
		else err("Unclosed '['", start)
		let norm = normalizeRanges(ranges)
		if (fold) norm = foldAscii(norm)
		return rxFromRanges(neg ? negateRanges(norm) : norm)
	}

	function parseGroup(): EncRx | null {
		const start = pos
		pos += 1
		if (peek() === 0x3f) {
			const n1 = peek(1)
			if (n1 === 0x3a) pos += 2
			else if (n1 === 0x3c && peek(2) !== 0x3d && peek(2) !== 0x21) {
				const end = src.indexOf(">", pos + 2)
				if (end < 0) {
					err("Unterminated named group", start)
					pos = src.length
					return null
				}
				pos = end + 1
			} else if (n1 === 0x3d || n1 === 0x21 || n1 === 0x3c) {
				unsup("lookaround", start)
				pos += n1 === 0x3c ? 3 : 2
			} else {
				err("Unsupported group syntax", start)
				pos += 1
			}
		}
		const inner = parseAlt()
		if (peek() === 0x29) pos += 1
		else err("Unclosed '('", start)
		return inner
	}

	function parseTerm(): EncRx | null {
		const cu = peek()
		if (cu === 0x5e || cu === 0x24) {
			unsup("anchor")
			pos += 1
			return null
		}
		if (cu === 0x5c && (peek(1) === 0x62 || peek(1) === 0x42)) {
			unsup("wordBoundary")
			pos += 2
			return null
		}
		let atom: EncRx | null
		if (cu === 0x2e) {
			pos += 1
			atom = rxFromRanges(dotAll ? normalizeRanges([[0, MAX_CP]]) : negateRanges(LINE_R))
		} else if (cu === 0x5b) atom = parseClass()
		else if (cu === 0x28) atom = parseGroup()
		else if (cu === 0x5c) {
			const esc = parseEscape(false)
			atom =
				esc === null
					? null
					: typeof esc === "number"
						? rxCp(esc, fold)
						: rxFromRanges(fold ? foldAscii(esc) : esc)
		} else if (cu === 0x2a || cu === 0x2b || cu === 0x3f || cu === 0x7b || cu === 0x29) {
			err(`Unexpected '${String.fromCharCode(cu)}'`)
			pos += 1
			return null
		} else {
			const cp = readCp()
			atom = cp < 0 ? null : rxCp(cp, fold)
		}
		if (atom === null) return null

		const q = peek()
		let bounds: readonly [number, number | null] | null = null
		if (q === 0x2a) {
			pos += 1
			bounds = [0, null]
		} else if (q === 0x2b) {
			pos += 1
			bounds = [1, null]
		} else if (q === 0x3f) {
			pos += 1
			bounds = [0, 1]
		} else if (q === 0x7b) {
			const m = /^\{(\d+)(?:,(\d*))?\}/u.exec(src.slice(pos))
			if (m !== null) {
				const lo = Number(m[1])
				const hi = m[2] === undefined ? lo : m[2] === "" ? null : Number(m[2])
				pos += m[0].length
				if (hi !== null && hi < lo) {
					err("Quantifier max < min")
					return { tag: "Empty" }
				}
				bounds = [lo, hi]
			}
		}
		if (bounds === null) return atom
		if (peek() === 0x3f) {
			unsup("lazyQuantifier")
			pos += 1
		}
		return rxRepeat(atom, bounds[0], bounds[1])
	}

	function parseSeq(): EncRx {
		let acc: EncRx = { tag: "Eps" }
		while (pos < src.length && peek() !== 0x7c && peek() !== 0x29) {
			const t = parseTerm()
			if (t !== null) acc = rxSeq(acc, t)
		}
		return acc
	}
	function parseAlt(): EncRx {
		let acc = parseSeq()
		while (peek() === 0x7c) {
			pos += 1
			acc = rxAlt(acc, parseSeq())
		}
		return acc
	}

	const res = parseAlt()
	if (pos < src.length) err("Unexpected trailing character")
	return res
}

function parseTokenPattern(
	kind: string,
	pat: TokenPattern,
	fold: boolean,
	problems: GrammarProblem[]
): EncRx {
	if (pat instanceof RegExp) {
		let dotAll = false
		let ci = fold
		for (const f of pat.flags) {
			if (f === "u") continue
			if (f === "s") dotAll = true
			else if (f === "i") ci = true
			else {
				problems.push({ _tag: "UnsupportedRegexFlags", kind, flags: pat.flags })
				return { tag: "Empty" }
			}
		}
		return parseRegexSource(kind, pat.source, dotAll, ci, problems)
	}
	switch (pat._tag) {
		case "And":
			return {
				tag: "And",
				a: parseTokenPattern(kind, pat.left, fold, problems),
				b: parseTokenPattern(kind, pat.right, fold, problems)
			}
		case "Not":
			return {
				tag: "And",
				a: ANY_UTF8_STAR,
				b: { tag: "Not", inner: parseTokenPattern(kind, pat.inner, fold, problems) }
			}
		case "Or":
			return pat.options.reduce<EncRx>(
				(acc, o) => rxAlt(acc, parseTokenPattern(kind, o, fold, problems)),
				{ tag: "Empty" }
			)
		case "Seq":
			return pat.parts.reduce<EncRx>(
				(acc, p) => rxSeq(acc, parseTokenPattern(kind, p, fold, problems)),
				{ tag: "Eps" }
			)
		default:
			return assertNever(pat)
	}
}

function extractConstantString(r: EncRx): string | null {
	const bytes: number[] = []
	const walk = (n: EncRx): boolean => {
		if (n.tag === "Eps") return true
		if (n.tag === "Seq") return walk(n.a) && walk(n.b)
		if (n.tag === "UnicodeRange" && n.lo === n.hi) {
			bytes.push(...UTF8_ENC.encode(String.fromCodePoint(n.lo)))
			return true
		}
		if (n.tag === "Bytes" && n.w2 === 0n && n.w3 === 0n) {
			const w = n.w0 !== 0n && n.w1 === 0n ? n.w0 : n.w0 === 0n && n.w1 !== 0n ? n.w1 : 0n
			if (w === 0n || (w & (w - 1n)) !== 0n) return false
			let bit = n.w1 !== 0n ? 64 : 0
			for (let t = w; (t & 1n) === 0n; t >>= 1n) bit += 1
			bytes.push(bit)
			return true
		}
		return false
	}
	return walk(r) ? decodeUtf8(new Uint8Array(bytes)) : null
}

type TokenLexBackend = (internal: TokenSetInternal, input: Uint8Array) => LexResult<string, string>
let tokenLexBackend: TokenLexBackend | null = null
export function registerTokenLexBackend(fn: TokenLexBackend): void {
	tokenLexBackend = fn
}

/** Declares a typed token vocabulary compiled by the Idris Wasm64 derivative DFA lexer. */
export function tokens<const S extends Readonly<Record<string, TokenSpec>>>(
	specs: S
): TokenSet<ParseKind<S>, SkipKind<S>> {
	const problems: GrammarProblem[] = []
	const allTokens: CompiledTokenMeta[] = []
	const parseTokens: CompiledTokenMeta[] = []
	const skipTokens: CompiledTokenMeta[] = []
	const kindToId = new Map<string, number>()
	const declByParseId: number[] = []

	for (const [name, rawSpec] of Object.entries(specs)) {
		if (!/^[A-Za-z_][A-Za-z0-9_]*$/u.test(name)) problems.push({ _tag: "InvalidTokenName", name })
		const isPat = rawSpec instanceof RegExp || "_tag" in rawSpec
		const pattern: TokenPattern = isPat ? rawSpec : rawSpec.pattern
		const isSkip = !isPat && rawSpec.skip === true
		const overlap = !isPat && rawSpec.overlap === true
		if (isSkip && overlap) problems.push({ _tag: "OverlapOnSkipToken", kind: name })
		const before = problems.length
		const encRx = parseTokenPattern(
			name,
			pattern,
			!isPat && rawSpec.asciiCaseInsensitive === true,
			problems
		)
		const meta: CompiledTokenMeta = {
			declIndex: allTokens.length,
			name,
			isSkip,
			parseKindId: isSkip ? -1 : parseTokens.length,
			overlap,
			display: isPat ? undefined : rawSpec.display,
			rx: encRx,
			constantString: problems.length === before ? extractConstantString(encRx) : null
		}
		allTokens.push(meta)
		if (isSkip) skipTokens.push(meta)
		else {
			kindToId.set(name, parseTokens.length)
			declByParseId.push(meta.declIndex)
			parseTokens.push(meta)
		}
	}
	if (parseTokens.length === 0) problems.push({ _tag: "NoParseKinds" })
	const firstProblem = problems[0]
	if (firstProblem !== undefined) throw new GrammarError([firstProblem, ...problems.slice(1)])

	const internal: TokenSetInternal = { allTokens, parseTokens, skipTokens, kindToId, declByParseId }
	return {
		kinds: parseTokens.map((t) => recoverKind<ParseKind<S>>(t.name)),
		skipKinds: skipTokens.map((t) => recoverKind<SkipKind<S>>(t.name)),
		lex(input: string | Uint8Array): LexResult<ParseKind<S>, SkipKind<S>> {
			if (tokenLexBackend === null) throw new Error("Typecomb kernel not initialized")
			const raw = tokenLexBackend(internal, encodeUtf8(input))
			return {
				tokens: raw.tokens.map((t) =>
					createToken(recoverKind<ParseKind<S>>(t.kind), t.span, t.bytes, t.origin)
				),
				invalid: raw.invalid
			}
		},
		_internal: internal
	}
}
