import fc from "fast-check"
import { describe, expect, it } from "vitest"
import { GrammarError } from "../src/errors.ts"
import { createCounters, TESTING_CONFIG } from "../src/internal/testing.ts"
import { ECMASCRIPT_SPACE_RANGES } from "../src/lex/regex-parse.ts"
import { UNICODE_PROPERTIES } from "../src/lex/unicode-tables.ts"
import { encodeScalarUtf8, scalarRangeToUtf8Sequences } from "../src/lex/utf8-ranges.ts"
import { decodeUtf8, encodeUtf8, utf8ScalarWidth } from "../src/lex/utf8.ts"
import { rx, tokens } from "../src/tokens.ts"
import type { TokenSet } from "../src/tokens.ts"
import { jsRegexLex } from "./reference/js-regex-lexer.ts"
import type { JsOracleTokenSpec } from "./reference/js-regex-lexer.ts"

function catchGrammarError(fn: () => unknown): GrammarError {
	try {
		fn()
	} catch (err) {
		if (err instanceof GrammarError) return err
		throw err
	}
	throw new Error("Expected GrammarError to be thrown")
}

function bytesEqual(a: Uint8Array, b: Uint8Array): boolean {
	if (a.length !== b.length) return false
	for (let i = 0; i < a.length; i += 1) {
		if (a[i] !== b[i]) return false
	}
	return true
}

function concatBytes(chunks: readonly Uint8Array[]): Uint8Array {
	let total = 0
	for (const c of chunks) total += c.length
	const out = new Uint8Array(total)
	let off = 0
	for (const c of chunks) {
		out.set(c, off)
		off += c.length
	}
	return out
}

function inEcmascriptSpaceRanges(cp: number): boolean {
	for (const [lo, hi] of ECMASCRIPT_SPACE_RANGES) {
		if (cp >= lo && cp <= hi) return true
	}
	return false
}

function measureDfaSteps(lexFn: (input: Uint8Array) => unknown, input: Uint8Array): number {
	const counters = createCounters()
	TESTING_CONFIG.counters = counters
	try {
		lexFn(input)
		return counters.dfaSteps
	} finally {
		TESTING_CONFIG.counters = null
	}
}

function applyByteEdit(
	oldBytes: Uint8Array,
	startByte: number,
	oldEndByte: number,
	inserted: Uint8Array
): {
	readonly newInput: Uint8Array
	readonly edit: { startByte: number; oldEndByte: number; newEndByte: number }
} {
	const newInput = new Uint8Array(startByte + inserted.length + (oldBytes.length - oldEndByte))
	newInput.set(oldBytes.subarray(0, startByte), 0)
	newInput.set(inserted, startByte)
	newInput.set(oldBytes.subarray(oldEndByte), startByte + inserted.length)
	return {
		newInput,
		edit: { startByte, oldEndByte, newEndByte: startByte + inserted.length }
	}
}

function mapTriviaPieces(
	arr: readonly { kind: string; span: { start: number; end: number }; text: string }[]
): [string, { start: number; end: number }, string][] {
	return arr.map((p) => [p.kind, p.span, p.text])
}

describe("T-LEX: UTF-8 utilities and UTF-8 range compiler", () => {
	it("utf8ScalarWidth accepts all valid 1..4-byte scalars and rejects ill-formed sequences", () => {
		// Valid 1, 2, 3, 4-byte boundaries
		expect(utf8ScalarWidth(new Uint8Array([0x00]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0x7f]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xc2, 0x80]), 0)).toBe(2) // U+0080
		expect(utf8ScalarWidth(new Uint8Array([0xdf, 0xbf]), 0)).toBe(2) // U+07FF
		expect(utf8ScalarWidth(new Uint8Array([0xe0, 0xa0, 0x80]), 0)).toBe(3) // U+0800
		expect(utf8ScalarWidth(new Uint8Array([0xed, 0x9f, 0xbf]), 0)).toBe(3) // U+D7FF
		expect(utf8ScalarWidth(new Uint8Array([0xee, 0x80, 0x80]), 0)).toBe(3) // U+E000
		expect(utf8ScalarWidth(new Uint8Array([0xef, 0xbf, 0xbf]), 0)).toBe(3) // U+FFFF
		expect(utf8ScalarWidth(new Uint8Array([0xf0, 0x90, 0x80, 0x80]), 0)).toBe(4) // U+10000
		expect(utf8ScalarWidth(new Uint8Array([0xf4, 0x8f, 0xbf, 0xbf]), 0)).toBe(4) // U+10FFFF

		// Overlongs
		expect(utf8ScalarWidth(new Uint8Array([0xc0, 0xaf]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xc1, 0xbf]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xe0, 0x80, 0xaf]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xe0, 0x9f, 0xbf]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xf0, 0x80, 0x80, 0xaf]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xf0, 0x8f, 0xbf, 0xbf]), 0)).toBe(1)

		// Surrogates ED A0 80..ED BF BF
		expect(utf8ScalarWidth(new Uint8Array([0xed, 0xa0, 0x80]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xed, 0xbf, 0xbf]), 0)).toBe(1)

		// > U+10FFFF and F5..FF
		expect(utf8ScalarWidth(new Uint8Array([0xf4, 0x90, 0x80, 0x80]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xf5, 0x80, 0x80, 0x80]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xfe]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xff]), 0)).toBe(1)

		// Stray continuations and truncated sequences
		expect(utf8ScalarWidth(new Uint8Array([0x80]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xbf]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xc2]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xe2, 0x82]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xf0, 0x9f, 0x98]), 0)).toBe(1)
		expect(utf8ScalarWidth(new Uint8Array([0xe2, 0x82, 0x61]), 0)).toBe(1)
	})

	it("scalarRangeToUtf8Sequences matches exact scalar ranges across all Unicode planes", () => {
		const testRanges: [number, number][] = [
			[0x0000, 0x10ffff],
			[0x0041, 0x005a],
			[0x007e, 0x0082],
			[0x07fe, 0x0802],
			[0x1005, 0x2005],
			[0xd7fc, 0xe003],
			[0xfffe, 0x10002],
			[0x10fffc, 0x10ffff]
		]
		for (const [lo, hi] of testRanges) {
			const seqs = scalarRangeToUtf8Sequences(lo, hi)
			const matches = (bytes: readonly number[]): boolean =>
				seqs.some(
					(seq) =>
						seq.length === bytes.length &&
						seq.every((r, i) => {
							const b = bytes[i]!
							return b >= r.lo && b <= r.hi
						})
				)

			// Verify boundary & sampled code points
			const probes = new Set<number>([
				0,
				lo - 1,
				lo,
				lo + 1,
				hi - 1,
				hi,
				hi + 1,
				0x7f,
				0x80,
				0x7ff,
				0x800,
				0xd7ff,
				0xe000,
				0xffff,
				0x10000,
				0x10ffff
			])
			for (let cp = Math.max(0, lo); cp <= Math.min(0x10ffff, lo + 256); cp += 1) probes.add(cp)
			for (let cp = Math.max(0, hi - 256); cp <= Math.min(0x10ffff, hi); cp += 1) probes.add(cp)

			for (const cp of probes) {
				if (cp < 0 || cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff)) continue
				const enc = encodeScalarUtf8(cp)
				const expected = cp >= lo && cp <= hi
				expect(matches(enc)).toBe(expected)
			}

			// Surrogates, overlongs, and > U+10FFFF must NEVER match
			expect(matches([0xed, 0xa0, 0x80])).toBe(false)
			expect(matches([0xed, 0xbf, 0xbf])).toBe(false)
			expect(matches([0xc0, 0xaf])).toBe(false)
			expect(matches([0xe0, 0x80, 0xaf])).toBe(false)
			expect(matches([0xf0, 0x80, 0x80, 0xaf])).toBe(false)
			expect(matches([0xf4, 0x90, 0x80, 0x80])).toBe(false)
		}
	})

	it("ECMASCRIPT_SPACE_RANGES matches JS /\\s/u identically for every Unicode scalar", () => {
		const re = /^\s$/u
		for (let cp = 0; cp <= 0x10ffff; cp += 1) {
			if (cp >= 0xd800 && cp <= 0xdfff) continue
			expect(inEcmascriptSpaceRanges(cp)).toBe(re.test(String.fromCodePoint(cp)))
		}
	})
})

describe("T-LEX: core lexing, regex features, Unicode 17.0, and validation", () => {
	it("lexes maximal munch with declaration-order priority and lazy Token.text", () => {
		const T = tokens({
			If: /if/u,
			Ident: /[a-z_][a-z0-9_]*/u,
			Num: /[0-9]+/u,
			PlusPlus: /\+\+/u,
			Plus: /\+/u,
			WS: { pattern: /\s+/u, skip: true }
		})

		expect(T.kinds).toEqual(["If", "Ident", "Num", "PlusPlus", "Plus"])
		expect(T.skipKinds).toEqual(["WS"])
		expect(T._internal.parseTokens[0]?.constantString).toBe("if")
		expect(T._internal.parseTokens[1]?.constantString).toBe(null)

		const input = encodeUtf8("if iff 42 ++ +")
		const res = T.lex(input)
		expect(res.invalid).toEqual([])
		expect(res.tokens.map((t) => [t.kind, t.span, t.origin, t.text])).toEqual([
			["If", { start: 0, end: 2 }, "source", "if"],
			["Ident", { start: 3, end: 6 }, "source", "iff"],
			["Num", { start: 7, end: 9 }, "source", "42"],
			["PlusPlus", { start: 10, end: 12 }, "source", "++"],
			["Plus", { start: 13, end: 14 }, "source", "+"]
		])
		// Zero-copy view into input buffer
		expect(res.tokens[0]!.bytes.buffer).toBe(input.buffer)
		expect(decodeUtf8(res.tokens[0]!.bytes)).toBe("if")
		// Lazy getter (own property descriptor has `get`, not eager `value`)
		const textDesc = Object.getOwnPropertyDescriptor(res.tokens[1]!, "text")
		expect(typeof textDesc?.get).toBe("function")
		// Cached getter returns identical string
		expect(res.tokens[1]!.text).toBe("iff")
		expect(res.tokens[1]!.text).toBe("iff")
	})

	it("handles dot (with/without s), escapes, classes, groups, quantifiers, and [\\b]", () => {
		const T = tokens({
			Nul: /\0/u,
			Bs: /[\b]/u,
			Ctrl: /\cA/u,
			AstralPair: /\uD83D\uDE00/u,
			AstralBrace: /\u{1F680}/u,
			Quant: /(?:ab){2,3}/u,
			Named: /(?<word>foo|bar)/u,
			DashClass: /[-a-z]+/u,
			AnyNoNl: /./u
		})

		const s = "\0\x08\x01😀🚀ababab foo -az\n"
		const res = T.lex(encodeUtf8(s))
		expect(res.tokens.map((t) => [t.kind, t.text])).toEqual([
			["Nul", "\0"],
			["Bs", "\x08"],
			["Ctrl", "\x01"],
			["AstralPair", "😀"],
			["AstralBrace", "🚀"],
			["Quant", "ababab"],
			["AnyNoNl", " "],
			["Named", "foo"],
			["AnyNoNl", " "],
			["DashClass", "-az"]
		])
		// \n did not match `.` without `s`
		expect(res.invalid).toEqual([{ start: encodeUtf8(s).length - 1, end: encodeUtf8(s).length }])

		const TDotAll = tokens({ All: /.+/su })
		const dotRes = TDotAll.lex(encodeUtf8("a\nb\rc\u2028d\u2029e"))
		expect(dotRes.invalid).toEqual([])
		expect(dotRes.tokens.length).toBe(1)
		expect(dotRes.tokens[0]!.text).toBe("a\nb\rc\u2028d\u2029e")
	})

	it("handles \\s/\\S (U+FEFF vs U+0085), \\d/\\D, \\w/\\W, and all Unicode 17.0 properties", () => {
		const T = tokens({
			Space: /\s+/u,
			Nel: /\u0085/u,
			Word: /\w+/u
		})
		const res = T.lex(encodeUtf8("\uFEFF \t\uFEFF\u0085abc"))
		expect(res.invalid).toEqual([])
		expect(res.tokens.map((t) => [t.kind, t.text])).toEqual([
			["Space", "\uFEFF \t\uFEFF"],
			["Nel", "\u0085"],
			["Word", "abc"]
		])

		// Every property in UNICODE_PROPERTIES compiles and matches representative scalars
		for (const propName of Object.keys(UNICODE_PROPERTIES)) {
			const PropT = tokens({
				Match: new RegExp(`\\p{${propName}}+`, "u"),
				Other: new RegExp(`\\P{${propName}}+`, "u")
			})
			const flat = UNICODE_PROPERTIES[propName]!
			const sampleCp = flat[0]!
			const sampleStr = String.fromCodePoint(sampleCp)
			const r = PropT.lex(encodeUtf8(sampleStr))
			expect(r.invalid).toEqual([])
			expect(r.tokens[0]?.kind).toBe("Match")
		}

		// Unicode identifiers across 2-, 3-, and 4-byte UTF-8
		const UId = tokens({
			Ident: /\p{ID_Start}\p{ID_Continue}*/u,
			WS: { pattern: /\p{White_Space}+/u, skip: true }
		})
		const uRes = UId.lex(encodeUtf8("αβγ 漢字 𝐀𝐁_1"))
		expect(uRes.invalid).toEqual([])
		expect(uRes.tokens.map((t) => t.text)).toEqual(["αβγ", "漢字", "𝐀𝐁_1"])
	})

	it("asciiCaseInsensitive folds ASCII letters only and leaves non-ASCII untouched", () => {
		const T = tokens({
			Select: { pattern: /select/u, asciiCaseInsensitive: true },
			NotA: { pattern: /[^a ]+/u, asciiCaseInsensitive: true },
			WS: { pattern: / +/u, skip: true }
		})
		// Constant string is null for folded ASCII letters
		expect(T._internal.parseTokens[0]?.constantString).toBe(null)

		const res = T.lex(encodeUtf8("SeLeCt SELECT select é É \u212A"))
		expect(res.invalid).toEqual([])
		expect(res.tokens.map((t) => [t.kind, t.text])).toEqual([
			["Select", "SeLeCt"],
			["Select", "SELECT"],
			["Select", "select"],
			["NotA", "é"],
			["NotA", "É"],
			["NotA", "\u212A"]
		])

		// [^a] with asciiCaseInsensitive excludes BOTH 'a' and 'A'
		const res2 = T.lex(encodeUtf8("aA"))
		expect(res2.tokens).toEqual([])
		expect(res2.invalid).toEqual([{ start: 0, end: 2 }])

		// Non-ASCII literal 'é' does NOT fold to 'É', and 'k' does NOT fold to Kelvin sign U+212A
		const TNonAscii = tokens({
			EAcute: { pattern: /é/u, asciiCaseInsensitive: true },
			K: { pattern: /k/u, asciiCaseInsensitive: true }
		})
		const r3 = TNonAscii.lex(encodeUtf8("éÉkK\u212A"))
		expect(r3.tokens.map((t) => [t.kind, t.text])).toEqual([
			["EAcute", "é"],
			["K", "k"],
			["K", "K"]
		])
		expect(r3.invalid.length).toBe(2) // 'É' and U+212A
	})

	it("recovers cleanly over ill-formed UTF-8 bytes without swallowing following tokens", () => {
		const T = tokens({
			Word: /[a-z]+/u,
			Dot: /./u
		})
		// Truncated 3-byte (E2 82) + "abc" + overlong (C0 AF) + surrogate (ED A0 80) + "z" + FF
		const bad = new Uint8Array([
			0xe2, 0x82, 0x61, 0x62, 0x63, 0xc0, 0xaf, 0xed, 0xa0, 0x80, 0x7a, 0xff
		])
		const res = T.lex(bad)
		expect(res.tokens.map((t) => [t.kind, t.span, t.text])).toEqual([
			["Word", { start: 2, end: 5 }, "abc"],
			["Word", { start: 10, end: 11 }, "z"]
		])
		expect(res.invalid).toEqual([
			{ start: 0, end: 2 },
			{ start: 5, end: 10 },
			{ start: 11, end: 12 }
		])
	})

	it("pullLex produces identical tokens/invalid spans and stops early when onToken returns false", () => {
		const T = tokens({
			Ident: /[a-z]+/u,
			Num: /[0-9]+/u,
			WS: { pattern: /\s+/u, skip: true }
		})
		const input = encodeUtf8("foo 123 bar 456")
		const seen: [number, number, number][] = []
		const r1 = T._internal.pullLex(input, (kindId, _alts, start, end) => {
			seen.push([kindId, start, end])
			return true
		})
		expect(r1).toEqual({ ok: true, invalidSpan: null })
		expect(seen).toEqual([
			[0, 0, 3],
			[1, 4, 7],
			[0, 8, 11],
			[1, 12, 15]
		])

		// Early stop after 2 tokens
		const stopped: number[] = []
		const r2 = T._internal.pullLex(input, (kindId) => {
			stopped.push(kindId)
			return stopped.length < 2
		})
		expect(r2).toEqual({ ok: true, invalidSpan: null })
		expect(stopped).toEqual([0, 1])

		// Invalid run matches lex().invalid[0]
		const badInput = encodeUtf8("foo ??? bar")
		const r3 = T._internal.pullLex(badInput, () => true)
		expect(r3).toEqual({ ok: false, invalidSpan: { start: 4, end: 7 } })
		expect(T.lex(badInput).invalid[0]).toEqual(r3.invalidSpan)
	})

	it("validates all GrammarProblem variants and collects multiple problems in one GrammarError", () => {
		// InvalidTokenName
		const eName = catchGrammarError(() => tokens({ "": /a/u, "1bad": /b/u, "a b": /c/u }))
		expect(eName.problems.filter((p) => p._tag === "InvalidTokenName").length).toBe(3)

		// UnsupportedRegexFlags
		const eFlags = catchGrammarError(() =>
			tokens({
				MissingU: /a/,
				HasI: /a/iu,
				HasG: /a/gu,
				HasM: /a/mu,
				HasV: new RegExp("a", "v")
			})
		)
		expect(eFlags.problems.map((p) => p._tag)).toEqual([
			"UnsupportedRegexFlags",
			"UnsupportedRegexFlags",
			"UnsupportedRegexFlags",
			"UnsupportedRegexFlags",
			"UnsupportedRegexFlags"
		])

		// UnsupportedRegexFeature with exact `at`
		const eFeatures = catchGrammarError(() =>
			tokens({
				AncStart: /^a/u,
				AncEnd: /a$/u,
				Wb: /\ba/u,
				Nwb: /\Ba/u,
				La: /a(?=b)/u,
				Nla: /a(?!b)/u,
				Lb: /(?<=a)b/u,
				Nlb: /(?<!a)b/u,
				Backref: /(a)\1/u,
				NamedBackref: /(?<x>a)\k<x>/u,
				LazyStar: /a*?/u,
				LazyPlus: /a+?/u,
				LazyOpt: /a??/u,
				LazyBrace: /a{1,3}?/u
			})
		)
		expect(eFeatures.problems).toEqual([
			{ _tag: "UnsupportedRegexFeature", kind: "AncStart", feature: "anchor", at: 0 },
			{ _tag: "UnsupportedRegexFeature", kind: "AncEnd", feature: "anchor", at: 1 },
			{ _tag: "UnsupportedRegexFeature", kind: "Wb", feature: "wordBoundary", at: 0 },
			{ _tag: "UnsupportedRegexFeature", kind: "Nwb", feature: "wordBoundary", at: 0 },
			{ _tag: "UnsupportedRegexFeature", kind: "La", feature: "lookaround", at: 1 },
			{ _tag: "UnsupportedRegexFeature", kind: "Nla", feature: "lookaround", at: 1 },
			{ _tag: "UnsupportedRegexFeature", kind: "Lb", feature: "lookaround", at: 0 },
			{ _tag: "UnsupportedRegexFeature", kind: "Nlb", feature: "lookaround", at: 0 },
			{ _tag: "UnsupportedRegexFeature", kind: "Backref", feature: "backreference", at: 3 },
			{ _tag: "UnsupportedRegexFeature", kind: "NamedBackref", feature: "backreference", at: 7 },
			{ _tag: "UnsupportedRegexFeature", kind: "LazyStar", feature: "lazyQuantifier", at: 2 },
			{ _tag: "UnsupportedRegexFeature", kind: "LazyPlus", feature: "lazyQuantifier", at: 2 },
			{ _tag: "UnsupportedRegexFeature", kind: "LazyOpt", feature: "lazyQuantifier", at: 2 },
			{ _tag: "UnsupportedRegexFeature", kind: "LazyBrace", feature: "lazyQuantifier", at: 6 }
		])

		// UnknownUnicodeProperty
		const eProp = catchGrammarError(() =>
			tokens({
				Bad1: /\p{Emoji}/u,
				Bad2: /\P{ASCII}/u,
				Bad3: /\p{Script=Greek}/u
			})
		)
		expect(eProp.problems).toEqual([
			{ _tag: "UnknownUnicodeProperty", kind: "Bad1", name: "Emoji" },
			{ _tag: "UnknownUnicodeProperty", kind: "Bad2", name: "ASCII" },
			{ _tag: "UnknownUnicodeProperty", kind: "Bad3", name: "Script=Greek" }
		])

		// EmptyMatchingToken
		const eEmpty = catchGrammarError(() =>
			tokens({
				Star: /a*/u,
				Opt: /a?/u,
				EmptyAlt: /a|/u,
				NotFoo: rx.not(/foo/u)
			})
		)
		expect(eEmpty.problems).toEqual([
			{ _tag: "EmptyMatchingToken", kind: "Star" },
			{ _tag: "EmptyMatchingToken", kind: "Opt" },
			{ _tag: "EmptyMatchingToken", kind: "EmptyAlt" },
			{ _tag: "EmptyMatchingToken", kind: "NotFoo" }
		])

		// OverlapOnSkipToken, InvalidRepairCost, NoParseKinds collected together
		const eMisc = catchGrammarError(() =>
			tokens({
				WS: { pattern: /\s+/u, skip: true, overlap: true, insertCost: -1, deleteCost: 1.5 }
			})
		)
		expect(eMisc.problems).toEqual([
			{ _tag: "OverlapOnSkipToken", kind: "WS" },
			{ _tag: "InvalidRepairCost", kind: "WS", field: "insertCost", value: -1 },
			{ _tag: "InvalidRepairCost", kind: "WS", field: "deleteCost", value: 1.5 },
			{ _tag: "NoParseKinds" }
		])

		// Empty spec object -> NoParseKinds
		const eNoKinds = catchGrammarError(() => tokens({}))
		expect(eNoKinds.problems).toEqual([{ _tag: "NoParseKinds" }])

		// TokenAutomatonTooLarge (> 65,535 states)
		const eLarge = catchGrammarError(() => tokens({ Huge: /(a|b)*a(a|b){16}/u }))
		expect(eLarge.problems[0]?._tag).toBe("TokenAutomatonTooLarge")
	})
})

describe("T-LEX-BOOL: Boolean combinators, shadowed, repsFree, overlap, queries, trivia", () => {
	it("supports rx.and, rx.not, rx.exclude, rx.or, rx.seq (block comments & keyword exclusion)", () => {
		const T = tokens({
			BlockComment: rx.seq(/\/\*/u, rx.not(/.*\*\/.*/su), /\*\//u),
			Keyword: rx.or(/if/u, /else/u),
			Ident: rx.exclude(/[a-z]+/u, /if|else/u),
			WS: { pattern: /\s+/u, skip: true }
		})

		const res = T.lex(encodeUtf8("/* first * comment */ if foo /* second */ else"))
		expect(res.invalid).toEqual([])
		expect(res.tokens.map((t) => [t.kind, t.text])).toEqual([
			["BlockComment", "/* first * comment */"],
			["Keyword", "if"],
			["Ident", "foo"],
			["BlockComment", "/* second */"],
			["Keyword", "else"]
		])
	})

	it("guarantees rx.not NEVER accepts ill-formed UTF-8 bytes", () => {
		const T = tokens({
			NonFoo: rx.and(/.+/su, rx.not(/foo/u)),
			Tagged: rx.seq(/!/u, rx.not(/bar/u))
		})

		// Valid UTF-8 matches cleanly
		const ok = T.lex(encodeUtf8("!hello"))
		expect(ok.invalid).toEqual([])
		expect(ok.tokens.length).toBe(1)

		// Ill-formed UTF-8: overlong, surrogate, stray continuation, FF, truncated sequence
		const badSeqs = [
			new Uint8Array([0x21, 0xc0, 0xaf]), // '!' + overlong '/'
			new Uint8Array([0x21, 0xed, 0xa0, 0x80]), // '!' + UTF-16 surrogate
			new Uint8Array([0x21, 0x80]), // '!' + stray continuation
			new Uint8Array([0x21, 0xff]), // '!' + 0xFF
			new Uint8Array([0x21, 0xe2, 0x82]), // '!' + truncated 3-byte
			new Uint8Array([0xf4, 0x90, 0x80, 0x80]) // > U+10FFFF
		]
		for (const bad of badSeqs) {
			const res = T.lex(bad)
			// Every ill-formed byte MUST appear in `invalid`, never inside a token!
			expect(res.invalid.length).toBeGreaterThan(0)
			for (const tok of res.tokens) {
				// Re-verify every emitted token decodes with fatal TextDecoder
				expect(() => new TextDecoder("utf-8", { fatal: true }).decode(tok.bytes)).not.toThrow()
			}
		}
	})

	it("detects ShadowedToken accurately", () => {
		const T1 = tokens({
			Ident: /[a-z]+/u,
			If: /if/u,
			EmptyLang: rx.and(/a/u, /b/u)
		})
		expect(T1._internal.shadowed).toEqual([
			{ kind: "If", shadowedBy: "Ident" },
			{ kind: "EmptyLang", shadowedBy: "EmptyLang" }
		])

		const T2 = tokens({
			If: /if/u,
			Ident: /[a-z]+/u
		})
		expect(T2._internal.shadowed).toEqual([])
	})

	it("computes repsFree accurately", () => {
		const TFast = tokens({
			Num: /[0-9]+/u,
			Ident: /[a-z]+/u,
			Plus: /\+/u,
			WS: { pattern: /\s+/u, skip: true }
		})
		expect(TFast._internal.repsFree).toBe(true)

		const TBacktrack = tokens({
			A: /a/u,
			AB: /a*b/u
		})
		expect(TBacktrack._internal.repsFree).toBe(false)

		const TStr = tokens({
			Str: /"[^"]*"/u,
			Ident: /[a-z]+/u
		})
		expect(TStr._internal.repsFree).toBe(false)
	})

	it("supports Schrödinger overlap: true contextual keywords", () => {
		const T = tokens({
			Async: { pattern: /async/u, overlap: true },
			Type: { pattern: /type/u, overlap: true },
			If: /if/u,
			Ident: /[a-z]+/u,
			WS: { pattern: /\s+/u, skip: true }
		})
		expect(T._internal.overlapKinds).not.toBeNull()

		const res = T.lex(encodeUtf8("async type if asyncx foo"))
		expect(res.invalid).toEqual([])
		expect(res.tokens.map((t) => [t.kind, t.altKinds, t.text])).toEqual([
			["Async", ["Async", "Ident"], "async"],
			["Type", ["Type", "Ident"], "type"],
			["If", undefined, "if"],
			["Ident", undefined, "asyncx"],
			["Ident", undefined, "foo"]
		])

		// Reversed order: Ident declared before overlap Async
		const TRev = tokens({
			Ident: /[a-z]+/u,
			Async: { pattern: /async/u, overlap: true },
			WS: { pattern: /\s+/u, skip: true }
		})
		const rRev = TRev.lex(encodeUtf8("async foo"))
		expect(rRev.tokens.map((t) => [t.kind, t.altKinds])).toEqual([
			["Ident", ["Ident", "Async"]],
			["Ident", undefined]
		])
		expect(TRev._internal.shadowed).toEqual([])

		// Higher-priority skip token never overlaps with parse tokens
		const TSkipPri = tokens({
			SkipAsync: { pattern: /async/u, skip: true },
			Async: { pattern: /async/u, overlap: true },
			Ident: /[a-z]+/u
		})
		const rSkip = TSkipPri.lex(encodeUtf8("async"))
		expect(rSkip.tokens).toEqual([])
	})

	it("answers exact tokensOverlap, checkGluing, and checkRollbackHazard queries", () => {
		const T = tokens({
			Return: /return/u,
			Ident: /[a-z]+/u,
			PlusPlus: /\+\+/u,
			Plus: /\+/u,
			Num: /[0-9]+/u,
			Float: /[0-9]+\.[0-9]+/u,
			Dot: /\./u,
			WS: { pattern: /\s+/u, skip: true }
		})
		const idx = (name: string): number => T._internal.allTokens.findIndex((t) => t.name === name)

		// tokensOverlap
		expect(T._internal.tokensOverlap(idx("Return"), idx("Ident"))).toBe(true)
		expect(T._internal.tokensOverlap(idx("Num"), idx("Ident"))).toBe(false)
		expect(T._internal.tokensOverlap(idx("Plus"), idx("PlusPlus"))).toBe(false)

		// checkGluing
		const gRetIdent = T._internal.checkGluing(idx("Return"), idx("Ident"))
		expect(gRetIdent).not.toBeNull()
		expect(gRetIdent!.witness.startsWith("return")).toBe(true)
		expect(T.lex(encodeUtf8(gRetIdent!.witness)).tokens.length).toBe(1)

		const gPlusPlus = T._internal.checkGluing(idx("Plus"), idx("Plus"))
		expect(gPlusPlus).toEqual({ witness: "++" })

		expect(T._internal.checkGluing(idx("Num"), idx("Plus"))).toBeNull()
		// Universal separator WS never glues with Return or Ident
		expect(T._internal.checkGluing(idx("Return"), idx("WS"))).toBeNull()
		expect(T._internal.checkGluing(idx("WS"), idx("Ident"))).toBeNull()

		// Self-loop at startState regression: A=/a+/, B=/a*b/
		const TLoop = tokens({ A: /a+/u, B: /a*b/u })
		const gLoop = TLoop._internal.checkGluing(0, 1)
		expect(gLoop).not.toBeNull()

		// checkRollbackHazard: Num followed by Dot when [Num, Float] are expected -> traps on Float!
		const rb = T._internal.checkRollbackHazard(idx("Num"), idx("Dot"), [idx("Num"), idx("Float")])
		expect(rb).not.toBeNull()
		expect(rb!.trapToken).toBe("Float")
		expect(rb!.witness).toBe("0.")

		// When Float is NOT in expectedDecls -> no rollback hazard!
		const rbSafe = T._internal.checkRollbackHazard(idx("Num"), idx("Dot"), [
			idx("Num"),
			idx("Ident")
		])
		expect(rbSafe).toBeNull()
	})

	it("captures lossless roslyn and swift trivia accurately", () => {
		const T = tokens({
			Ident: /[a-z]+/u,
			HWS: { pattern: /[ \t]+/u, skip: true },
			NL: { pattern: /\r?\n/u, skip: true },
			Comment: { pattern: /\/\/[^\r\n]*/u, skip: true }
		})

		const src = "  foo // c1\n  bar\n  "
		const bytes = encodeUtf8(src)

		// Roslyn: trailing includes same-line comment + first newline
		const ros = T.lex(bytes, { trivia: "roslyn" })
		expect(ros.trivia).toBeDefined()
		expect(ros.trivia!.leading.map((arr) => arr.map((p) => p.text))).toEqual([["  "], ["  "]])
		expect(ros.trivia!.trailing.map((arr) => arr.map((p) => p.text))).toEqual([
			[" ", "// c1", "\n"],
			["\n"]
		])
		expect(ros.trivia!.eof.map((p) => p.text)).toEqual(["  "])

		// Swift: trailing stops BEFORE first newline
		const sw = T.lex(bytes, { trivia: "swift" })
		expect(sw.trivia).toBeDefined()
		expect(sw.trivia!.leading.map((arr) => arr.map((p) => p.text))).toEqual([["  "], ["\n", "  "]])
		expect(sw.trivia!.trailing.map((arr) => arr.map((p) => p.text))).toEqual([[" ", "// c1"], []])
		expect(sw.trivia!.eof.map((p) => p.text)).toEqual(["\n", "  "])

		// Zero tokens: all trivia goes to eof
		const onlyTrivia = T.lex(encodeUtf8("  \n// hi\n"), { trivia: "roslyn" })
		expect(onlyTrivia.tokens).toEqual([])
		expect(onlyTrivia.trivia!.leading).toEqual([])
		expect(onlyTrivia.trivia!.trailing).toEqual([])
		expect(onlyTrivia.trivia!.eof.map((p) => p.text)).toEqual(["  ", "\n", "// hi", "\n"])

		// Lossless byte round-trip for both modes
		for (const res of [ros, sw]) {
			const chunks: Uint8Array[] = []
			for (let i = 0; i < res.tokens.length; i += 1) {
				for (const p of res.trivia!.leading[i]!) chunks.push(p.bytes)
				chunks.push(res.tokens[i]!.bytes)
				for (const p of res.trivia!.trailing[i]!) chunks.push(p.bytes)
			}
			for (const p of res.trivia!.eof) chunks.push(p.bytes)
			expect(bytesEqual(concatBytes(chunks), bytes)).toBe(true)
		}
	})
})

describe("T-LEX-ORACLE: fast-check differential test against JS sticky RegExp lexer", () => {
	const atomicPatterns: readonly RegExp[] = [
		/a/u,
		/b/u,
		/ab/u,
		/a+/u,
		/[a-c]+/u,
		/[^a-z\n]+/u,
		/[0-9]+/u,
		/\d+/u,
		/\w+/u,
		/\s+/u,
		/a*b/u,
		/(?:a|bc)+/u,
		/a{1,3}/u,
		/"[^"\n]*"/u,
		/./u,
		/./su,
		/[α-ω]+/u,
		/[😀🚀]+/u,
		/if/u
	]

	const sampleChars = [
		"a",
		"b",
		"c",
		"d",
		"0",
		"9",
		"_",
		" ",
		"\t",
		"\n",
		'"',
		"!",
		"α",
		"β",
		"漢字",
		"😀",
		"🚀",
		"\uFEFF",
		"\u0085"
	]

	it("matches JS sticky RegExp oracle across random token sets and UTF-8 inputs", () => {
		fc.assert(
			fc.property(
				fc.array(
					fc.record({
						patIdx: fc.integer({ min: 0, max: atomicPatterns.length - 1 }),
						skip: fc.boolean(),
						overlap: fc.boolean()
					}),
					{ minLength: 1, maxLength: 6 }
				),
				fc.array(fc.constantFrom(...sampleChars), { minLength: 0, maxLength: 40 }),
				(rawSpecs, chars) => {
					// Ensure at least one non-skip parse token
					const oracleSpecs: JsOracleTokenSpec[] = rawSpecs.map((s, i) => {
						const isSkip = i === 0 ? false : s.skip
						return {
							name: `T${i}`,
							pattern: atomicPatterns[s.patIdx]!,
							skip: isSkip,
							overlap: !isSkip && s.overlap
						}
					})
					const specObj: Record<
						string,
						{ readonly pattern: RegExp; readonly skip?: true; readonly overlap?: true }
					> = {}
					for (const s of oracleSpecs) {
						if (s.skip) {
							specObj[s.name] = { pattern: s.pattern, skip: true }
						} else if (s.overlap) {
							specObj[s.name] = { pattern: s.pattern, overlap: true }
						} else {
							specObj[s.name] = { pattern: s.pattern }
						}
					}

					const compiled = tokens(specObj)
					const bytes = encodeUtf8(chars.join(""))
					const actual = compiled.lex(bytes)
					const expected = jsRegexLex(oracleSpecs, bytes)

					expect(actual.invalid).toEqual(expected.invalid)
					expect(
						actual.tokens.map((t) => ({
							kind: t.kind,
							...(t.altKinds !== undefined ? { altKinds: t.altKinds } : {}),
							span: t.span,
							text: t.text
						}))
					).toEqual(expected.tokens)
				}
			),
			{ numRuns: 200 }
		)
	})
})

describe("T-LEX-LINEAR: Reps 1998 linear-time guarantee (dfaSteps(2n) / dfaSteps(n) <= 2.1)", () => {
	it("stays O(n) on pathological backtracking A=/a/, AB=/a*b/ over a^n", () => {
		const T = tokens({ A: /a/u, AB: /a*b/u })
		expect(T._internal.repsFree).toBe(false)

		const n = 2000
		const s1 = measureDfaSteps((b) => T.lex(b), encodeUtf8("a".repeat(n)))
		const s2 = measureDfaSteps((b) => T.lex(b), encodeUtf8("a".repeat(2 * n)))
		expect(s1).toBeGreaterThan(0)
		expect(s2 / s1).toBeLessThanOrEqual(2.1)
	})

	it("stays O(n) on unterminated strings and non-accepting loops", () => {
		const T = tokens({
			Str: /"[a-z"]*z/u,
			Quote: /"/u,
			Ident: /[a-z]+/u
		})
		expect(T._internal.repsFree).toBe(false)

		const n = 2000
		const s1 = measureDfaSteps((b) => T.lex(b), encodeUtf8('"'.repeat(n)))
		const s2 = measureDfaSteps((b) => T.lex(b), encodeUtf8('"'.repeat(2 * n)))
		expect(s1).toBeGreaterThan(0)
		expect(s2 / s1).toBeLessThanOrEqual(2.1)

		// Unterminated string with single leading quote + a^n
		const T2 = tokens({ Str: /"[^"]*"/u, Ident: /[a-z]+/u })
		const u1 = measureDfaSteps((b) => T2.lex(b), encodeUtf8(`"${"a".repeat(n)}`))
		const u2 = measureDfaSteps((b) => T2.lex(b), encodeUtf8(`"${"a".repeat(2 * n)}`))
		expect(u2 / u1).toBeLessThanOrEqual(2.1)
	})

	it("stays O(n) on repsFree fast path", () => {
		const T = tokens({
			Ident: /[a-z]+/u,
			Num: /[0-9]+/u,
			Plus: /\+/u,
			WS: { pattern: /\s+/u, skip: true }
		})
		expect(T._internal.repsFree).toBe(true)

		const n = 1000
		const s1 = measureDfaSteps((b) => T.lex(b), encodeUtf8("foo + 123 ".repeat(n)))
		const s2 = measureDfaSteps((b) => T.lex(b), encodeUtf8("foo + 123 ".repeat(2 * n)))
		expect(s2 / s1).toBeLessThanOrEqual(2.1)
	})
})

function assertRelexMatchesFresh<K extends string, SK extends string>(
	tokenSet: TokenSet<K, SK>,
	oldBytes: Uint8Array,
	startByte: number,
	oldEndByte: number,
	inserted: Uint8Array,
	trivia: "none" | "roslyn" | "swift"
): void {
	const opts = trivia === "none" ? undefined : { trivia }
	const prev = tokenSet.lex(oldBytes, opts)
	const { newInput, edit } = applyByteEdit(oldBytes, startByte, oldEndByte, inserted)
	const relexed = tokenSet.relex(prev, newInput, edit, opts)
	const fresh = tokenSet.lex(newInput, opts)

	expect(relexed.result.invalid).toEqual(fresh.invalid)
	expect(Array.from(relexed.result._lookahead)).toEqual(Array.from(fresh._lookahead))
	expect(
		relexed.result.tokens.map((t) => [
			t.kind,
			t.altKinds,
			t.span,
			t.origin,
			Array.from(t.bytes),
			t.text
		])
	).toEqual(
		fresh.tokens.map((t) => [t.kind, t.altKinds, t.span, t.origin, Array.from(t.bytes), t.text])
	)

	if (trivia !== "none") {
		expect(relexed.result.trivia).toBeDefined()
		expect(fresh.trivia).toBeDefined()
		expect(relexed.result.trivia!.leading.map(mapTriviaPieces)).toEqual(
			fresh.trivia!.leading.map(mapTriviaPieces)
		)
		expect(relexed.result.trivia!.trailing.map(mapTriviaPieces)).toEqual(
			fresh.trivia!.trailing.map(mapTriviaPieces)
		)
		expect(mapTriviaPieces(relexed.result.trivia!.eof)).toEqual(mapTriviaPieces(fresh.trivia!.eof))
	} else {
		expect(relexed.result.trivia).toBeUndefined()
	}

	// Verify diff range invariants
	const delta = edit.newEndByte - edit.oldEndByte
	expect(relexed.firstChangedToken).toBeGreaterThanOrEqual(0)
	expect(relexed.oldChangedCount).toBeGreaterThanOrEqual(0)
	expect(relexed.newChangedCount).toBeGreaterThanOrEqual(0)
	expect(prev.tokens.length - relexed.oldChangedCount + relexed.newChangedCount).toBe(
		fresh.tokens.length
	)
	for (let i = 0; i < relexed.firstChangedToken; i += 1) {
		expect(prev.tokens[i]!.kind).toBe(fresh.tokens[i]!.kind)
		expect(prev.tokens[i]!.span).toEqual(fresh.tokens[i]!.span)
		expect(bytesEqual(prev.tokens[i]!.bytes, fresh.tokens[i]!.bytes)).toBe(true)
	}
	const oldAfter = relexed.firstChangedToken + relexed.oldChangedCount
	const newAfter = relexed.firstChangedToken + relexed.newChangedCount
	for (let i = 0; oldAfter + i < prev.tokens.length; i += 1) {
		const ot = prev.tokens[oldAfter + i]!
		const nt = fresh.tokens[newAfter + i]!
		expect(nt.kind).toBe(ot.kind)
		expect(nt.span).toEqual({ start: ot.span.start + delta, end: ot.span.end + delta })
		expect(bytesEqual(ot.bytes, nt.bytes)).toBe(true)
	}
}

describe("T-RELEX: incremental relex() matches fresh lex() bit-for-bit and runs in O(Delta)", () => {
	it("matches fresh lex() across random edits with none, roslyn, and swift trivia + invalid UTF-8", () => {
		const T = tokens({
			Async: { pattern: /async/u, overlap: true },
			If: /if/u,
			Ident: /[a-z]+/u,
			Num: /[0-9]+/u,
			PlusPlus: /\+\+/u,
			Plus: /\+/u,
			HWS: { pattern: /[ \t]+/u, skip: true },
			NL: { pattern: /\r?\n/u, skip: true }
		})

		const bytePool = [
			0x61,
			0x73,
			0x79,
			0x6e,
			0x63,
			0x69,
			0x66,
			0x78, // a s y n c i f x
			0x30,
			0x39,
			0x2b,
			0x20,
			0x0a,
			0x0d,
			0x21,
			0xe2,
			0x82,
			0xac,
			0xff,
			0x80
		]
		const bytesArb = fc
			.array(fc.constantFrom(...bytePool), { minLength: 0, maxLength: 48 })
			.map((arr) => new Uint8Array(arr))

		fc.assert(
			fc.property(
				bytesArb,
				bytesArb,
				fc.integer({ min: 0, max: 48 }),
				fc.integer({ min: 0, max: 48 }),
				fc.constantFrom("none" as const, "roslyn" as const, "swift" as const),
				(oldBytes, inserted, rawA, rawB, trivia) => {
					const a = rawA % (oldBytes.length + 1)
					const b = rawB % (oldBytes.length + 1)
					const startByte = Math.min(a, b)
					const oldEndByte = Math.max(a, b)
					assertRelexMatchesFresh(T, oldBytes, startByte, oldEndByte, inserted, trivia)
				}
			),
			{ numRuns: 300 }
		)
	})

	it("matches fresh lex() on non-repsFree grammars with unbounded lookahead and skip lookahead", () => {
		const T = tokens({
			SkipLong: { pattern: /;a*b/u, skip: true },
			Semi: { pattern: /;/u, skip: true },
			AB: /a*b/u,
			A: /a/u
		})
		expect(T._internal.repsFree).toBe(false)

		// Explicit regression: ";aaaa" + insert "b" at EOF turns entire file into one SkipLong!
		assertRelexMatchesFresh(T, encodeUtf8(";aaaa"), 5, 5, encodeUtf8("b"), "roslyn")
		// And deleting ";" at byte 0
		assertRelexMatchesFresh(T, encodeUtf8(";aaaa"), 0, 1, new Uint8Array(0), "none")

		const arbStr = fc
			.array(fc.constantFrom("a", "b", ";", "!"), { minLength: 0, maxLength: 24 })
			.map((arr) => encodeUtf8(arr.join("")))

		fc.assert(
			fc.property(
				arbStr,
				arbStr,
				fc.integer({ min: 0, max: 24 }),
				fc.integer({ min: 0, max: 24 }),
				fc.constantFrom("none" as const, "roslyn" as const, "swift" as const),
				(oldBytes, inserted, rawA, rawB, trivia) => {
					const a = rawA % (oldBytes.length + 1)
					const b = rawB % (oldBytes.length + 1)
					assertRelexMatchesFresh(T, oldBytes, Math.min(a, b), Math.max(a, b), inserted, trivia)
				}
			),
			{ numRuns: 200 }
		)
	})

	it("inspects O(Delta) bytes on local edits in large documents", () => {
		const T = tokens({
			Ident: /[a-z]+/u,
			Num: /[0-9]+/u,
			Plus: /\+/u,
			WS: { pattern: /\s+/u, skip: true }
		})

		const doc = encodeUtf8("foo + 123 ".repeat(2000)) // 20,000 bytes, 6,000 tokens
		const prev = T.lex(doc)

		// Edit a single token in the middle (~byte 10,000)
		const editPos = 10_000
		const inserted = encodeUtf8("bar")
		const { newInput, edit } = applyByteEdit(doc, editPos, editPos + 3, inserted)

		const cFresh = createCounters()
		TESTING_CONFIG.counters = cFresh
		let freshRes
		try {
			freshRes = T.lex(newInput)
		} finally {
			TESTING_CONFIG.counters = null
		}

		const cRelex = createCounters()
		TESTING_CONFIG.counters = cRelex
		let relexRes
		try {
			relexRes = T.relex(prev, newInput, edit)
		} finally {
			TESTING_CONFIG.counters = null
		}

		expect(relexRes.result.tokens.length).toBe(freshRes.tokens.length)
		expect(relexRes.oldChangedCount).toBe(1)
		expect(relexRes.newChangedCount).toBe(1)
		// Local edit inspects < 1% of the full document's DFA steps!
		expect(cRelex.dfaSteps).toBeLessThan(cFresh.dfaSteps * 0.01)
	})
})
