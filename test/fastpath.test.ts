import fc from "fast-check"
import { describe, expect, it } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { parseTokensBatch, recognizeBatch, recognizeTokensBatch } from "../src/engine/batch-gll.ts"
import { parseTokensFast, recognizeFast, recognizeTokensFast } from "../src/engine/fast.ts"
import { createGllState } from "../src/engine/state.ts"
import { createZipperState } from "../src/engine/zipper.ts"
import { grammar } from "../src/grammar.ts"
import { TESTING_CONFIG } from "../src/internal/testing.ts"
import { alt, hide, label, opt, seq, succeed } from "../src/parser.ts"
import type { ParseResult } from "../src/results.ts"
import {
	ABC_TOKENS,
	OP_TOKENS,
	arbLl1Grammar,
	arbOperatorTable,
	arbRandomCfg,
	compileRandomCfg
} from "./gen/grammars.ts"
import { kindsFromIds, makeTokensFromKinds, sampleGrammarInputs } from "./gen/inputs.ts"

function parseTier3<K extends string, T>(
	ir: ReturnType<typeof buildCompiledIR>,
	entry: string,
	toks: ReturnType<typeof makeTokensFromKinds<K>>,
	endOffset: number
): ParseResult<K, T> {
	let st = createGllState<K, T>(ir, entry, true)
	for (const tok of toks) {
		st = st.feed(tok)
		if (!st.alive) break
	}
	return st.finish(endOffset)
}

function encodeKindTokens(
	toks: readonly { readonly kind: string }[],
	mapKind: (k: string) => string
): Uint8Array {
	return new TextEncoder().encode(toks.map((t) => mapKind(t.kind)).join(" "))
}

const OP_TEXT: Readonly<Record<string, string>> = {
	Num: "7",
	LParen: "(",
	RParen: ")",
	Op1: "+",
	Op2: "-",
	Op3: "*",
	Op4: "^",
	Op5: "!",
	Op6: "~",
	Op7: "<"
}

describe("T-FASTPATH-EQUIV & T-OPT-EQUIV: Tier 1 + Zippy + Tier 2 === Tier 3 baseline (G9)", () => {
	it("T-FASTPATH-EQUIV (LL1_CLEAN): Tier 1 batch, Zippy streaming (incl. expected()), and Tier 2 match Tier 3 bit-for-bit", () => {
		let totalCases = 0
		fc.assert(
			fc.property(
				arbLl1Grammar(),
				fc.integer({ min: 1, max: 10_000 }),
				({ ir, irNoFast, entry }, seed) => {
					expect(ir.fast.entryTier.get(entry)).toBe("LL1_CLEAN")
					const samples = sampleGrammarInputs(ir, entry, seed, 14, 10)
					for (const ids of samples) {
						const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
						const bytes = new TextEncoder().encode(kinds.join(" "))
						const lexed = ABC_TOKENS.lex(bytes)
						const toks = lexed.tokens

						const baseline = parseTier3(irNoFast, entry, toks, bytes.length)
						const tier1 = parseTokensFast(ir, entry, toks, bytes.length)
						const tier2 = parseTokensBatch(ir, entry, toks, bytes.length)

						expect(tier1).toEqual(baseline)
						expect(tier2).toEqual(baseline)

						// Recognizers (pre-lexed and pull-lexed)
						const expectedOk = baseline._tag === "Parsed"
						expect(recognizeTokensFast(ir, entry, toks)).toBe(expectedOk)
						expect(recognizeFast(ir, entry, bytes)).toBe(expectedOk)
						expect(recognizeTokensBatch(ir, entry, toks)).toBe(expectedOk)
						expect(recognizeBatch(ir, entry, bytes)).toBe(expectedOk)

						// Zippy LL(1) streaming equivalence at EVERY single prefix step (expected, alive, canFinish, finish)
						let zSt = createZipperState(ir, entry)
						let gSt = createGllState(irNoFast, entry, true)
						expect(zSt.alive).toBe(gSt.alive)
						expect(zSt.canFinish).toBe(gSt.canFinish)
						expect(zSt.expected()).toEqual(gSt.expected())

						for (const tok of toks) {
							zSt = zSt.feed(tok)
							gSt = gSt.feed(tok)
							expect(zSt.alive).toBe(gSt.alive)
							expect(zSt.canFinish).toBe(gSt.canFinish)
							expect(zSt.expected()).toEqual(gSt.expected())
							if (!gSt.alive) break
						}
						expect(zSt.finish(bytes.length)).toEqual(gSt.finish(bytes.length))

						totalCases += 1
					}
				}
			),
			{ numRuns: 80, seed: 424242 }
		)
		expect(totalCases).toBeGreaterThanOrEqual(500)
	})

	it("T-FASTPATH-EQUIV (PRATT_CLEAN): Tier 1 Pratt batch + pull-lex recognize + Tier 2 match Tier 3 bit-for-bit", () => {
		let totalCases = 0
		fc.assert(
			fc.property(
				arbOperatorTable(),
				fc.integer({ min: 1, max: 10_000 }),
				({ ir, irNoFast }, seed) => {
					expect(ir.fast.entryTier.get("expr")).toBe("PRATT_CLEAN")
					const samples = sampleGrammarInputs(ir, "expr", seed, 14, 11)
					for (const ids of samples) {
						const kinds = kindsFromIds(ir, ids)
						const bytes = encodeKindTokens(
							kinds.map((kind) => ({ kind })),
							(k) => OP_TEXT[k] ?? "7"
						)
						const lexed = OP_TOKENS.lex(bytes)
						const toks = lexed.tokens

						const baseline = parseTier3(irNoFast, "expr", toks, bytes.length)
						const tier1 = parseTokensFast(ir, "expr", toks, bytes.length)
						const tier2 = parseTokensBatch(ir, "expr", toks, bytes.length)

						expect(tier1).toEqual(baseline)
						expect(tier2).toEqual(baseline)

						const expectedOk = baseline._tag === "Parsed"
						expect(recognizeTokensFast(ir, "expr", toks)).toBe(expectedOk)
						expect(recognizeFast(ir, "expr", bytes)).toBe(expectedOk)
						expect(recognizeTokensBatch(ir, "expr", toks)).toBe(expectedOk)
						expect(recognizeBatch(ir, "expr", bytes)).toBe(expectedOk)

						totalCases += 1
					}
				}
			),
			{ numRuns: 80, seed: 515151 }
		)
		expect(totalCases).toBeGreaterThanOrEqual(500)
	})

	it("T-FASTPATH-EQUIV (GENERAL CFGs): Tier 2 Arena GLL + FIRST dispatch matches Tier 3 baseline across >= 1,200 cases", () => {
		let totalCases = 0
		fc.assert(
			fc.property(
				arbRandomCfg({ allowLabels: true }),
				fc.integer({ min: 1, max: 10_000 }),
				({ ir }, seed) => {
					const entry = ir.userRuleNames[0]!
					const samples = sampleGrammarInputs(ir, entry, seed, 12, 8)
					for (const ids of samples) {
						const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
						const bytes = new TextEncoder().encode(kinds.join(" "))
						const lexed = ABC_TOKENS.lex(bytes)
						const toks = lexed.tokens

						const baseline = parseTier3(ir, entry, toks, bytes.length)
						const tier2 = parseTokensBatch(ir, entry, toks, bytes.length)
						expect(tier2).toEqual(baseline)

						const expectedOk = baseline._tag === "Parsed" || baseline._tag === "Ambiguous"
						expect(recognizeTokensBatch(ir, entry, toks)).toBe(expectedOk)
						expect(recognizeBatch(ir, entry, bytes)).toBe(expectedOk)

						totalCases += 1
					}
				}
			),
			{ numRuns: 150, seed: 626262 }
		)
		expect(totalCases).toBeGreaterThanOrEqual(1000)
	})

	it("T-OPT-EQUIV: IR optimization pass (§4.4) on vs off yields identical ParseResults and expected()", () => {
		// Explicit combinator-rich test covering succeed folding, Map(Map) fusion, Map(Tok), single-branch inlining, left-factoring
		const G = grammar(ABC_TOKENS).define<{ S: unknown; sub: unknown }>((g) => ({
			S: alt(
				seq(
					g
						.tok("a")
						.map((t) => t.text.toUpperCase())
						.map((s) => `[${s}]`),
					g.tok("b"),
					succeed("done")
				).map(([a, b, c], sp) => ({ tag: "ab", a, b: b.text, c, sp })),
				seq(
					g
						.tok("a")
						.map((t) => t.text.toUpperCase())
						.map((s) => `[${s}]`),
					g.tok("c")
				).map(([a, c], sp) => ({ tag: "ac", a, c: c.text, sp })),
				seq(g.ref("sub"), opt(hide(g.tok("c")))).map(([sub, oc], sp) => ({
					tag: "sub",
					sub,
					oc: oc?.text ?? null,
					sp
				}))
			),
			sub: label(
				seq(g.tok("b"), succeed(99)).map(([b, n], sp) => ({ b: b.text, n, sp })),
				"sub-item"
			)
		}))

		const prevOpt = TESTING_CONFIG.enableOptimize
		TESTING_CONFIG.enableOptimize = true
		const irOpt = buildCompiledIR(G)
		TESTING_CONFIG.enableOptimize = false
		const irRaw = buildCompiledIR(G)
		TESTING_CONFIG.enableOptimize = prevOpt

		for (const src of ["a b", "a c", "b", "b c", "a", "c", "", "b a"]) {
			const bytes = new TextEncoder().encode(src)
			const lexed = ABC_TOKENS.lex(bytes)
			const rOpt = parseTokensBatch(irOpt, "S", lexed.tokens, bytes.length)
			const rRaw = parseTier3(irRaw, "S", lexed.tokens, bytes.length)
			expect(rOpt).toEqual(rRaw)

			// Check prefix expected() equality
			let sOpt = createGllState(irOpt, "S", true)
			let sRaw = createGllState(irRaw, "S", true)
			expect(sOpt.expected()).toEqual(sRaw.expected())
			for (const tok of lexed.tokens) {
				sOpt = sOpt.feed(tok)
				sRaw = sRaw.feed(tok)
				expect(sOpt.expected()).toEqual(sRaw.expected())
			}
		}

		// Property test across random CFGs with optimization on vs off
		fc.assert(
			fc.property(
				arbRandomCfg({ allowLabels: true }),
				fc.integer({ min: 1, max: 5000 }),
				({ spec }, seed) => {
					const prev = TESTING_CONFIG.enableOptimize
					let irOn: ReturnType<typeof compileRandomCfg>
					let irOff: ReturnType<typeof compileRandomCfg>
					try {
						TESTING_CONFIG.enableOptimize = true
						irOn = compileRandomCfg(spec)
						TESTING_CONFIG.enableOptimize = false
						irOff = compileRandomCfg(spec)
					} finally {
						TESTING_CONFIG.enableOptimize = prev
					}
					if (irOn === null || irOff === null) return
					const entry = irOn.userRuleNames[0]!
					const samples = sampleGrammarInputs(irOn, entry, seed, 8, 7)
					for (const ids of samples) {
						const kinds = kindsFromIds(irOn, ids) as readonly ("a" | "b" | "c")[]
						const toks = makeTokensFromKinds(kinds)
						const endOffset = toks.length > 0 ? toks[toks.length - 1]!.span.end : 0
						const rOn = parseTier3(irOn, entry, toks, endOffset)
						const rOff = parseTier3(irOff, entry, toks, endOffset)
						expect(rOn).toEqual(rOff)
					}
				}
			),
			{ numRuns: 60, seed: 737373 }
		)
	})
})
