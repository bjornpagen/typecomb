import fc from "fast-check"
import { describe, expect, it } from "vitest"
import { checkAmbiguities } from "../src/compile/ambiguity-check.ts"
import { certifyEntryDeterministic } from "../src/compile/certify.ts"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import type { LarkTapeMap } from "../src/compile/types.ts"
import {
	parseTokensBatch,
	recognizeBatch,
	recognizeTokensBatch,
	runBatchGllArena
} from "../src/engine/batch-gll.ts"
import { parseTokensFast, recognizeFast } from "../src/engine/fast.ts"
import {
	createGllState,
	createStreamingState,
	openIncrementalSession,
	parseInput,
	parseTokens,
	recognizeInput
} from "../src/engine/state.ts"
import { countTotalDerivations } from "../src/eval/count.ts"
import { materializeArenaForest } from "../src/eval/evaluate.ts"
import {
	evalTape,
	HDT1_FLAG_UNAMBIGUOUS,
	HDT1_HEADER_BYTES,
	HDT1_MAGIC,
	HDT1_RECORD_BYTES,
	packTapeTagId,
	TAPE_TAG_REDUCE,
	TAPE_TAG_TOK
} from "../src/eval/tape.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { createCounters, TESTING_CONFIG } from "../src/internal/testing.ts"
import { alt, hide, many, opt, sepBy, seq, succeed } from "../src/parser.ts"
import { tokens } from "../src/tokens.ts"
import { ABC_TOKENS, OP_TOKENS, arbOperatorTable, arbRandomCfg } from "./gen/grammars.ts"
import {
	kindIdsOf,
	kindsFromIds,
	makeTokensFromKinds,
	sampleGrammarInputs,
	sampleRandomTokenSeqs
} from "./gen/inputs.ts"
import { earleyCountDerivations, earleyExpectedKinds, earleyRecognize } from "./reference/earley.ts"
import { referencePrattParse } from "./reference/pratt.ts"

const enc = new TextEncoder()

describe("T-ORACLE-RECOGNIZE & T-ORACLE-COUNT: Independent Earley oracle verification", () => {
	it("T-ORACLE-RECOGNIZE: matches Earley recognizer across >= 2,000 random grammar x input cases", () => {
		let totalCases = 0
		fc.assert(
			fc.property(arbRandomCfg(), fc.integer({ min: 1, max: 100_000 }), ({ ir }, seed) => {
				const entry = ir.userRuleNames[0]!
				const sampled = sampleGrammarInputs(ir, entry, seed, 10, 7)
				const randoms = sampleRandomTokenSeqs(ir.numKinds, seed + 999, 6, 6)
				const allSeqs = [...sampled, ...randoms]

				for (const ids of allSeqs) {
					const expected = earleyRecognize(ir, entry, ids)
					const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
					const toks = makeTokensFromKinds(kinds)
					const bytes = enc.encode(kinds.join(" "))

					// Tier 2 batch recognize (tokens + pull-lex)
					expect(recognizeTokensBatch(ir, entry, toks)).toBe(expected)
					expect(recognizeBatch(ir, entry, bytes)).toBe(expected)

					// Tier 3 streaming GLL recognize
					let st = createGllState(ir, entry, false)
					for (const tok of toks) {
						st = st.feed(tok)
						if (!st.alive) break
					}
					expect(st.canFinish).toBe(expected)

					totalCases += 1
				}
			}),
			{ numRuns: 150, seed: 101010 }
		)
		expect(totalCases).toBeGreaterThanOrEqual(2000)
	})

	it("T-ORACLE-COUNT: SPPF derivation counts match independent Earley counter (incl. exponentially ambiguous S = S S S | a)", () => {
		// 1. Exponentially ambiguous cubic grammar S = S S S | a
		const ExpG = grammar(ABC_TOKENS).define<{ S: string }>((g) => ({
			S: alt(
				seq(g.ref("S"), g.ref("S"), g.ref("S")).map(([x, y, z]) => `(${x}${y}${z})`),
				g.tok("a").map((t) => t.text)
			)
		}))
		const expIr = buildCompiledIR(ExpG, { enableFastPath: false })
		for (const n of [1, 3, 5, 7, 9, 11]) {
			const ids = Array.from({ length: n }, () => 0)
			const toks = makeTokensFromKinds(Array.from({ length: n }, () => "a" as const))
			const run = runBatchGllArena(expIr, "S", toks)
			expect(run.ok).toBe(true)
			if (run.ok) {
				const forest = materializeArenaForest(run.arena, run.acceptNode, toks)
				const sppfCount = countTotalDerivations(forest, expIr, 1_000_000)
				const oracleCount = earleyCountDerivations(expIr, "S", ids, 1_000_000)
				expect(sppfCount).toBe(oracleCount)
			}
		}

		// 2. Random CFGs property test
		fc.assert(
			fc.property(arbRandomCfg(), fc.integer({ min: 1, max: 50_000 }), ({ ir }, seed) => {
				const entry = ir.userRuleNames[0]!
				const samples = sampleGrammarInputs(ir, entry, seed, 8, 6)
				for (const ids of samples) {
					const oracle = earleyCountDerivations(ir, entry, ids, 1_000_000)
					const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
					const toks = makeTokensFromKinds(kinds)
					const run = runBatchGllArena(ir, entry, toks)
					if (oracle === 0) {
						expect(run.ok).toBe(false)
					} else {
						expect(run.ok).toBe(true)
						if (run.ok) {
							const forest = materializeArenaForest(run.arena, run.acceptNode, toks)
							expect(countTotalDerivations(forest, ir, 1_000_000)).toBe(oracle)
						}
					}
				}
			}),
			{ numRuns: 60, seed: 202020 }
		)
	})
})

describe("T-PERSIST: ParseState immutability and branching (G5)", () => {
	it("branching s.feed(a) and s.feed(b) never affect each other or s (both Tier 3 GLL and Tier 1 Zippy)", () => {
		const G1 = grammar(ABC_TOKENS).define<{ S: string }>((g) => ({
			S: alt(
				seq(g.tok("a"), g.tok("b")).map(() => "ab"),
				seq(g.tok("a"), g.tok("c")).map(() => "ac")
			)
		}))
		const G2 = grammar(ABC_TOKENS).define<{ S: string }>((g) => ({
			S: alt(
				seq(g.ref("S"), g.tok("b")).map(([s]) => `${s}b`),
				seq(g.ref("S"), g.tok("c")).map(([s]) => `${s}c`),
				g.tok("a").map(() => "a")
			)
		}))

		const irZip = buildCompiledIR(G1, { enableFastPath: true })
		expect(irZip.fast.entryTier.get("S")).toBe("LL1_CLEAN")
		const irGll = buildCompiledIR(G2, { enableFastPath: false })

		const [tokA, tokB, tokC] = makeTokensFromKinds(["a", "b", "c"] as const)

		for (const [ir, isZippy] of [[irZip, true] as const, [irGll, false] as const]) {
			const s0 = isZippy ? createStreamingState(ir, "S", true) : createGllState(ir, "S", true)
			const s1 = s0.feed(tokA!)
			const exp1Before = s1.expected()

			const s2b = s1.feed(tokB!)
			const s2c = s1.feed(tokC!)
			const s2a = s1.feed(tokA!) // dead branch!

			expect(s1.position).toBe(1)
			expect(s1.alive).toBe(true)
			expect(s1.expected()).toEqual(exp1Before)
			expect(s2a.alive).toBe(false)
			expect(s2b.alive).toBe(true)
			expect(s2c.alive).toBe(true)

			const rb = s2b.finish(10)
			const rc = s2c.finish(10)
			expect(rb._tag).toBe("Parsed")
			expect(rc._tag).toBe("Parsed")
			if (rb._tag === "Parsed" && rc._tag === "Parsed") {
				expect(rb.value).toBe("ab")
				expect(rc.value).toBe("ac")
			}

			// Feeding original s0 again still starts cleanly from 0
			expect(s0.position).toBe(0)
			expect(s0.feed(tokA!).feed(tokB!).finish(10)).toEqual(rb)
		}
	})
})

describe("T-EXPECTED & T-EXPECTED-CYCLE: Exact expected(), labels, hide, display, Bug 4 cycles (G6)", () => {
	it("T-EXPECTED: matches independent Earley oracle on random grammars at every prefix", () => {
		fc.assert(
			fc.property(
				arbRandomCfg({ allowLabels: false }),
				fc.integer({ min: 1, max: 50_000 }),
				({ ir }, seed) => {
					const entry = ir.userRuleNames[0]!
					const samples = sampleGrammarInputs(ir, entry, seed, 6, 6)
					for (const ids of samples) {
						const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
						const toks = makeTokensFromKinds(kinds)
						let st = createGllState(ir, entry, false)
						for (let p = 0; p <= toks.length; p += 1) {
							const oracle = earleyExpectedKinds(ir, entry, ids.slice(0, p))
							expect(st.alive).toBe(oracle.alive)
							if (st.alive) {
								const exps = st.expected()
								const gotKinds = exps
									.filter(
										(
											e
										): e is {
											readonly _tag: "Token"
											readonly kind: string
											readonly display?: string
										} => e._tag === "Token"
									)
									.map((e) => ir.tokens.kindToId.get(e.kind)!)
								const gotEnd = exps.some((e) => e._tag === "End")
								expect(gotKinds).toEqual(oracle.kinds)
								expect(gotEnd).toBe(oracle.canEnd)
							}
							if (p < toks.length) {
								st = st.feed(toks[p]!)
							}
						}
					}
				}
			),
			{ numRuns: 70, seed: 303030 }
		)
	})

	it("T-EXPECTED-CYCLE (Bug 4 regression): direct & mutual left recursion terminate and never leak raw tokens past labels", () => {
		const T = tokens({
			Num: { pattern: /[0-9]+/u, display: "number" },
			Plus: { pattern: /\+/u, display: "'+'" },
			a: /a/u,
			b: /b/u,
			x: /x/u,
			y: /y/u,
			ws: { pattern: /\s+/u, skip: true }
		})

		// 1. Direct left recursion with label
		const DirectG = grammar(T).define<{ expr: unknown }>(
			(g) => ({
				expr: alt(seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")), g.tok("Num"))
			}),
			{ labels: { expr: "expression" } }
		)
		const directIr = buildCompiledIR(DirectG, { enableFastPath: false })
		const s0 = createGllState(directIr, "expr", true)
		expect(s0.expected()).toEqual([{ _tag: "Label", label: "expression" }])

		const lex1 = T.lex(enc.encode("1 +"))
		const s1 = s0.feed(lex1.tokens[0]!)
		expect(s1.expected()).toEqual([
			{ _tag: "Token", kind: "Plus", display: "'+'" },
			{ _tag: "End" }
		])
		const s2 = s1.feed(lex1.tokens[1]!)
		expect(s2.expected()).toEqual([{ _tag: "Label", label: "expression" }])

		// 2. Mutual left recursion with label on outer rule A
		const MutualG = grammar(T).define<{ A: unknown; B: unknown }>(
			(g) => ({
				A: alt(seq(g.ref("B"), g.tok("x")), g.tok("a")),
				B: alt(seq(g.ref("A"), g.tok("y")), g.tok("b"))
			}),
			{ labels: { A: "exprA" } }
		)
		const mutualIr = buildCompiledIR(MutualG, { enableFastPath: false })
		const m0 = createGllState(mutualIr, "A", true)
		expect(m0.expected()).toEqual([{ _tag: "Label", label: "exprA" }])
	})

	it("T-LABELS & hide(p): suppresses hidden items unless all active expectations are hidden, attaches display names", () => {
		const T = tokens({
			Ident: { pattern: /[a-z]+/u, display: "identifier" },
			Semi: { pattern: /;/u, display: "';'" },
			Comma: { pattern: /,/u, display: "','" }
		})
		const G = grammar(T).define<{ mixed: unknown; onlyHidden: unknown }>((g) => ({
			mixed: alt(g.tok("Ident"), hide(g.tok("Semi"))),
			onlyHidden: hide(g.tok("Comma"))
		}))
		const ir = buildCompiledIR(G)

		const sm = createStreamingState(ir, "mixed", true)
		expect(sm.expected()).toEqual([{ _tag: "Token", kind: "Ident", display: "identifier" }])

		const sh = createStreamingState(ir, "onlyHidden", true)
		expect(sh.expected()).toEqual([{ _tag: "Token", kind: "Comma", display: "','" }])
	})
})

describe("T-STACK: O(1) JS call stack depth on massive inputs (G2)", () => {
	const T = tokens({
		Num: /[0-9]+/u,
		Plus: /\+/u,
		Caret: /\^/u,
		Minus: /-/u,
		LParen: /\(/u,
		RParen: /\)/u,
		Semi: /;/u,
		ws: { pattern: /\s+/u, skip: true }
	})

	it("parses 100,000-element many() list without stack overflow", () => {
		const G = grammar(T).define<{ items: readonly number[] }>((g) => ({
			items: many(g.tok("Num").map((t) => Number(t.text)))
		}))
		const ir = buildCompiledIR(G)
		const input = enc.encode("1 ".repeat(100_000))
		const res = parseInput<
			"Num" | "Plus" | "Caret" | "Minus" | "LParen" | "RParen" | "Semi",
			readonly number[]
		>(ir, "items", T, input)
		expect(res._tag).toBe("Parsed")
		if (res._tag === "Parsed") {
			expect(res.value.length).toBe(100_000)
		}
	})

	it("parses 100,000 right-recursive statements with Leo without stack overflow", () => {
		const G = grammar(T).define<{ stmts: number }>((g) => ({
			stmts: alt(
				seq(g.tok("Semi"), g.ref("stmts")).map(([, n]) => n + 1),
				g.tok("Semi").map(() => 1)
			)
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = enc.encode(";".repeat(100_000))
		const res = parseTokensBatch(ir, "stmts", T.lex(input).tokens, input.length)
		expect(res._tag).toBe("Parsed")
		if (res._tag === "Parsed") {
			expect(res.value).toBe(100_000)
		}
	})

	it("parses 50,000-deep nested parentheses without stack overflow (Tier 1 & Tier 2)", () => {
		const G = grammar(T).define<{ expr: number }>((g) => ({
			expr: alt(
				seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e + 1),
				g.tok("Num").map(() => 0)
			)
		}))
		const ir = buildCompiledIR(G)
		const depth = 50_000
		const input = enc.encode("(".repeat(depth) + "1" + ")".repeat(depth))
		const lexed = T.lex(input)

		const rFast = parseTokensFast(ir, "expr", lexed.tokens, input.length)
		expect(rFast._tag).toBe("Parsed")
		if (rFast._tag === "Parsed") expect(rFast.value).toBe(depth)

		const rBatch = parseTokensBatch(ir, "expr", lexed.tokens, input.length)
		expect(rBatch._tag).toBe("Parsed")
		if (rBatch._tag === "Parsed") expect(rBatch.value).toBe(depth)
	})

	it("parses 100,000 right-associative `^` and 100,000 prefix `-` without stack overflow", () => {
		const G = grammar(T).define<{ expr: number }>((g) => ({
			expr: branches(
				prec.right(
					4,
					seq(g.ref("expr"), g.tok("Caret"), g.ref("expr")).map(([l, , r]) => l + r)
				),
				prec.right(
					3,
					seq(g.tok("Minus"), g.ref("expr")).map(([, e]) => e + 1)
				),
				g.tok("Num").map(() => 1)
			)
		}))
		const ir = buildCompiledIR(G)
		expect(ir.fast.entryTier.get("expr")).toBe("PRATT_CLEAN")

		const powInput = enc.encode("1^".repeat(99_999) + "1")
		const rPow = parseInput(ir, "expr", T, powInput)
		expect(rPow._tag).toBe("Parsed")
		if (rPow._tag === "Parsed") expect(rPow.value).toBe(100_000)

		const negInput = enc.encode("-".repeat(100_000) + "1")
		const rNeg = parseInput(ir, "expr", T, negInput)
		expect(rNeg._tag).toBe("Parsed")
		if (rNeg._tag === "Parsed") expect(rNeg.value).toBe(100_001)
	})
})

describe("T-EVAL, T-AMBIG, T-SPANS, T-DETERMINISM, T-CONTEXT, T-DEDUP, and evalTape", () => {
	it("T-EVAL: Schrödinger overlap contextual keywords disambiguate via parser frontier", () => {
		const ST = tokens({
			Async: { pattern: /async/u, overlap: true },
			Fn: /fn/u,
			Ident: /[a-z]+/u,
			LParen: /\(/u,
			RParen: /\)/u,
			ws: { pattern: /\s+/u, skip: true }
		})
		const G = grammar(ST).define<{ decl: { readonly isAsync: boolean; readonly name: string } }>(
			(g) => ({
				decl: seq(
					opt(g.tok("Async")),
					g.tok("Fn"),
					g.tok("Ident"),
					g.tok("LParen"),
					g.tok("RParen")
				).map(([a, , name]) => ({ isAsync: a !== null, name: name.text }))
			})
		)
		const ir = buildCompiledIR(G)
		const r1 = parseInput(ir, "decl", ST, enc.encode("async fn async()"))
		expect(r1._tag).toBe("Parsed")
		if (r1._tag === "Parsed") {
			expect(r1.value).toEqual({ isAsync: true, name: "async" })
		}
		const r2 = parseInput(ir, "decl", ST, enc.encode("fn async()"))
		expect(r2._tag).toBe("Parsed")
		if (r2._tag === "Parsed") {
			expect(r2.value).toEqual({ isAsync: false, name: "async" })
		}
	})

	it("T-AMBIG: canonical resolver order, too_many_candidates saturation, and innermost-leftmost reporting", () => {
		let seenCands: readonly string[] = []
		const G = grammar(ABC_TOKENS).define<{ S: string }>(
			(g) => ({
				S: alt(
					seq(g.ref("S"), g.ref("S")).map(([l, r]) => `(${l}${r})`),
					g.tok("a").map((t) => t.text)
				)
			}),
			{
				resolve: {
					S: (cands) => {
						seenCands = [...cands]
						return cands[0]
					}
				}
			}
		)

		const irSmall = buildCompiledIR(G, { maxCandidates: 4 })
		// Catalan(3) = 2 for "a a a" -> canonical splitPos ascending: (a (a a)) before ((a a) a)
		const r3 = parseInput(irSmall, "S", ABC_TOKENS, enc.encode("a a a"))
		expect(r3._tag).toBe("Parsed")
		expect(seenCands).toEqual(["(a(aa))", "((aa)a)"])

		// 6 tokens -> 5 direct binary splits on root S > maxCandidates(4) -> too_many_candidates!
		const r6 = parseInput(irSmall, "S", ABC_TOKENS, enc.encode("a a a a a a"))
		expect(r6._tag).toBe("Ambiguous")
		if (r6._tag === "Ambiguous") {
			expect(r6.ambiguity.rule).toBe("S")
			expect(r6.ambiguity.reason).toBe("too_many_candidates")
		}
	})

	it("T-SPANS: excludes trivia and computes exact byte spans for empty matches (mid-input & EOF)", () => {
		const G = grammar(ABC_TOKENS).define<{
			S: readonly { readonly start: number; readonly end: number }[]
		}>((g) => ({
			S: seq(
				opt(g.tok("a")).map((_, sp) => sp),
				g.tok("b").map((_, sp) => sp),
				opt(g.tok("c")).map((_, sp) => sp)
			).map(([s1, s2, s3], whole) => [s1, s2, s3, whole])
		}))
		const ir = buildCompiledIR(G)
		// "  b  " -> b is [2, 3), leading opt(a) empty span is [2, 2), trailing opt(c) empty span is [5, 5), whole is [2, 3)
		const input = enc.encode("  b  ")
		const r1 = parseInput(ir, "S", ABC_TOKENS, input)
		const r2 = parseTokensBatch(ir, "S", ABC_TOKENS.lex(input).tokens, input.length)
		const st = createStreamingState(ir, "S", true)
		const r3 = st.feed(ABC_TOKENS.lex(input).tokens[0]!).finish(input.length)

		const expectedSpans = [
			{ start: 2, end: 2 },
			{ start: 2, end: 3 },
			{ start: 5, end: 5 },
			{ start: 2, end: 3 }
		]
		expect(r1._tag).toBe("Parsed")
		if (r1._tag === "Parsed") expect(r1.value).toEqual(expectedSpans)
		expect(r2).toEqual(r1)
		expect(r3).toEqual(r1)
	})

	it("T-CONTEXT: enclosing ErrorContext[] (innermost first, capped at 8) and post-failure diagnose hooks", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Ident: /[a-z]+/u,
			LParen: /\(/u,
			RParen: /\)/u,
			Comma: /,/u,
			ws: { pattern: /\s+/u, skip: true }
		})
		let hookCalls = 0
		const G = grammar(T).define<{ call: unknown; arg: unknown }>(
			(g) => ({
				call: seq(
					g.tok("Ident"),
					g.tok("LParen"),
					sepBy(g.ref("arg"), g.tok("Comma")),
					g.tok("RParen")
				),
				arg: alt(g.ref("call"), g.tok("Num"))
			}),
			{
				labels: { call: "function call" },
				diagnose: [
					(err) => {
						hookCalls += 1
						if (err._tag === "UnexpectedEnd") {
							return { message: "unclosed call parenthesis", help: "add ')'" }
						}
						return null
					}
				]
			}
		)
		const ir = buildCompiledIR(G)

		// Happy path: diagnose hook NEVER called!
		const okRes = parseInput(ir, "call", T, enc.encode("f(g(1))"))
		expect(okRes._tag).toBe("Parsed")
		expect(hookCalls).toBe(0)

		// Nested error (10 deep calls missing closing ')') -> context capped at 8, innermost first, hint attached!
		const deep = "f(".repeat(10) + "1"
		const errRes = parseInput(ir, "call", T, enc.encode(deep))
		expect(errRes._tag).toBe("Rejected")
		expect(hookCalls).toBe(1)
		if (errRes._tag === "Rejected" && errRes.error._tag === "UnexpectedEnd") {
			expect(errRes.error.context.length).toBe(8)
			// Both `call` and `arg` are open user rules at each nesting level: 18, 16, 14, 12
			expect(errRes.error.context[0]).toEqual({
				rule: "call",
				label: "function call",
				startOffset: 18
			})
			expect(errRes.error.context[1]).toEqual({
				rule: "arg",
				label: null,
				startOffset: 18
			})
			expect(errRes.error.context[7]!.startOffset).toBe(12)
			expect(errRes.error.hint).toEqual({
				message: "unclosed call parenthesis",
				help: "add ')'"
			})
		}
	})

	it("T-EVAL: user map callback exceptions propagate unchanged (§2.4)", () => {
		class CustomEvalError extends Error {}
		const G = grammar(ABC_TOKENS).define<{ S: string }>((g) => ({
			S: g.tok("a").map(() => {
				throw new CustomEvalError("boom")
			})
		}))
		const ir = buildCompiledIR(G)
		expect(() => parseInput(ir, "S", ABC_TOKENS, enc.encode("a"))).toThrow(CustomEvalError)
		expect(() => parseTokensBatch(ir, "S", ABC_TOKENS.lex(enc.encode("a")).tokens, 1)).toThrow(
			CustomEvalError
		)
	})

	it("T-DEDUP: debugAssertDedup holds across Tier 2 and Tier 3 on random ambiguous/recursive grammars", () => {
		const prev = TESTING_CONFIG.debugAssertDedup
		TESTING_CONFIG.debugAssertDedup = true
		try {
			fc.assert(
				fc.property(arbRandomCfg(), fc.integer({ min: 1, max: 10_000 }), ({ ir }, seed) => {
					const entry = ir.userRuleNames[0]!
					const samples = sampleGrammarInputs(ir, entry, seed, 6, 7)
					for (const ids of samples) {
						const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
						const toks = makeTokensFromKinds(kinds)
						const endOffset = toks.length > 0 ? toks[toks.length - 1]!.span.end : 0
						parseTokensBatch(ir, entry, toks, endOffset)
						let st = createGllState(ir, entry, true)
						for (const tok of toks) {
							st = st.feed(tok)
							if (!st.alive) break
						}
						st.finish(endOffset)
					}
				}),
				{ numRuns: 40, seed: 808080 }
			)
		} finally {
			TESTING_CONFIG.debugAssertDedup = prev
		}
	})

	it("T-DETERMINISM & evalTape: self-contained binary HDT1 tape produces bit-for-bit identical AST", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Plus: /\+/u,
			ws: { pattern: /\s+/u, skip: true }
		})
		const G = grammar(T).define<{ expr: number }>((g) => ({
			expr: branches(
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => l + r)
				),
				g.tok("Num").map((t) => Number(t.text))
			)
		}))
		const ir = buildCompiledIR(G)
		const input = enc.encode("12 + 34")
		const expected = parseInput(ir, "expr", T, input)
		expect(expected._tag).toBe("Parsed")

		const exprRule = ir.rules[ir.userRuleIds.get("expr")!]!
		const addBranch = exprRule.branches[0]!
		const numBranch = exprRule.branches[1]!

		const tapeMap: LarkTapeMap = {
			terminalToKind: new Int32Array([0, 1]),
			ruleBranchOffset: new Int32Array([0]),
			ruleBranchCount: new Int32Array([2]),
			branchMap: new Int32Array([addBranch, numBranch]),
			ruleToIrRule: new Int32Array([exprRule.id]),
			ruleToLocalState: new Int32Array([0])
		}

		// Post-order events for "12 + 34":
		// TOK(Num, 0..2), REDUCE(expr, numBranch=1, 0..2), TOK(Plus, 3..4), TOK(Num, 5..7), REDUCE(expr, numBranch=1, 5..7), REDUCE(expr, addBranch=0, 0..7)
		const rawEvents = new Uint32Array([
			packTapeTagId(TAPE_TAG_TOK, 0),
			0,
			0,
			2,
			packTapeTagId(TAPE_TAG_REDUCE, 0),
			1,
			0,
			2,
			packTapeTagId(TAPE_TAG_TOK, 1),
			0,
			3,
			4,
			packTapeTagId(TAPE_TAG_TOK, 0),
			0,
			5,
			7,
			packTapeTagId(TAPE_TAG_REDUCE, 0),
			1,
			5,
			7,
			packTapeTagId(TAPE_TAG_REDUCE, 0),
			0,
			0,
			7
		])

		const eventCount = rawEvents.length >>> 2
		const hdt1 = new Uint8Array(
			HDT1_HEADER_BYTES + eventCount * HDT1_RECORD_BYTES + input.byteLength
		)
		const view = new DataView(hdt1.buffer, hdt1.byteOffset, hdt1.byteLength)
		view.setUint32(0, HDT1_MAGIC, true)
		view.setUint32(4, HDT1_FLAG_UNAMBIGUOUS, true)
		view.setUint32(40, eventCount, true)
		view.setUint32(44, input.byteLength, true)
		for (let i = 0; i < rawEvents.length; i += 1) {
			view.setUint32(HDT1_HEADER_BYTES + i * 4, rawEvents[i] ?? 0, true)
		}
		hdt1.set(input, HDT1_HEADER_BYTES + eventCount * HDT1_RECORD_BYTES)

		const hdtRes = evalTape(ir, "expr", hdt1, tapeMap)
		expect(hdtRes).toEqual(expected)

		// Ambiguous HDT1 tape returns Ambiguous directly
		const ambig = new Uint8Array(HDT1_HEADER_BYTES + input.byteLength)
		const aView = new DataView(ambig.buffer, ambig.byteOffset, ambig.byteLength)
		aView.setUint32(0, HDT1_MAGIC, true)
		aView.setUint32(4, 0, true)
		aView.setUint32(40, 0, true)
		aView.setUint32(44, input.byteLength, true)
		ambig.set(input, HDT1_HEADER_BYTES)
		expect(evalTape(ir, "expr", ambig, tapeMap)._tag).toBe("Ambiguous")

		// Non-HDT1 / truncated buffer is strictly rejected
		expect(evalTape(ir, "expr", input, tapeMap)._tag).toBe("Rejected")
	})
})

describe("T-PREC, T-PREC-DAG, T-DANGLING-ELSE, T-PREC-PRATT (§6.5)", () => {
	const PT = tokens({
		Num: /[0-9]+/u,
		If: /if/u,
		Then: /then/u,
		Else: /else/u,
		Let: /let/u,
		In: /in/u,
		Ident: /[a-z][a-z0-9]*/u,
		Plus: /\+/u,
		Minus: /-/u,
		Star: /\*/u,
		Caret: /\^/u,
		Bang: /!/u,
		Lt: /</u,
		Eq: /==/u,
		BitAnd: /&/u,
		Assign: /=/u,
		QMark: /\?/u,
		Colon: /:/u,
		LParen: /\(/u,
		RParen: /\)/u,
		ws: { pattern: /\s+/u, skip: true }
	})

	it("T-PREC: passes all §6.5 numeric precedence, associativity, nonAssoc, and deep-conflict worked cases", () => {
		const G = grammar(PT).define<{ expr: string }>((g) => ({
			expr: branches(
				prec.nonAssoc(
					0,
					seq(g.ref("expr"), g.tok("Lt"), g.ref("expr")).map(([l, , r]) => `(< ${l} ${r})`)
				),
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => `(+ ${l} ${r})`)
				),
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("Minus"), g.ref("expr")).map(([l, , r]) => `(- ${l} ${r})`)
				),
				prec.right(
					1,
					seq(g.tok("If"), g.ref("expr"), g.tok("Then"), g.ref("expr")).map(
						([, c, , b]) => `(if ${c} ${b})`
					)
				)._tag === "PrecBranch"
					? prec.right(
							0.5,
							seq(g.tok("If"), g.ref("expr"), g.tok("Then"), g.ref("expr")).map(
								([, c, , b]) => `(if ${c} ${b})`
							)
						)
					: prec.right(
							0.5,
							seq(g.tok("If"), g.ref("expr"), g.tok("Then"), g.ref("expr")).map(
								([, c, , b]) => `(if ${c} ${b})`
							)
						),
				prec.left(
					2,
					seq(g.ref("expr"), g.tok("Star"), g.ref("expr")).map(([l, , r]) => `(* ${l} ${r})`)
				),
				prec.right(
					3,
					seq(g.tok("Minus"), g.ref("expr")).map(([, e]) => `(neg ${e})`)
				),
				prec.right(
					4,
					seq(g.ref("expr"), g.tok("Caret"), g.ref("expr")).map(([l, , r]) => `(^ ${l} ${r})`)
				),
				prec.left(
					5,
					seq(g.ref("expr"), g.tok("Bang")).map(([e]) => `(! ${e})`)
				),
				seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
				g.tok("Num").map((t) => t.text),
				g.tok("Ident").map((t) => t.text)
			)
		}))
		const ir = buildCompiledIR(G)
		const evalStr = (s: string) => parseInput(ir, "expr", PT, enc.encode(s))

		const cases: readonly [string, string][] = [
			["a - b - c", "(- (- a b) c)"],
			["a ^ b ^ c", "(^ a (^ b c))"],
			["-2 ^ 2", "(neg (^ 2 2))"],
			["2 ^ -3", "(^ 2 (neg 3))"],
			["-a!", "(neg (! a))"],
			["x + if c then a + b", "(+ x (if c (+ a b)))"],
			["a ^ b! ^ c", "(^ a (^ (! b) c))"],
			["- - x", "(neg (neg x))"]
		]
		for (const [src, want] of cases) {
			const r = evalStr(src)
			expect(r._tag, `input: ${src}`).toBe("Parsed")
			if (r._tag === "Parsed") expect(r.value, `input: ${src}`).toBe(want)
		}

		// nonAssoc rejection: a < b < c, and nonAssoc(0) mixed with tighter level 0.5/1
		expect(evalStr("a < b < c")._tag).toBe("Rejected")
		const mixed = evalStr("a + b < c + d")
		expect(mixed._tag).toBe("Parsed")
		if (mixed._tag === "Parsed") expect(mixed.value).toBe("(< (+ a b) (+ c d))")
	})

	it("T-PREC-DAG: partial-order DAG incomparable reject vs ambiguous, asymmetric ternary, and operator cliques", () => {
		// 1. Precedence DAG: bitAnd || eq
		const makeDag = (incomparable: "reject" | "ambiguous") =>
			buildCompiledIR(
				grammar(PT).define<{ expr: string }>(
					(g) => ({
						expr: branches(
							prec.group(
								"bitAnd",
								seq(g.ref("expr"), g.tok("BitAnd"), g.ref("expr")).map(
									([l, , r]) => `(& ${l} ${r})`
								)
							),
							prec.group(
								"eq",
								seq(g.ref("expr"), g.tok("Eq"), g.ref("expr")).map(([l, , r]) => `(== ${l} ${r})`)
							),
							prec.group(
								"add",
								seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => `(+ ${l} ${r})`)
							),
							seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
							g.tok("Ident").map((t) => t.text)
						)
					}),
					{
						precedence: {
							expr: {
								groups: {
									add: { assoc: "left", tighterThan: ["bitAnd", "eq"] },
									bitAnd: { assoc: "left" },
									eq: { assoc: "nonAssoc" }
								},
								incomparable
							}
						}
					}
				)
			)

		const dagReject = makeDag("reject")
		expect(parseInput(dagReject, "expr", PT, enc.encode("a & b == c"))._tag).toBe("Rejected")
		const okParen = parseInput(dagReject, "expr", PT, enc.encode("(a & b) == c"))
		expect(okParen._tag).toBe("Parsed")
		if (okParen._tag === "Parsed") expect(okParen.value).toBe("(== (& a b) c)")

		const dagAmbig = makeDag("ambiguous")
		expect(parseInput(dagAmbig, "expr", PT, enc.encode("a & b == c"))._tag).toBe("Ambiguous")

		// 2. Asymmetric ternary: a ? b : c = d -> a ? b : (c = d); a = b ? c : d -> a = (b ? c : d)
		const TernG = grammar(PT).define<{ expr: string }>(
			(g) => ({
				expr: branches(
					prec.group(
						"assign",
						seq(g.ref("expr"), g.tok("Assign"), g.ref("expr")).map(([l, , r]) => `(= ${l} ${r})`)
					),
					prec.asymmetric(
						{ left: "cond", right: "assign" },
						seq(g.ref("expr"), g.tok("QMark"), g.ref("expr"), g.tok("Colon"), g.ref("expr")).map(
							([c, , t, , f]) => `(?: ${c} ${t} ${f})`
						)
					),
					g.tok("Ident").map((t) => t.text)
				)
			}),
			{
				precedence: {
					expr: {
						groups: {
							cond: { assoc: "right", tighterThan: ["assign"] },
							assign: { assoc: "right" }
						}
					}
				}
			}
		)
		const ternIr = buildCompiledIR(TernG)
		const t1 = parseInput(ternIr, "expr", PT, enc.encode("a ? b : c = d"))
		expect(t1._tag).toBe("Parsed")
		if (t1._tag === "Parsed") expect(t1.value).toBe("(?: a b (= c d))")

		const t2 = parseInput(ternIr, "expr", PT, enc.encode("a = b ? c : d"))
		expect(t2._tag).toBe("Parsed")
		if (t2._tag === "Parsed") expect(t2.value).toBe("(= a (?: b c d))")

		// 3. Operator clique: 1 + let x = 2 in 3 + 4 -> (+ 1 (let x 2 (+ 3 4)))
		const CliqueG = grammar(PT).define<{ expr: string; letExpr: string }>(
			(g) => ({
				expr: branches(
					prec.left(
						2,
						seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => `(+ ${l} ${r})`)
					),
					g.ref("letExpr"),
					g.tok("Num").map((t) => t.text)
				),
				letExpr: branches(
					prec.right(
						1,
						seq(
							g.tok("Let"),
							g.tok("Ident"),
							g.tok("Assign"),
							g.ref("expr"),
							g.tok("In"),
							g.ref("expr")
						).map(([, id, , v, , body]) => `(let ${id.text} ${v} ${body})`)
					)
				)
			}),
			{ cliques: [["expr", "letExpr"]] }
		)
		const cliqueIr = buildCompiledIR(CliqueG)
		const cRes = parseInput(cliqueIr, "expr", PT, enc.encode("1 + let x = 2 in 3 + 4"))
		expect(cRes._tag).toBe("Parsed")
		if (cRes._tag === "Parsed") expect(cRes.value).toBe("(+ 1 (let x 2 (+ 3 4)))")
	})

	it("T-DANGLING-ELSE: both indexed forbid and notFollowedBy disambiguate shallow & deep dangling-else with exact expected()", () => {
		const ForbidG = grammar(PT).define<{ stmt: string }>((g) => ({
			stmt: branches(
				prec.tagged(
					"IfNoElse",
					seq(g.tok("If"), g.tok("Ident"), g.tok("Then"), g.ref("stmt")).map(
						([, c, , t]) => `(if ${c.text} ${t})`
					)
				),
				seq(
					g.tok("If"),
					g.tok("Ident"),
					g.tok("Then"),
					g.ref("stmt", { forbid: ["IfNoElse"], forbidMode: "deepRight" }),
					g.tok("Else"),
					g.ref("stmt")
				).map(([, c, , t, , f]) => `(ife ${c.text} ${t} ${f})`),
				g.tok("Ident").map((t) => t.text)
			)
		}))

		const NfbG = grammar(PT).define<{ stmt: string }>((g) => ({
			stmt: alt(
				g
					.notFollowedBy(seq(g.tok("If"), g.tok("Ident"), g.tok("Then"), g.ref("stmt")), "Else")
					.map(([, c, , t]) => `(if ${c.text} ${t})`),
				seq(
					g.tok("If"),
					g.tok("Ident"),
					g.tok("Then"),
					g.ref("stmt"),
					g.tok("Else"),
					g.ref("stmt")
				).map(([, c, , t, , f]) => `(ife ${c.text} ${t} ${f})`),
				g.tok("Ident").map((t) => t.text)
			)
		}))

		for (const ir of [buildCompiledIR(ForbidG), buildCompiledIR(NfbG)]) {
			const r1 = parseInput(ir, "stmt", PT, enc.encode("if c1 then if c2 then a else b"))
			expect(r1._tag).toBe("Parsed")
			if (r1._tag === "Parsed") expect(r1.value).toBe("(if c1 (ife c2 a b))")

			const r2 = parseInput(
				ir,
				"stmt",
				PT,
				enc.encode("if c1 then if c2 then a else if c3 then b else d")
			)
			expect(r2._tag).toBe("Parsed")
			if (r2._tag === "Parsed") expect(r2.value).toBe("(if c1 (ife c2 a (ife c3 b d)))")
		}

		// Verify exact expected() on notFollowedBy grammar against independent Earley oracle
		const nfbIr = buildCompiledIR(NfbG)
		const lexed = PT.lex(enc.encode("if c1 then a else b"))
		const ids = kindIdsOf(
			nfbIr,
			lexed.tokens.map((t) => t.kind)
		)
		let st = createGllState(nfbIr, "stmt", false)
		for (let p = 0; p <= lexed.tokens.length; p += 1) {
			const oracle = earleyExpectedKinds(nfbIr, "stmt", ids.slice(0, p))
			expect(st.alive).toBe(oracle.alive)
			const gotKinds = st
				.expected()
				.filter((e): e is { readonly _tag: "Token"; readonly kind: string } => e._tag === "Token")
				.map((e) => nfbIr.tokens.kindToId.get(e.kind)!)
			expect(gotKinds).toEqual(oracle.kinds)
			if (p < lexed.tokens.length) st = st.feed(lexed.tokens[p]!)
		}
	})

	it("T-PREC-PRATT: random operator tables match independent reference Pratt parser", () => {
		const opText: Readonly<Record<string, string>> = {
			Num: "1",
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
		fc.assert(
			fc.property(arbOperatorTable(), fc.integer({ min: 1, max: 50_000 }), ({ ops, ir }, seed) => {
				const samples = sampleGrammarInputs(ir, "expr", seed, 12, 10)
				for (const ids of samples) {
					const kinds = kindsFromIds(ir, ids)
					const refVal = referencePrattParse(ops, kinds)
					const bytes = enc.encode(kinds.map((k) => opText[k] ?? "1").join(" "))
					const got = parseInput(ir, "expr", OP_TOKENS, bytes)
					if (refVal === null) {
						expect(got._tag).toBe("Rejected")
					} else {
						expect(got._tag).toBe("Parsed")
						if (got._tag === "Parsed") {
							expect(got.value).toBe(refVal)
						}
					}
				}
			}),
			{ numRuns: 60, seed: 404040 }
		)
	})
})

function measureOps(fn: () => void): number {
	const counters = createCounters()
	const prev = TESTING_CONFIG.counters
	TESTING_CONFIG.counters = counters
	try {
		fn()
		return counters.descriptors + counters.gssNodes + counters.gssEdges + counters.sppfNodes
	} finally {
		TESTING_CONFIG.counters = prev
	}
}

describe("T-CUBIC & T-LINEAR: Operation-count complexity bounds (G3, G4)", () => {
	it("T-CUBIC: worst-case S = S S S | a grows at most O(n^3)", () => {
		const G = grammar(ABC_TOKENS).define<{ S: string }>((g) => ({
			S: alt(
				seq(g.ref("S"), g.ref("S"), g.ref("S")).map(([x, y, z]) => `${x}${y}${z}`),
				g.tok("a").map((t) => t.text)
			)
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const c10 = measureOps(() => {
			recognizeTokensBatch(
				ir,
				"S",
				makeTokensFromKinds(Array.from({ length: 10 }, () => "a" as const))
			)
		})
		const c20 = measureOps(() => {
			recognizeTokensBatch(
				ir,
				"S",
				makeTokensFromKinds(Array.from({ length: 20 }, () => "a" as const))
			)
		})
		// Doubling n from 10 to 20 must scale by <= ~8.5x (cubic bound)
		expect(c20 / Math.max(1, c10)).toBeLessThanOrEqual(8.5)
	})

	it("T-LINEAR: O(n) operation-count ratio count(2n)/count(n) <= 2.1 across all §13 linear classes", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Plus: /\+/u,
			Caret: /\^/u,
			LParen: /\(/u,
			RParen: /\)/u,
			LBracket: /\[/u,
			RBracket: /\]/u,
			Comma: /,/u,
			Semi: /;/u,
			If: /if/u,
			Then: /then/u,
			Else: /else/u,
			Ident: /[a-z]+/u,
			ws: { pattern: /\s+/u, skip: true }
		})

		// 1. LL1_CLEAN JSON-like array
		const ArrG = grammar(T).define<{ val: unknown }>((g) => ({
			val: alt(
				seq(g.tok("LBracket"), sepBy(g.ref("val"), g.tok("Comma")), g.tok("RBracket")),
				g.tok("Num")
			)
		}))
		const arrIr = buildCompiledIR(ArrG)
		expect(arrIr.fast.entryTier.get("val")).toBe("LL1_CLEAN")
		const arrN = enc.encode("[" + Array.from({ length: 500 }, () => "1").join(",") + "]")
		const arr2N = enc.encode("[" + Array.from({ length: 1000 }, () => "1").join(",") + "]")
		const cArr1 = measureOps(() => parseInput(arrIr, "val", T, arrN))
		const cArr2 = measureOps(() => parseInput(arrIr, "val", T, arr2N))
		expect(cArr2 / cArr1).toBeLessThanOrEqual(2.1)

		// 2. PRATT_CLEAN expression grammar (both Tier 1 and Tier 2/3 GLL)
		const CalcG = grammar(T).define<{ expr: number }>((g) => ({
			expr: branches(
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([a, , b]) => a + b)
				),
				prec.right(
					2,
					seq(g.ref("expr"), g.tok("Caret"), g.ref("expr")).map(([a, , b]) => a + b)
				),
				g.tok("Num").map(() => 1)
			)
		}))
		const calcIr = buildCompiledIR(CalcG)
		const exprN = enc.encode("1 + ".repeat(400) + "1")
		const expr2N = enc.encode("1 + ".repeat(800) + "1")
		expect(
			measureOps(() => parseInput(calcIr, "expr", T, expr2N)) /
				measureOps(() => parseInput(calcIr, "expr", T, exprN))
		).toBeLessThanOrEqual(2.1)
		expect(
			measureOps(() => parseTokensBatch(calcIr, "expr", T.lex(expr2N).tokens, expr2N.length)) /
				measureOps(() => parseTokensBatch(calcIr, "expr", T.lex(exprN).tokens, exprN.length))
		).toBeLessThanOrEqual(2.1)

		// 3. Right-recursive chain with trailing succeed() (Leo)
		const RightG = grammar(T).define<{ stmts: number }>((g) => ({
			stmts: alt(
				seq(g.tok("Semi"), g.ref("stmts"), succeed(1)).map(([, n]) => n + 1),
				g.tok("Semi").map(() => 1)
			)
		}))
		const rightIr = buildCompiledIR(RightG, { enableFastPath: false })
		const rN = T.lex(enc.encode(";".repeat(500))).tokens
		const r2N = T.lex(enc.encode(";".repeat(1000))).tokens
		expect(
			measureOps(() => parseTokensBatch(rightIr, "stmts", r2N, 1000)) /
				measureOps(() => parseTokensBatch(rightIr, "stmts", rN, 500))
		).toBeLessThanOrEqual(2.1)

		// 4. Deep nesting (((1)))
		const NestG = grammar(T).define<{ e: number }>((g) => ({
			e: alt(
				seq(g.tok("LParen"), g.ref("e"), g.tok("RParen")).map(([, v]) => v + 1),
				g.tok("Num").map(() => 0)
			)
		}))
		const nestIr = buildCompiledIR(NestG)
		const n1 = enc.encode("(".repeat(500) + "1" + ")".repeat(500))
		const n2 = enc.encode("(".repeat(1000) + "1" + ")".repeat(1000))
		expect(
			measureOps(() => recognizeFast(nestIr, "e", n2)) /
				measureOps(() => recognizeFast(nestIr, "e", n1))
		).toBeLessThanOrEqual(2.1)

		// 5. Dangling-else with notFollowedBy
		const IfG = grammar(T).define<{ stmt: number }>((g) => ({
			stmt: alt(
				g
					.notFollowedBy(seq(g.tok("If"), g.tok("Ident"), g.tok("Then"), g.ref("stmt")), "Else")
					.map(([, , , s]) => s + 1),
				seq(
					g.tok("If"),
					g.tok("Ident"),
					g.tok("Then"),
					g.ref("stmt"),
					g.tok("Else"),
					g.ref("stmt")
				).map(([, , , a, , b]) => a + b),
				g.tok("Ident").map(() => 1)
			)
		}))
		const ifIr = buildCompiledIR(IfG)
		const if1 = enc.encode("if c then ".repeat(300) + "a")
		const if2 = enc.encode("if c then ".repeat(600) + "a")
		expect(
			measureOps(() => recognizeInput(ifIr, "stmt", if2)) /
				measureOps(() => recognizeInput(ifIr, "stmt", if1))
		).toBeLessThanOrEqual(2.1)
	})
})

describe("T-INCREMENTAL: Prefix-checkpointed IncrementalSession", () => {
	it("applies 50 random edits to a 5,000-token document matching fresh parse() and reusing prefix checkpoints", () => {
		const T = tokens({
			Num: /[0-9]+/u,
			Comma: /,/u,
			ws: { pattern: /\s+/u, skip: true }
		})
		const G = grammar(T).define<{ list: readonly number[] }>((g) => ({
			list: sepBy(
				g.tok("Num").map((t) => Number(t.text)),
				g.tok("Comma")
			)
		}))
		const ir = buildCompiledIR(G)

		// Build 5,000-token list (2,500 numbers + 2,499 commas = 4,999 tokens)
		let doc = Array.from({ length: 2500 }, (_, i) => String(i % 100)).join(",")
		let session = openIncrementalSession<"Num" | "Comma", readonly number[]>(
			ir,
			"list",
			T,
			enc.encode(doc),
			64
		)

		expect(session.result._tag).toBe("Parsed")
		expect(session.tokens.length).toBe(4999)

		// Verify checkpoint reuse: editing near the end does far fewer descriptors than full parse!
		const endPos = doc.length - 2
		const tailEdited = doc.slice(0, endPos) + "77"
		const countersInc = createCounters()
		const countersFresh = createCounters()
		const prevC = TESTING_CONFIG.counters
		try {
			TESTING_CONFIG.counters = countersInc
			session = session.applyEdit(enc.encode(tailEdited), {
				startByte: endPos,
				oldEndByte: doc.length,
				newEndByte: tailEdited.length
			})
			TESTING_CONFIG.counters = countersFresh
			const fresh = parseInput(ir, "list", T, enc.encode(tailEdited))
			expect(session.result).toEqual(fresh)
			expect(countersInc.descriptors).toBeLessThan(countersFresh.descriptors / 10)
		} finally {
			TESTING_CONFIG.counters = prevC
		}
		doc = tailEdited

		// Apply 50 deterministic random local edits across the document
		let rng = 0x13579bdf
		const nextInt = (bound: number): number => {
			rng = (rng ^ (rng << 13)) >>> 0
			rng = (rng ^ (rng >>> 17)) >>> 0
			rng = (rng ^ (rng << 5)) >>> 0
			return rng % bound
		}

		for (let step = 0; step < 50; step += 1) {
			const startByte = nextInt(doc.length - 10)
			const oldLen = 1 + nextInt(5)
			const oldEndByte = Math.min(doc.length, startByte + oldLen)
			// Alternate between valid numeric edits and occasional syntax-breaking edits
			const repl = step % 7 === 0 ? "," : String(10 + nextInt(89))
			const nextDoc = doc.slice(0, startByte) + repl + doc.slice(oldEndByte)
			const nextBytes = enc.encode(nextDoc)

			session = session.applyEdit(nextBytes, {
				startByte,
				oldEndByte,
				newEndByte: startByte + repl.length
			})
			const fresh = parseInput(ir, "list", T, nextBytes)
			expect(session.result).toEqual(fresh)
			doc = nextDoc
		}
	})
})

describe("T-AMBIG-ANALYZE & T-CERTIFY: Hybrid AmbiDexter + SinBAD ambiguity checker", () => {
	const T = tokens({
		If: /if/u,
		Then: /then/u,
		Else: /else/u,
		a: /a/u,
		b: /b/u,
		Plus: /\+/u,
		Num: /[0-9]+/u,
		LParen: /\(/u,
		RParen: /\)/u,
		ws: { pattern: /\s+/u, skip: true }
	})

	it("reports AmbiguityUnproven, never silence, when the bounded search neither proves nor refutes", () => {
		// Ambiguous only on inputs of 17 tokens: s -> p^15 y | p^15 z, y -> a a, z -> a a.
		// The witness is longer than the default search bound, so the check cannot find it.
		const LongG = grammar(T).define<{ s: string; y: string; z: string }>((g) => ({
			s: alt(
				seq(
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.ref("y")
				).map(() => "y"),
				seq(
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.tok("a"),
					g.ref("z")
				).map(() => "z")
			),
			y: seq(g.tok("b"), g.tok("b")).map(() => "y"),
			z: seq(g.tok("b"), g.tok("b")).map(() => "z")
		}))
		const longIr = buildCompiledIR(LongG)
		const kinds = [...Array.from({ length: 15 }, () => "a"), "b", "b"]
		expect(parseTokens(longIr, "s", makeTokensFromKinds(kinds), kinds.length)._tag).toBe(
			"Ambiguous"
		)
		const longWarn = checkAmbiguities(longIr)
		expect(longWarn).toContainEqual({
			_tag: "AmbiguityUnproven",
			entry: "s",
			maxWitnessLength: 16,
			maxSearchSteps: 2000
		})
		expect(longWarn.some((w) => w._tag === "AmbiguityWitness")).toBe(false)
	})

	it("finds zero-false-positive minimal AmbiguityWitnesses on ambiguous grammars and zero on deterministic grammars", () => {
		// 1. Unambiguous Calc -> certified deterministic, zero witnesses
		const UnambigG = grammar(T).define<{ expr: number }>((g) => ({
			expr: branches(
				prec.left(
					1,
					seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => l + r)
				),
				seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
				g.tok("Num").map((t) => Number(t.text))
			)
		}))
		const unambigIr = buildCompiledIR(UnambigG)
		expect(certifyEntryDeterministic(unambigIr, "expr")).toBe("LL1_PRATT")
		expect(checkAmbiguities(unambigIr)).toEqual([])

		// 2. Classic S = S S | a -> finds minimal witness ["a", "a", "a"] with witnessCount >= 2
		const SsG = grammar(T).define<{ S: string }>((g) => ({
			S: alt(
				seq(g.ref("S"), g.ref("S")).map(([l, r]) => l + r),
				g.tok("a").map((t) => t.text)
			)
		}))
		const ssIr = buildCompiledIR(SsG)
		expect(certifyEntryDeterministic(ssIr, "S")).toBeNull()
		const ssWarn = checkAmbiguities(ssIr)
		expect(ssWarn.length).toBe(1)
		const w0 = ssWarn[0]!
		expect(w0._tag).toBe("AmbiguityWitness")
		if (w0._tag === "AmbiguityWitness") {
			expect(w0.entry).toBe("S")
			expect(w0.rule).toBe("S")
			expect(w0.tokens).toEqual(["a", "a", "a"])
			expect(w0.witnessCount).toBe(2)
			// Verify witness really IS ambiguous when parsed directly
			const check = parseTokens(ssIr, "S", makeTokensFromKinds(w0.tokens), w0.tokens.length)
			expect(check._tag).toBe("Ambiguous")
		}

		// 3. Undisambiguated dangling-else -> finds exact minimal witness
		const DangG = grammar(T).define<{ stmt: unknown }>((g) => ({
			stmt: alt(
				seq(g.tok("If"), g.tok("a"), g.tok("Then"), g.ref("stmt")),
				seq(g.tok("If"), g.tok("a"), g.tok("Then"), g.ref("stmt"), g.tok("Else"), g.ref("stmt")),
				g.tok("b")
			)
		}))
		const dangIr = buildCompiledIR(DangG)
		const dangWarn = checkAmbiguities(dangIr, { maxWitnessLength: 12 })
		expect(dangWarn.length).toBe(1)
		const wd = dangWarn[0]!
		expect(wd._tag).toBe("AmbiguityWitness")
		if (wd._tag === "AmbiguityWitness") {
			expect(wd.entry).toBe("stmt")
			expect(wd.rule).toBe("stmt")
			expect(wd.witnessCount).toBeGreaterThanOrEqual(2)
			const check = parseTokens(dangIr, "stmt", makeTokensFromKinds(wd.tokens), wd.tokens.length)
			expect(check._tag).toBe("Ambiguous")
		}
	})
})
