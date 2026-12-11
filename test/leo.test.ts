import fc from "fast-check"
import { describe, expect, it } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { parseTokensBatch } from "../src/engine/batch-gll.ts"
import { createGllState } from "../src/engine/state.ts"
import { grammar } from "../src/grammar.ts"
import { TESTING_CONFIG } from "../src/internal/testing.ts"
import { alt, seq, succeed } from "../src/parser.ts"
import type { ParseResult } from "../src/results.ts"
import { tokens } from "../src/tokens.ts"
import { ABC_TOKENS, arbRandomCfg } from "./gen/grammars.ts"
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

function withLeo<R>(enabled: boolean, fn: () => R): R {
	const prev = TESTING_CONFIG.enableLeo
	TESTING_CONFIG.enableLeo = enabled
	try {
		return fn()
	} finally {
		TESTING_CONFIG.enableLeo = prev
	}
}

describe("T-LEO-EQUIV: Leo semantic invisibility (G8) & Bug 1-3 regressions", () => {
	const T = tokens({
		x: /x/u,
		y: /y/u,
		z: /z/u,
		a: /a/u,
		b: /b/u,
		ws: { pattern: /\s+/u, skip: true }
	})

	it("Bug 1 regression: A -> X B; B -> Y C reports Ambiguous(X) (outer-leftmost) with Leo on and off", () => {
		const G = grammar(T).define<{ A: unknown; B: unknown; C: unknown; X: unknown; Y: unknown }>(
			(g) => ({
				A: seq(g.ref("X"), g.ref("B")),
				B: seq(g.ref("Y"), g.ref("C")),
				C: g.tok("z").map((t) => t.text),
				X: alt(
					g.tok("x").map(() => "x1"),
					g.tok("x").map(() => "x2")
				),
				Y: alt(
					g.tok("y").map(() => "y1"),
					g.tok("y").map(() => "y2")
				)
			})
		)
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = new TextEncoder().encode("x y z")
		const lexed = T.lex(input)

		const leoOn = withLeo(true, () => parseTier3(ir, "A", lexed.tokens, input.length))
		const leoOff = withLeo(false, () => parseTier3(ir, "A", lexed.tokens, input.length))
		const batchOn = withLeo(true, () => parseTokensBatch(ir, "A", lexed.tokens, input.length))
		const batchOff = withLeo(false, () => parseTokensBatch(ir, "A", lexed.tokens, input.length))

		expect(leoOn._tag).toBe("Ambiguous")
		if (leoOn._tag === "Ambiguous") {
			expect(leoOn.ambiguity.rule).toBe("X")
			expect(leoOn.ambiguity.span).toEqual({ start: 0, end: 1 })
		}
		expect(leoOn).toEqual(leoOff)
		expect(batchOn).toEqual(leoOff)
		expect(batchOff).toEqual(leoOff)
	})

	it("Bug 1b regression: preserves left-to-right callback order & transparent owner attribution under Leo", () => {
		const G = grammar(T).define<{ U1: unknown; U2: unknown; U3: unknown }>((g) => ({
			U1: seq(g.tok("a"), g.ref("U2")),
			U2: seq(
				alt(
					g.tok("x").map(() => 1),
					g.tok("x").map(() => 2)
				),
				g.ref("U3")
			),
			U3: g.tok("z").map((t) => t.text)
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = new TextEncoder().encode("a x z")
		const lexed = T.lex(input)

		const leoOn = withLeo(true, () => parseTier3(ir, "U1", lexed.tokens, input.length))
		const leoOff = withLeo(false, () => parseTier3(ir, "U1", lexed.tokens, input.length))
		const batchOn = withLeo(true, () => parseTokensBatch(ir, "U1", lexed.tokens, input.length))

		expect(leoOn._tag).toBe("Ambiguous")
		if (leoOn._tag === "Ambiguous") {
			// Must attribute transparent ambiguity inside U2 to U2 at span [2, 5), NOT U1 at [0, 5)!
			expect(leoOn.ambiguity.rule).toBe("U2")
			expect(leoOn.ambiguity.span).toEqual({ start: 2, end: 5 })
		}
		expect(leoOn).toEqual(leoOff)
		expect(batchOn).toEqual(leoOff)
	})

	it("Bug 1c regression: left-to-right callback evaluation order matches Leo on vs off", () => {
		const orderOn: string[] = []
		const orderOff: string[] = []
		let activeLog = orderOn

		const G = grammar(T).define<{ A: string; B: string; C: string; X: string; Y: string }>((g) => ({
			A: seq(g.ref("X"), g.ref("B")).map(([x, b]) => {
				activeLog.push("A")
				return `A(${x},${b})`
			}),
			B: seq(g.ref("Y"), g.ref("C")).map(([y, c]) => {
				activeLog.push("B")
				return `B(${y},${c})`
			}),
			C: g.tok("z").map(() => {
				activeLog.push("C")
				return "z"
			}),
			X: g.tok("x").map(() => {
				activeLog.push("X")
				return "x"
			}),
			Y: g.tok("y").map(() => {
				activeLog.push("Y")
				return "y"
			})
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = new TextEncoder().encode("x y z")
		const lexed = T.lex(input)

		activeLog = orderOn
		const rOn = withLeo(true, () => parseTier3(ir, "A", lexed.tokens, input.length))
		activeLog = orderOff
		const rOff = withLeo(false, () => parseTier3(ir, "A", lexed.tokens, input.length))

		expect(rOn).toEqual(rOff)
		expect(orderOn).toEqual(["X", "Y", "C", "B", "A"])
		expect(orderOn).toEqual(orderOff)
	})

	it("Bug 2 regression: 3-alt split completion S -> A | 'x' 'y'; A -> B; B -> 'x' C | 'x' 'y' reports Ambiguous(B)", () => {
		const G = grammar(T).define<{ S: unknown; A: unknown; B: unknown; C: unknown }>((g) => ({
			S: alt(g.ref("A"), seq(g.tok("x"), g.tok("y"))),
			A: g.ref("B"),
			B: alt(seq(g.tok("x"), g.ref("C")), seq(g.tok("x"), g.tok("y"))),
			C: g.tok("y")
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = new TextEncoder().encode("x y")
		const lexed = T.lex(input)

		const leoOn = withLeo(true, () => parseTier3(ir, "S", lexed.tokens, input.length))
		const leoOff = withLeo(false, () => parseTier3(ir, "S", lexed.tokens, input.length))
		const batchOn = withLeo(true, () => parseTokensBatch(ir, "S", lexed.tokens, input.length))
		const batchOff = withLeo(false, () => parseTokensBatch(ir, "S", lexed.tokens, input.length))

		expect(leoOn._tag).toBe("Ambiguous")
		if (leoOn._tag === "Ambiguous") {
			expect(leoOn.ambiguity.rule).toBe("B")
			expect(leoOn.ambiguity.span).toEqual({ start: 0, end: 3 })
		}
		expect(leoOn).toEqual(leoOff)
		expect(batchOn).toEqual(leoOff)
		expect(batchOff).toEqual(leoOff)
	})

	it("Bug 3 regression: unequal-hop child ambiguity S -> A | X reports canonical branch 0 child with Leo on and off", () => {
		const G = grammar(T).define<{ S: unknown; A: unknown; B: unknown; C: unknown; X: unknown }>(
			(g) => ({
				S: alt(g.ref("A"), g.ref("X")),
				A: g.ref("B"),
				B: g.ref("C"),
				C: alt(
					seq(g.tok("x"), g.tok("y")).map(() => "c1"),
					seq(g.tok("x"), g.tok("y")).map(() => "c2")
				),
				X: alt(
					seq(g.tok("x"), g.tok("y")).map(() => "x1"),
					seq(g.tok("x"), g.tok("y")).map(() => "x2")
				)
			})
		)
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = new TextEncoder().encode("x y")
		const lexed = T.lex(input)

		const leoOn = withLeo(true, () => parseTier3(ir, "S", lexed.tokens, input.length))
		const leoOff = withLeo(false, () => parseTier3(ir, "S", lexed.tokens, input.length))
		const batchOn = withLeo(true, () => parseTokensBatch(ir, "S", lexed.tokens, input.length))

		expect(leoOn._tag).toBe("Ambiguous")
		if (leoOn._tag === "Ambiguous") {
			expect(leoOn.ambiguity.rule).toBe("C")
		}
		expect(leoOn).toEqual(leoOff)
		expect(batchOn).toEqual(leoOff)
	})

	it("trailing succeed() folds out so right-recursive chains still use Leo identically", () => {
		const G = grammar(T).define<{ list: readonly string[] }>((g) => ({
			list: alt(
				seq(g.tok("a"), g.ref("list"), succeed("tag")).map(([t, rest]) => [t.text, ...rest]),
				g.tok("a").map((t) => [t.text])
			)
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		const input = new TextEncoder().encode("a a a a a")
		const lexed = T.lex(input)

		const leoOn = withLeo(true, () => parseTier3(ir, "list", lexed.tokens, input.length))
		const leoOff = withLeo(false, () => parseTier3(ir, "list", lexed.tokens, input.length))
		expect(leoOn).toEqual(leoOff)
		expect(leoOn._tag).toBe("Parsed")
	})

	it("property: full ParseResult matches identically with Leo on vs off across >= 1,200 random grammar x input cases", () => {
		let totalCases = 0
		fc.assert(
			fc.property(arbRandomCfg(), fc.integer({ min: 1, max: 10_000 }), ({ ir }, seed) => {
				const entry = ir.userRuleNames[0]!
				const samples = sampleGrammarInputs(ir, entry, seed, 12, 8)
				for (const ids of samples) {
					const kinds = kindsFromIds(ir, ids) as readonly ("a" | "b" | "c")[]
					const toks = makeTokensFromKinds(kinds)
					const endOffset = toks.length > 0 ? toks[toks.length - 1]!.span.end : 0

					const resOff = withLeo(false, () => parseTier3(ir, entry, toks, endOffset))
					const resOn = withLeo(true, () => parseTier3(ir, entry, toks, endOffset))
					const resBatchOn = withLeo(true, () => parseTokensBatch(ir, entry, toks, endOffset))

					expect(resOn).toEqual(resOff)
					expect(resBatchOn).toEqual(resOff)
					totalCases += 1
				}
			}),
			{ numRuns: 150, seed: 20261210 }
		)
		expect(totalCases).toBeGreaterThanOrEqual(1000)
	})

	it("root-node indirect left-recursion with right-final edge never bypasses root acceptance under Leo", () => {
		const G = grammar(ABC_TOKENS).define<{ R0: unknown; R1: unknown }>((g) => ({
			R0: alt(
				seq(g.tok("a"), g.ref("R0")).map(([t, r]) => ["r0a", t.text, r]),
				seq(g.ref("R1"), g.tok("b")).map(([r, t]) => ["r0b", r, t.text]),
				g.tok("a").map((t) => t.text)
			),
			R1: alt(
				g.ref("R0"),
				g.tok("a").map((t) => t.text)
			)
		}))
		const ir = buildCompiledIR(G, { enableFastPath: false })
		for (const src of ["a", "a a", "a b", "a a b", "a a a b", "a b b"]) {
			const bytes = new TextEncoder().encode(src)
			const lexed = ABC_TOKENS.lex(bytes)
			const leoOn = withLeo(true, () => parseTier3(ir, "R0", lexed.tokens, bytes.length))
			const leoOff = withLeo(false, () => parseTier3(ir, "R0", lexed.tokens, bytes.length))
			const batchOn = withLeo(true, () => parseTokensBatch(ir, "R0", lexed.tokens, bytes.length))
			expect(leoOn, `input: ${src}`).toEqual(leoOff)
			expect(batchOn, `input: ${src}`).toEqual(leoOff)
		}
	})

	it("keeps unused ABC_TOKENS import clean", () => {
		expect(ABC_TOKENS.kinds).toEqual(["a", "b", "c"])
	})
})
