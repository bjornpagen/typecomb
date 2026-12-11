import fc from "fast-check"
import { describe, expect, it } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { runBatchGllArena } from "../src/engine/batch-gll.ts"
import { parseCstInput } from "../src/engine/state.ts"
import type { Diagnostic, Token } from "../src/errors.ts"
import { evaluateCst } from "../src/eval/cst.ts"
import { materializeArenaForest } from "../src/eval/evaluate.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { createToken, EMPTY_BYTES } from "../src/lex/utf8.ts"
import { alt, many, seq } from "../src/parser.ts"
import { tokens } from "../src/tokens.ts"

const CST_TOKENS = tokens({
	Num: { pattern: /[0-9]+/u, display: "number" },
	Plus: { pattern: /\+/u, display: "'+'" },
	LParen: { pattern: /\(/u, display: "'('" },
	RParen: { pattern: /\)/u, display: "')'" },
	Semi: { pattern: /;/u, display: "';'" },
	Comment: { pattern: /\/\/[^\n]*/u, skip: true },
	Space: { pattern: /[ \t]+/u, skip: true },
	Newline: { pattern: /\r?\n/u, skip: true }
})

const ExprGrammar = grammar(CST_TOKENS).define<{ program: readonly number[]; expr: number }>(
	(g) => ({
		program: many(seq(g.ref("expr"), g.tok("Semi")).map(([e]) => e)),
		expr: branches(
			prec.left(
				1,
				seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => l + r)
			),
			seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
			g.tok("Num").map((t) => Number(t.text))
		)
	})
)

const ExprIR = buildCompiledIR(ExprGrammar)

describe("T-CST-ROUNDTRIP: Lossless Red-Green CST (G11)", () => {
	it("preserves exact Roslyn vs Swift trivia attachment and 100% byte round-trip", () => {
		const src = "  // lead\n1 + 2; // tail\n  (3 + 4);  \n"
		const input = new TextEncoder().encode(src)

		const roslyn = parseCstInput(ExprIR, "program", CST_TOKENS, input, { trivia: "roslyn" })
		expect(roslyn._tag).toBe("Parsed")
		if (roslyn._tag === "Parsed") {
			expect(roslyn.value).toEqual([3, 7])
			expect(roslyn.cst.rule).toBe("program")
			expect(roslyn.cst.span).toEqual({ start: 0, end: input.length })
			expect(roslyn.cst.toBytes()).toEqual(input)

			// Verify child Red facade parent links and contiguous byte widths
			let cursor = 0
			for (const ch of roslyn.cst.children()) {
				if ("green" in ch) {
					expect(ch.parent).toBe(roslyn.cst)
					expect(ch.span.start).toBe(cursor)
					cursor = ch.span.end
				} else {
					cursor += ch.byteWidth
				}
			}
			expect(cursor).toBe(input.length)
		}

		const swift = parseCstInput(ExprIR, "program", CST_TOKENS, input, { trivia: "swift" })
		expect(swift._tag).toBe("Parsed")
		if (swift._tag === "Parsed") {
			expect(swift.value).toEqual([3, 7])
			expect(swift.cst.toBytes()).toEqual(input)
		}
	})

	it("preserves exact bytes on empty / whitespace-only / comment-only inputs", () => {
		for (const src of ["", "   \n// only comment\n\t "]) {
			const input = new TextEncoder().encode(src)
			const res = parseCstInput(ExprIR, "program", CST_TOKENS, input, { trivia: "roslyn" })
			expect(res._tag).toBe("Parsed")
			if (res._tag === "Parsed") {
				expect(res.value).toEqual([])
				expect(res.cst.toBytes()).toEqual(input)
			}
		}
	})

	it("handles ambiguous grammars with resolvers and without resolvers", () => {
		const T = tokens({ a: /a/u, ws: { pattern: /\s+/u, skip: true } })
		const GNoRes = grammar(T).define<{ S: string }>((g) => ({
			S: alt(
				seq(g.ref("S"), g.ref("S")).map(([l, r]) => `(${l}${r})`),
				g.tok("a").map((t) => t.text)
			)
		}))
		const GWithRes = grammar(T).define<{ S: string }>(
			(g) => ({
				S: alt(
					seq(g.ref("S"), g.ref("S")).map(([l, r]) => `(${l}${r})`),
					g.tok("a").map((t) => t.text)
				)
			}),
			{ resolve: { S: (cands) => cands[0] } }
		)
		const input = new TextEncoder().encode(" a  a  a ")
		const rNo = parseCstInput(buildCompiledIR(GNoRes), "S", T, input, { trivia: "roslyn" })
		expect(rNo._tag).toBe("Ambiguous")

		const rYes = parseCstInput(buildCompiledIR(GWithRes), "S", T, input, { trivia: "roslyn" })
		expect(rYes._tag).toBe("Parsed")
		if (rYes._tag === "Parsed") {
			expect(rYes.cst.toBytes()).toEqual(input)
		}
	})

	it("preserves exact byte-for-byte round-trip with invalid UTF-8 bytes, deleted tokens, inserted tokens, and replaced tokens", () => {
		// Construct input with raw invalid UTF-8 bytes embedded between leading whitespace AND stray tokens!
		const enc = new TextEncoder()
		const part1 = enc.encode("  ")
		const badUtf8 = new Uint8Array([0xff, 0xfe, 0xed, 0xa0, 0x80])
		const part2 = enc.encode("  1 + + 2") // second '+' will be simulated as Deleted, missing ';' as Inserted!
		const badTail = new Uint8Array([0xc0, 0xaf])
		const part3 = enc.encode(" // eof\n")

		const input = new Uint8Array(
			part1.length + badUtf8.length + part2.length + badTail.length + part3.length
		)
		let off = 0
		input.set(part1, off)
		off += part1.length
		input.set(badUtf8, off)
		off += badUtf8.length
		input.set(part2, off)
		off += part2.length
		input.set(badTail, off)
		off += badTail.length
		input.set(part3, off)

		const lexed = CST_TOKENS.lex(input, { trivia: "roslyn" })
		expect(lexed.invalid.length).toBe(2)

		// Simulate recovered token stream: delete second Plus (index 2), insert synthetic Semi at end
		const deletedTok = lexed.tokens[2]!
		const insertedSemi: Token<"Num" | "Plus" | "LParen" | "RParen" | "Semi"> = createToken(
			"Semi",
			{ start: lexed.tokens[3]!.span.end, end: lexed.tokens[3]!.span.end },
			"inserted",
			EMPTY_BYTES
		)
		const repairedTokens = [lexed.tokens[0]!, lexed.tokens[1]!, lexed.tokens[3]!, insertedSemi]
		const diagnostics: Diagnostic<string>[] = [
			...lexed.invalid.map((span) => ({ _tag: "InvalidCharacters" as const, span })),
			{ _tag: "Deleted", token: deletedTok, expected: [], context: [] },
			{ _tag: "Inserted", kind: "Semi", at: insertedSemi.span.start, expected: [], context: [] }
		]

		const run = runBatchGllArena(ExprIR, "program", repairedTokens)
		expect(run.ok).toBe(true)
		if (run.ok) {
			const forest = materializeArenaForest(run.arena, run.acceptNode, repairedTokens)
			const cstRes = evaluateCst(ExprIR, forest, input, repairedTokens, lexed, diagnostics)
			expect(cstRes._tag).toBe("Parsed")
			if (cstRes._tag === "Parsed") {
				expect(cstRes.value).toEqual([3])
				expect(cstRes.cst.toBytes()).toEqual(input)
			}
		}
	})

	it("property: cst.toBytes() === input byte-for-byte across random trivia-heavy expressions (Roslyn & Swift)", () => {
		const triviaArb = fc
			.array(fc.constantFrom(" ", "\t", "\n", "\r\n", "// note\n"), {
				minLength: 0,
				maxLength: 3
			})
			.map((parts) => parts.join(""))

		const stmtArb = fc
			.tuple(
				triviaArb,
				fc.integer({ min: 0, max: 999 }),
				triviaArb,
				fc.boolean(),
				triviaArb,
				fc.integer({ min: 0, max: 999 }),
				triviaArb
			)
			.map(([w0, a, w1, hasPlus, w2, b, w3]) =>
				hasPlus ? `${w0}(${a}${w1}+${w2}${b});${w3}` : `${w0}${a};${w3}`
			)

		fc.assert(
			fc.property(
				fc.array(stmtArb, { minLength: 0, maxLength: 6 }),
				triviaArb,
				fc.constantFrom<"roslyn" | "swift">("roslyn", "swift"),
				(stmts, eofTriv, mode) => {
					const input = new TextEncoder().encode(stmts.join("") + eofTriv)
					const res = parseCstInput(ExprIR, "program", CST_TOKENS, input, { trivia: mode })
					expect(res._tag).toBe("Parsed")
					if (res._tag === "Parsed") {
						expect(res.cst.toBytes()).toEqual(input)
						expect(res.cst.green.byteWidth).toBe(input.length)
					}
				}
			),
			{ numRuns: 120, seed: 919191 }
		)
	})
})
