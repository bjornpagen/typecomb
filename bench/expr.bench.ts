import { describe, test } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { parseTokensBatch } from "../src/engine/batch-gll.ts"
import { parseTokensFast } from "../src/engine/fast.ts"
import { createGllState } from "../src/engine/state.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { TESTING_CONFIG } from "../src/internal/testing.ts"
import { alt, between, opt, sepBy, seq } from "../src/parser.ts"
import { tokens } from "../src/tokens.ts"

const ENCODER = new TextEncoder()

const CALC_TOKENS = tokens({
	Num: /[0-9]+/u,
	Ident: /[a-z]+/u,
	Plus: /\+/u,
	Minus: /-/u,
	Star: /\*/u,
	Slash: /\//u,
	Caret: /\^/u,
	Bang: /!/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Comma: /,/u,
	Space: { pattern: /[ \t\r\n]+/u, skip: true }
})

type ExprAst =
	| { readonly tag: "num"; readonly v: number }
	| { readonly tag: "var"; readonly name: string }
	| { readonly tag: "pre"; readonly op: "-"; readonly arg: ExprAst }
	| { readonly tag: "post"; readonly op: "!"; readonly arg: ExprAst }
	| { readonly tag: "bin"; readonly op: string; readonly l: ExprAst; readonly r: ExprAst }
	| { readonly tag: "call"; readonly fn: string; readonly args: readonly ExprAst[] }

interface CalcRules {
	expr: ExprAst
	args: readonly ExprAst[]
}

const calcGrammar = grammar(CALC_TOKENS).define<CalcRules>((b) => ({
	expr: branches(
		prec.left(
			1,
			seq(b.ref("expr"), alt(b.tok("Plus"), b.tok("Minus")), b.ref("expr")).map(
				([l, op, r]): ExprAst => ({ tag: "bin", op: op.text, l, r })
			)
		),
		prec.left(
			2,
			seq(b.ref("expr"), alt(b.tok("Star"), b.tok("Slash")), b.ref("expr")).map(
				([l, op, r]): ExprAst => ({ tag: "bin", op: op.text, l, r })
			)
		),
		prec.right(
			3,
			seq(b.tok("Minus"), b.ref("expr")).map(([, arg]): ExprAst => ({ tag: "pre", op: "-", arg }))
		),
		prec.right(
			4,
			seq(b.ref("expr"), b.tok("Caret"), b.ref("expr")).map(([l, , r]): ExprAst => ({
				tag: "bin",
				op: "^",
				l,
				r
			}))
		),
		prec.left(
			5,
			seq(b.ref("expr"), b.tok("Bang")).map(([arg]): ExprAst => ({ tag: "post", op: "!", arg }))
		),
		seq(b.tok("Ident"), opt(between(b.tok("LParen"), b.ref("args"), b.tok("RParen")))).map(
			([id, maybeArgs]): ExprAst =>
				maybeArgs === null
					? { tag: "var", name: id.text }
					: { tag: "call", fn: id.text, args: maybeArgs }
		),
		seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
		b.tok("Num").map((t): ExprAst => ({ tag: "num", v: Number(t.text) }))
	),
	args: sepBy(b.ref("expr"), b.tok("Comma"))
}))

const calcIr = buildCompiledIR(calcGrammar)
if (calcIr.fast.entryTier.get("expr") !== "PRATT_CLEAN") {
	throw new Error(
		`Expected Calc entry tier PRATT_CLEAN, got ${String(calcIr.fast.entryTier.get("expr"))}`
	)
}

// 1. Long mixed-precedence Calc expression (~900 tokens)
const longExprText = Array.from(
	{ length: 60 },
	(_, i) => `(${i + 1} + -${(i % 7) + 2} * f(${i}, x + ${i % 5}!) ^ 2 ^ 3)`
).join(" + ")
const longExprBytes = ENCODER.encode(longExprText)
const longExprTokens = CALC_TOKENS.lex(longExprBytes).tokens

// 2. Right-recursive `^` chain (200 right-associative exponentiations -> exercises Leo optimization!)
const rightRecText = Array.from({ length: 201 }, (_, i) => String((i % 9) + 1)).join(" ^ ")
const rightRecBytes = ENCODER.encode(rightRecText)
const rightRecTokens = CALC_TOKENS.lex(rightRecBytes).tokens

function parseTier3(
	toks: typeof longExprTokens,
	endOffset: number
): ReturnType<typeof parseTokensFast<(typeof CALC_TOKENS.kinds)[number], ExprAst>> {
	let st = createGllState<(typeof CALC_TOKENS.kinds)[number], ExprAst>(calcIr, "expr", true)
	for (let i = 0; i < toks.length; i += 1) {
		st = st.feed(toks[i]!)
	}
	return st.finish(endOffset)
}

describe("Calc expression benchmarks", () => {
	test("Long Calc expression (~900 tokens) — Tier 1 PRATT_CLEAN vs Tier 2 Arena GLL vs Tier 3 Streaming GLL", async ({
		bench
	}) => {
		await bench.compare(
			bench("Tier 1: PRATT_CLEAN (parseTokensFast)", () => {
				parseTokensFast<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					longExprTokens,
					longExprBytes.length
				)
			}),
			bench("Tier 2: Batch Arena GLL (parseTokensBatch)", () => {
				parseTokensBatch<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					longExprTokens,
					longExprBytes.length
				)
			}),
			bench("Tier 3: Persistent Streaming GLL (createGllState)", () => {
				parseTier3(longExprTokens, longExprBytes.length)
			})
		)
	})

	test("Right-recursive `^` chain (200 ops) — Tier 1 Pratt vs Tier 2/3 GLL (Leo ON vs OFF)", async ({
		bench
	}) => {
		await bench.compare(
			bench("Tier 1: PRATT_CLEAN (parseTokensFast)", () => {
				parseTokensFast<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					rightRecTokens,
					rightRecBytes.length
				)
			}),
			bench("Tier 2: Batch Arena GLL [Leo ON]", () => {
				TESTING_CONFIG.enableLeo = true
				parseTokensBatch<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					rightRecTokens,
					rightRecBytes.length
				)
			}),
			bench("Tier 2: Batch Arena GLL [Leo OFF]", () => {
				const prev = TESTING_CONFIG.enableLeo
				TESTING_CONFIG.enableLeo = false
				try {
					parseTokensBatch<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
						calcIr,
						"expr",
						rightRecTokens,
						rightRecBytes.length
					)
				} finally {
					TESTING_CONFIG.enableLeo = prev
				}
			}),
			bench("Tier 3: Persistent Streaming GLL [Leo ON]", () => {
				TESTING_CONFIG.enableLeo = true
				parseTier3(rightRecTokens, rightRecBytes.length)
			}),
			bench("Tier 3: Persistent Streaming GLL [Leo OFF]", () => {
				const prev = TESTING_CONFIG.enableLeo
				TESTING_CONFIG.enableLeo = false
				try {
					parseTier3(rightRecTokens, rightRecBytes.length)
				} finally {
					TESTING_CONFIG.enableLeo = prev
				}
			})
		)
	})
})
