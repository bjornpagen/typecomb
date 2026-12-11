import { execFileSync } from "node:child_process"
import { describe, test } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { parseTokensBatch } from "../src/engine/batch-gll.ts"
import { parseTokensFast } from "../src/engine/fast.ts"
import { createGllState } from "../src/engine/state.ts"
import { evalTape } from "../src/eval/tape.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { emitLark } from "../src/lark/emit.ts"
import { alt, between, opt, sepBy, seq } from "../src/parser.ts"
import { tokens } from "../src/tokens.ts"
import {
	decodeHdt1Base64,
	isHadalOracleAvailable,
	resolveHadalOracleBin
} from "../test/reference/hadal-oracle.ts"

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

const larkRes = emitLark<(typeof CALC_TOKENS.kinds)[number], ExprAst>(calcIr, "expr", {
	dialect: "hadal"
})
if (larkRes._tag !== "Ok") {
	throw new Error("Failed to emit Lark grammar for Calc tier benchmark")
}
const calcArtifact = larkRes.artifact

// Medium LLM-scale Calc expression (~300 tokens)
const payloadText = Array.from(
	{ length: 20 },
	(_, i) => `(${i + 1} + -${(i % 7) + 2} * fn(${i}, x + ${i % 5}!) ^ 2 ^ 3)`
).join(" + ")
const payloadBytes = ENCODER.encode(payloadText)
const payloadTokens = CALC_TOKENS.lex(payloadBytes).tokens

/** Obtains the genuine post-order HDT1 Derivation Tape from `hadal` when available. */
function loadRealHdt1Events(): Uint32Array | null {
	if (!isHadalOracleAvailable()) return null
	const req = `${JSON.stringify({ lark: calcArtifact.grammar, inputs: [payloadText], tape: true })}\n`
	const stdout = execFileSync(resolveHadalOracleBin(), [], {
		input: req,
		encoding: "utf8",
		maxBuffer: 16 * 1024 * 1024
	})
	const resp = JSON.parse(stdout.trim()) as {
		readonly compiled: boolean
		readonly results?: readonly { readonly accepted: boolean; readonly tapeBase64?: string }[]
	}
	const b64 = resp.compiled ? resp.results?.[0]?.tapeBase64 : undefined
	if (b64 === undefined) return null
	const decoded = decodeHdt1Base64(b64)
	if (!decoded.unambiguous) return null
	return decoded.events
}

const tapeEvents = loadRealHdt1Events()

describe("All Execution Tiers (Tier 0C evalTape vs Tier 1 PRATT_CLEAN vs Tier 2 Arena GLL vs Tier 3 Streaming GLL)", () => {
	test("End-to-end UTF-8 bytes (~300 tokens)", async ({ bench }) => {
		const regs = [
			...(tapeEvents !== null
				? [
						bench("Tier 0C: evalTape() [zero-lex, zero-parse HDT1 Derivation Tape]", () => {
							evalTape<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
								calcIr,
								"expr",
								payloadBytes,
								tapeEvents,
								calcArtifact.tapeMap
							)
						})
					]
				: []),
			bench("Tier 1: PRATT_CLEAN (lex + parseTokensFast)", () => {
				const lexed = CALC_TOKENS.lex(payloadBytes)
				parseTokensFast<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					lexed.tokens,
					payloadBytes.length
				)
			}),
			bench("Tier 2: Batch Arena GLL (lex + parseTokensBatch)", () => {
				const lexed = CALC_TOKENS.lex(payloadBytes)
				parseTokensBatch<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					lexed.tokens,
					payloadBytes.length
				)
			}),
			bench("Tier 3: Persistent Streaming GLL (lex + createGllState)", () => {
				const lexed = CALC_TOKENS.lex(payloadBytes)
				let st = createGllState<(typeof CALC_TOKENS.kinds)[number], ExprAst>(calcIr, "expr", true)
				for (let i = 0; i < lexed.tokens.length; i += 1) {
					st = st.feed(lexed.tokens[i]!)
				}
				st.finish(payloadBytes.length)
			})
		]
		await bench.compare(...regs)
	})

	test("Pre-lexed parse-only (~300 tokens)", async ({ bench }) => {
		const regs = [
			...(tapeEvents !== null
				? [
						bench("Tier 0C: evalTape() [HDT1 Derivation Tape]", () => {
							evalTape<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
								calcIr,
								"expr",
								payloadBytes,
								tapeEvents,
								calcArtifact.tapeMap
							)
						})
					]
				: []),
			bench("Tier 1: PRATT_CLEAN (parseTokensFast)", () => {
				parseTokensFast<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					payloadTokens,
					payloadBytes.length
				)
			}),
			bench("Tier 2: Batch Arena GLL (parseTokensBatch)", () => {
				parseTokensBatch<(typeof CALC_TOKENS.kinds)[number], ExprAst>(
					calcIr,
					"expr",
					payloadTokens,
					payloadBytes.length
				)
			}),
			bench("Tier 3: Persistent Streaming GLL (createGllState)", () => {
				let st = createGllState<(typeof CALC_TOKENS.kinds)[number], ExprAst>(calcIr, "expr", true)
				for (let i = 0; i < payloadTokens.length; i += 1) {
					st = st.feed(payloadTokens[i]!)
				}
				st.finish(payloadBytes.length)
			})
		]
		await bench.compare(...regs)
	})
})
