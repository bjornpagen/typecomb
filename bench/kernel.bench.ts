import { describe, test } from "vitest"
import { decodeJsonTrusted, type HadalResponseLike } from "../src/hadal/index.ts"
import {
	alt,
	between,
	branches,
	compile,
	grammar,
	json,
	prec,
	sepBy,
	seq,
	tokens
} from "../src/index.ts"

const JSON_TOKENS = tokens({
	LBrace: /\{/u,
	RBrace: /\}/u,
	LBracket: /\[/u,
	RBracket: /\]/u,
	Colon: /:/u,
	Comma: /,/u,
	True: /true/u,
	False: /false/u,
	Null: /null/u,
	// oxlint-disable-next-line no-control-regex
	Str: /"(?:[^"\\\x00-\x1f]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*"/u,
	Num: /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/u,
	Space: { pattern: /[ \t\r\n]+/u, skip: true }
})

type JsonVal =
	| null
	| boolean
	| number
	| string
	| readonly JsonVal[]
	| { readonly [k: string]: JsonVal }

const JsonGrammar = grammar(JSON_TOKENS).define<{
	value: JsonVal
	object: { readonly [k: string]: JsonVal }
	array: readonly JsonVal[]
	pair: readonly [string, JsonVal]
}>((g) => ({
	value: alt(
		g.ref("object"),
		g.ref("array"),
		g.tok("Str").map((t): JsonVal => JSON.parse(t.text) as string),
		g.tok("Num").map((t): JsonVal => Number(t.text)),
		g.tok("True").map((): JsonVal => true),
		g.tok("False").map((): JsonVal => false),
		g.tok("Null").map((): JsonVal => null)
	),
	object: between(
		g.tok("LBrace"),
		sepBy(g.ref("pair"), g.tok("Comma")).map((entries) => {
			const obj: Record<string, JsonVal> = {}
			for (const [k, v] of entries) obj[k] = v
			return obj
		}),
		g.tok("RBrace")
	),
	pair: seq(g.tok("Str"), g.tok("Colon"), g.ref("value")).map(
		([k, , v]) => [JSON.parse(k.text) as string, v] as const
	),
	array: between(g.tok("LBracket"), sepBy(g.ref("value"), g.tok("Comma")), g.tok("RBracket"))
}))

const Json = compile(JsonGrammar, "value")
const PayloadSchema = json.object({
	version: json.integer(),
	items: json.array(
		json.object({ id: json.integer(), name: json.string(), active: json.boolean() })
	)
})

const payloadText = JSON.stringify({
	version: 2,
	items: Array.from({ length: 20 }, (_, i) => ({ id: i, name: `item_${i}`, active: i % 2 === 0 }))
})
const payloadBytes = new TextEncoder().encode(payloadText)
const hdt1Res = Json.parseToHdt1(payloadBytes)
if (hdt1Res._tag !== "Parsed") throw new Error("Failed to pre-encode HDT1 benchmark fixture")
const payloadHdt1 = hdt1Res.value
const hadalResp: HadalResponseLike = {
	status: "completed",
	output: [{ type: "message", content: [{ type: "output_text", text: payloadText }] }]
}

const ExprTokens = tokens({
	Num: /[0-9]+/u,
	Plus: /\+/u,
	Star: /\*/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Space: { pattern: /\s+/u, skip: true }
})
const Expr = compile(
	grammar(ExprTokens).define<{ e: number }>((g) => ({
		e: branches(
			prec.left(
				1,
				seq(g.ref("e"), g.tok("Plus"), g.ref("e")).map(([a, , b]) => a + b)
			),
			prec.left(
				2,
				seq(g.ref("e"), g.tok("Star"), g.ref("e")).map(([a, , b]) => a * b)
			),
			between(g.tok("LParen"), g.ref("e"), g.tok("RParen")),
			g.tok("Num").map((t) => Number(t.text))
		)
	})),
	"e"
)
const exprBytes = new TextEncoder().encode("1 + 2 * (3 + 4 * 5) + 6 * 7 + (8 + 9) * 10")

describe("Typecomb Idris Wasm64 kernel throughput", () => {
	test("JSON & Expr Wasm64 kernel vs zero-parse HDT1 evalTape", async ({ bench }) => {
		await bench.compare(
			bench("Tier 0B: native JSON.parse bypass (decodeJsonTrusted)", () => {
				decodeJsonTrusted(PayloadSchema, hadalResp)
			}),
			bench("Tier 0C: zero-parse HDT1 V8 evalTape (JSON ~1 KB)", () => {
				Json.evalTape(payloadHdt1)
			}),
			bench("End-to-end: TS -> Kernel.idr.wasm lexTokens (JSON ~1 KB)", () => {
				Json.lex(payloadBytes)
			}),
			bench("End-to-end: TS -> Kernel.idr.wasm parseToHdt1 + evalTape (JSON ~1 KB)", () => {
				Json.parse(payloadBytes)
			}),
			bench("End-to-end: TS -> Kernel.idr.wasm Precedence Expr parse", () => {
				Expr.parse(exprBytes)
			})
		)
	})
})
