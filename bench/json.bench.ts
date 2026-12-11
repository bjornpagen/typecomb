import { describe, test } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { parseTokensBatch } from "../src/engine/batch-gll.ts"
import { parseTokensFast } from "../src/engine/fast.ts"
import { createGllState } from "../src/engine/state.ts"
import { createZipperState } from "../src/engine/zipper.ts"
import { grammar } from "../src/grammar.ts"
import { decodeJsonTrusted, type HadalResponseLike } from "../src/hadal/index.ts"
import { json } from "../src/json.ts"
import { alt, between, sepBy, seq } from "../src/parser.ts"
import { tokens } from "../src/tokens.ts"

const ENCODER = new TextEncoder()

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

interface JsonRules {
	value: JsonVal
	object: { readonly [k: string]: JsonVal }
	array: readonly JsonVal[]
	pair: readonly [string, JsonVal]
}

const jsonGrammar = grammar(JSON_TOKENS).define<JsonRules>((b) => ({
	value: alt(
		b.ref("object"),
		b.ref("array"),
		b.tok("Str").map((t): JsonVal => JSON.parse(t.text) as string),
		b.tok("Num").map((t): JsonVal => Number(t.text)),
		b.tok("True").map((): JsonVal => true),
		b.tok("False").map((): JsonVal => false),
		b.tok("Null").map((): JsonVal => null)
	),
	object: between(
		b.tok("LBrace"),
		sepBy(b.ref("pair"), b.tok("Comma")).map((entries) => {
			const obj: Record<string, JsonVal> = {}
			for (const [k, v] of entries) {
				obj[k] = v
			}
			return obj
		}),
		b.tok("RBrace")
	),
	pair: seq(b.tok("Str"), b.tok("Colon"), b.ref("value")).map(
		([k, , v]) => [JSON.parse(k.text) as string, v] as const
	),
	array: between(b.tok("LBracket"), sepBy(b.ref("value"), b.tok("Comma")), b.tok("RBracket"))
}))

const jsonIr = buildCompiledIR(jsonGrammar)
if (jsonIr.fast.entryTier.get("value") !== "LL1_CLEAN") {
	throw new Error(
		`Expected JSON entry tier LL1_CLEAN, got ${String(jsonIr.fast.entryTier.get("value"))}`
	)
}

const PayloadSchema = json.object({
	version: json.integer(),
	items: json.array(
		json.object({
			id: json.integer(),
			name: json.string(),
			active: json.boolean(),
			score: json.number(),
			tags: json.array(json.string()),
			note: json.union(json.null(), json.string())
		})
	)
})

// Medium (~15 KB) structured JSON payload
const mediumJsonText = JSON.stringify({
	version: 2,
	items: Array.from({ length: 120 }, (_, i) => ({
		id: i,
		name: `item_${i}`,
		active: i % 2 === 0,
		score: Number((i * 1.375).toFixed(3)),
		tags: [`alpha_${i % 7}`, `beta_${i % 5}`],
		note: i % 4 === 0 ? null : `note_${i}`
	}))
})

const mediumJsonBytes = ENCODER.encode(mediumJsonText)
const mediumJsonTokens = JSON_TOKENS.lex(mediumJsonBytes).tokens
const mediumHadalResponse: HadalResponseLike = {
	status: "completed",
	output: [{ type: "message", content: [{ type: "output_text", text: mediumJsonText }] }]
}

describe("JSON (~15 KB payload) execution tiers", () => {
	test("End-to-end tiers (Tier 0B JSON.parse vs Tier 1 LL1 vs Tier 2 Arena GLL vs Tier 3 Streaming GLL)", async ({
		bench
	}) => {
		await bench.compare(
			bench("Tier 0B: native JSON.parse bypass (decodeJsonTrusted)", () => {
				decodeJsonTrusted(PayloadSchema, mediumHadalResponse)
			}),
			bench("Tier 1: LL1_CLEAN batch (lex + parseTokensFast)", () => {
				const lexed = JSON_TOKENS.lex(mediumJsonBytes)
				parseTokensFast<(typeof JSON_TOKENS.kinds)[number], JsonVal>(
					jsonIr,
					"value",
					lexed.tokens,
					mediumJsonBytes.length
				)
			}),
			bench("Tier 2: Batch Arena GLL (lex + parseTokensBatch)", () => {
				const lexed = JSON_TOKENS.lex(mediumJsonBytes)
				parseTokensBatch<(typeof JSON_TOKENS.kinds)[number], JsonVal>(
					jsonIr,
					"value",
					lexed.tokens,
					mediumJsonBytes.length
				)
			}),
			bench("Tier 3: Persistent Streaming GLL (lex + createGllState)", () => {
				const lexed = JSON_TOKENS.lex(mediumJsonBytes)
				let st = createGllState<(typeof JSON_TOKENS.kinds)[number], JsonVal>(jsonIr, "value", true)
				for (let i = 0; i < lexed.tokens.length; i += 1) {
					st = st.feed(lexed.tokens[i]!)
				}
				st.finish(mediumJsonBytes.length)
			})
		)
	})

	test("Parse-only tiers (pre-lexed tokens)", async ({ bench }) => {
		await bench.compare(
			bench("Tier 1: LL1_CLEAN batch (parseTokensFast)", () => {
				parseTokensFast<(typeof JSON_TOKENS.kinds)[number], JsonVal>(
					jsonIr,
					"value",
					mediumJsonTokens,
					mediumJsonBytes.length
				)
			}),
			bench("Tier 1: LL1_CLEAN Zippy streaming (createZipperState)", () => {
				let st = createZipperState<(typeof JSON_TOKENS.kinds)[number], JsonVal>(jsonIr, "value")
				for (let i = 0; i < mediumJsonTokens.length; i += 1) {
					st = st.feed(mediumJsonTokens[i]!)
				}
				st.finish(mediumJsonBytes.length)
			}),
			bench("Tier 2: Batch Arena GLL (parseTokensBatch)", () => {
				parseTokensBatch<(typeof JSON_TOKENS.kinds)[number], JsonVal>(
					jsonIr,
					"value",
					mediumJsonTokens,
					mediumJsonBytes.length
				)
			}),
			bench("Tier 3: Persistent Streaming GLL (createGllState)", () => {
				let st = createGllState<(typeof JSON_TOKENS.kinds)[number], JsonVal>(jsonIr, "value", true)
				for (let i = 0; i < mediumJsonTokens.length; i += 1) {
					st = st.feed(mediumJsonTokens[i]!)
				}
				st.finish(mediumJsonBytes.length)
			})
		)
	})
})
