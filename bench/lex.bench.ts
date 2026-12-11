import { describe, test } from "vitest"
import { tokens } from "../src/tokens.ts"
import { type JsOracleTokenSpec, jsRegexLex } from "../test/reference/js-regex-lexer.ts"

const ENCODER = new TextEncoder()

// ---- 1. 100 KB Identifier / Operator Stream ----

const IDENT_OP_REPS_FREE = tokens({
	Ident: /[a-zA-Z_][a-zA-Z0-9_]*/u,
	Num: /[0-9]+/u,
	Plus: /\+/u,
	Minus: /-/u,
	Star: /\*/u,
	Slash: /\//u,
	Eq: /=/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Semi: /;/u,
	Comma: /,/u,
	Space: { pattern: /[ \t\r\n]+/u, skip: true }
})

// Identical tokens on the stream PLUS a multi-byte cyclic non-accepting pattern (`Str`),
// which disables the acyclic `repsFree` fast path and forces Reps' failure-memo lexer loop.
const IDENT_OP_REPS_MEMO = tokens({
	Ident: /[a-zA-Z_][a-zA-Z0-9_]*/u,
	Num: /[0-9]+/u,
	Str: /"(?:[^"\\]|\\.)*"/u,
	Plus: /\+/u,
	Minus: /-/u,
	Star: /\*/u,
	Slash: /\//u,
	Eq: /=/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Semi: /;/u,
	Comma: /,/u,
	Space: { pattern: /[ \t\r\n]+/u, skip: true }
})

const IDENT_OP_JS_SPECS: readonly JsOracleTokenSpec[] = [
	{ name: "Ident", pattern: /[a-zA-Z_][a-zA-Z0-9_]*/u },
	{ name: "Num", pattern: /[0-9]+/u },
	{ name: "Plus", pattern: /\+/u },
	{ name: "Minus", pattern: /-/u },
	{ name: "Star", pattern: /\*/u },
	{ name: "Slash", pattern: /\//u },
	{ name: "Eq", pattern: /=/u },
	{ name: "LParen", pattern: /\(/u },
	{ name: "RParen", pattern: /\)/u },
	{ name: "Semi", pattern: /;/u },
	{ name: "Comma", pattern: /,/u },
	{ name: "Space", pattern: /[ \t\r\n]+/u, skip: true }
]

function buildIdentOpStream(targetBytes: number): string {
	const parts: string[] = []
	let len = 0
	let i = 0
	while (len < targetBytes) {
		const line = `val_${i} = (alpha_${i % 17} + ${i * 3}) * beta_${i % 13} - gamma_${i % 7} / ${1 + (i % 9)};\n`
		parts.push(line)
		len += line.length
		i += 1
	}
	return parts.join("")
}

const identStreamText = buildIdentOpStream(100_000)
const identStreamBytes = ENCODER.encode(identStreamText)

// Prepare a local mid-file byte edit for incremental `relex()` vs full `lex()`.
const editPos = Math.floor(identStreamText.length / 2)
const editedIdentText =
	identStreamText.slice(0, editPos) + "delta_99 + " + identStreamText.slice(editPos)
const editedIdentBytes = ENCODER.encode(editedIdentText)
const initialIdentLex = IDENT_OP_REPS_FREE.lex(identStreamBytes)
const identEdit = {
	startByte: editPos,
	oldEndByte: editPos,
	newEndByte: editPos + "delta_99 + ".length
} as const

// ---- 2. 100 KB JSON Stream ----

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

const JSON_JS_SPECS: readonly JsOracleTokenSpec[] = [
	{ name: "LBrace", pattern: /\{/u },
	{ name: "RBrace", pattern: /\}/u },
	{ name: "LBracket", pattern: /\[/u },
	{ name: "RBracket", pattern: /\]/u },
	{ name: "Colon", pattern: /:/u },
	{ name: "Comma", pattern: /,/u },
	{ name: "True", pattern: /true/u },
	{ name: "False", pattern: /false/u },
	{ name: "Null", pattern: /null/u },
	// oxlint-disable-next-line no-control-regex
	{ name: "Str", pattern: /"(?:[^"\\\x00-\x1f]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*"/u },
	{ name: "Num", pattern: /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/u },
	{ name: "Space", pattern: /[ \t\r\n]+/u, skip: true }
]

function buildJsonStream(targetBytes: number): string {
	const items: unknown[] = []
	let est = 16
	let i = 0
	while (est < targetBytes) {
		const rec = {
			id: i,
			name: `record_item_${i}`,
			active: i % 2 === 0,
			score: Number((i * 1.25).toFixed(2)),
			tags: [`tag_${i % 5}`, `group_${i % 11}`],
			meta: i % 3 === 0 ? null : { rank: i % 100, ok: true }
		}
		items.push(rec)
		est += 135
		i += 1
	}
	return JSON.stringify({ version: 2, items })
}

const jsonStreamText = buildJsonStream(100_000)
const jsonStreamBytes = ENCODER.encode(jsonStreamText)

const jsonEditIdx = jsonStreamText.indexOf('"record_item_100"')
const editedJsonText =
	jsonEditIdx >= 0
		? jsonStreamText.slice(0, jsonEditIdx) +
			'"record_item_999"' +
			jsonStreamText.slice(jsonEditIdx + '"record_item_100"'.length)
		: jsonStreamText
const editedJsonBytes = ENCODER.encode(editedJsonText)
const initialJsonLex = JSON_TOKENS.lex(jsonStreamBytes)
const jsonEdit = {
	startByte: Math.max(0, jsonEditIdx),
	oldEndByte: Math.max(0, jsonEditIdx) + '"record_item_100"'.length,
	newEndByte: Math.max(0, jsonEditIdx) + '"record_item_999"'.length
} as const

describe("Lexer benchmarks", () => {
	test("100 KB identifier/operator stream (repsFree vs Reps memo vs JS RegExp)", async ({
		bench
	}) => {
		await bench.compare(
			bench("typecomb lex() [repsFree fast path]", () => {
				IDENT_OP_REPS_FREE.lex(identStreamBytes)
			}),
			bench("typecomb lex() [Reps memo path]", () => {
				IDENT_OP_REPS_MEMO.lex(identStreamBytes)
			}),
			bench("JS sticky RegExp reference lexer", () => {
				jsRegexLex(IDENT_OP_JS_SPECS, identStreamBytes)
			})
		)
	})

	test("100 KB JSON stream (typecomb DFA vs JS RegExp)", async ({ bench }) => {
		await bench.compare(
			bench("typecomb lex() [JSON UTF-8 DFA]", () => {
				JSON_TOKENS.lex(jsonStreamBytes)
			}),
			bench("JS sticky RegExp reference lexer", () => {
				jsRegexLex(JSON_JS_SPECS, jsonStreamBytes)
			})
		)
	})

	test("Incremental relex() vs full lex() on 100 KB ident/op stream (mid-file edit)", async ({
		bench
	}) => {
		await bench.compare(
			bench("ident/op: incremental relex()", () => {
				IDENT_OP_REPS_FREE.relex(initialIdentLex, editedIdentBytes, identEdit)
			}),
			bench("ident/op: full lex()", () => {
				IDENT_OP_REPS_FREE.lex(editedIdentBytes)
			})
		)
	})

	test("Incremental relex() vs full lex() on 100 KB JSON stream (mid-file edit)", async ({
		bench
	}) => {
		await bench.compare(
			bench("JSON: incremental relex()", () => {
				JSON_TOKENS.relex(initialJsonLex, editedJsonBytes, jsonEdit)
			}),
			bench("JSON: full lex()", () => {
				JSON_TOKENS.lex(editedJsonBytes)
			})
		)
	})
})
