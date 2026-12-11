import fc from "fast-check"
import { describe, expect, it } from "vitest"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import { createGllState } from "../src/engine/state.ts"
import { getInternalState } from "../src/engine/structures.ts"
import { describe as describeErr, type Token } from "../src/errors.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { alt, many, opt, sepBy, sepBy1, seq } from "../src/parser.ts"
import { completeEof, computeEofHeuristic, computeUpwardCost } from "../src/recover/eof.ts"
import { parseRecovering, parseRecoveringCst } from "../src/recover/recover.ts"
import { tokens } from "../src/tokens.ts"

const enc = new TextEncoder()

function concatBytes(...chunks: readonly Uint8Array[]): Uint8Array {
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

// ---- Shared JSON Grammar for T-RECOVER & T-CST-ROUNDTRIP ----

const JsonTokens = tokens({
	LBrace: { pattern: /\{/u, display: "'{'" },
	RBrace: { pattern: /\}/u, display: "'}'" },
	LBracket: { pattern: /\[/u, display: "'['" },
	RBracket: { pattern: /\]/u, display: "']'" },
	Colon: { pattern: /:/u, display: "':'" },
	Comma: { pattern: /,/u, display: "','" },
	True: /true/u,
	False: /false/u,
	Null: /null/u,
	Str: { pattern: /"(?:[^"\\]|\\.)*"/u, display: "string", avoidInsert: true },
	Num: { pattern: /-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?/u, display: "number", avoidInsert: true },
	Comment: { pattern: /\/\/[^\n]*/u, skip: true },
	WS: { pattern: /[ \t\r\n]+/u, skip: true }
})

type JsonVal =
	| null
	| boolean
	| number
	| string
	| readonly JsonVal[]
	| { readonly [key: string]: JsonVal }

interface JsonRules {
	value: JsonVal
	object: Readonly<Record<string, JsonVal>>
	pair: readonly [string, JsonVal]
	array: readonly JsonVal[]
}

const JsonGrammar = grammar(JsonTokens).define<JsonRules>(
	(g) => ({
		value: alt(
			g.ref("object"),
			g.ref("array"),
			g.tok("Str").map((t) => (t.origin === "source" ? t.text.slice(1, -1) : "")),
			g.tok("Num").map((t) => (t.origin === "source" ? Number(t.text) : 0)),
			g.tok("True").map(() => true),
			g.tok("False").map(() => false),
			g.tok("Null").map(() => null)
		),
		object: seq(g.tok("LBrace"), sepBy(g.ref("pair"), g.tok("Comma")), g.tok("RBrace")).map(
			([, pairs]) => {
				const obj: Record<string, JsonVal> = {}
				for (const [k, v] of pairs) {
					obj[k] = v
				}
				return obj
			}
		),
		pair: seq(g.tok("Str"), g.tok("Colon"), g.ref("value")).map(
			([k, , v]): readonly [string, JsonVal] => [
				k.origin === "source" ? k.text.slice(1, -1) : "",
				v
			]
		),
		array: seq(g.tok("LBracket"), sepBy(g.ref("value"), g.tok("Comma")), g.tok("RBracket")).map(
			([, items]) => items
		)
	}),
	{ labels: { value: "JSON value", object: "object", array: "array" } }
)

const JsonIR = buildCompiledIR(JsonGrammar)

// ---- T-RECOVER ----

describe("T-RECOVER: JSON recovery, synthetic token origins, maxSites, determinism", () => {
	it("returns Parsed without diagnostics on valid JSON", () => {
		const input = enc.encode('{"a": [1, true, null], "b": "ok"}')
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input
		)
		expect(res._tag).toBe("Parsed")
		if (res._tag === "Parsed") {
			expect(res.value).toEqual({ a: [1, true, null], b: "ok" })
			expect(res.span).toEqual({ start: 0, end: input.length })
		}
	})

	it("recovers missing comma with Inserted diagnostic and exact synthetic token origin", () => {
		const observedOrigins: {
			kind: string
			origin: string
			bytesLen: number
			start: number
			end: number
		}[] = []
		const TrackGrammar = grammar(JsonTokens).define<{ array: readonly number[] }>((g) => ({
			array: seq(
				g.tok("LBracket"),
				sepBy(
					g.tok("Num").map((t) => {
						observedOrigins.push({
							kind: t.kind,
							origin: t.origin,
							bytesLen: t.bytes.length,
							start: t.span.start,
							end: t.span.end
						})
						return Number(t.text)
					}),
					g.tok("Comma").map((t) => {
						observedOrigins.push({
							kind: t.kind,
							origin: t.origin,
							bytesLen: t.bytes.length,
							start: t.span.start,
							end: t.span.end
						})
						return t
					})
				),
				g.tok("RBracket")
			).map(([, nums]) => nums)
		}))
		const trackIR = buildCompiledIR(TrackGrammar)

		const input = enc.encode("[1 2, 3, 4]")
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], readonly number[]>(
			trackIR,
			JsonTokens,
			"array",
			input
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual([1, 2, 3, 4])
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Inserted")
			if (d._tag === "Inserted") {
				expect(d.kind).toBe("Comma")
				expect(d.at).toBe(3)
				expect(d.expected.length).toBeGreaterThan(0)
				expect(d.context.length).toBeGreaterThan(0)
				expect(describeErr(d)).toContain("Inserted missing Comma")
			}
			const insertedComma = observedOrigins.find((o) => o.origin === "inserted")
			expect(insertedComma).toEqual({
				kind: "Comma",
				origin: "inserted",
				bytesLen: 0,
				start: 3,
				end: 3
			})
		}

		// Also verify missing comma in full JSON object
		const objRes = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			enc.encode('{"a": 1 "b": 2, "c": 3}')
		)
		expect(objRes._tag).toBe("Recovered")
		if (objRes._tag === "Recovered") {
			expect(objRes.value).toEqual({ a: 1, b: 2, c: 3 })
			expect(objRes.diagnostics.some((d) => d._tag === "Inserted" && d.kind === "Comma")).toBe(true)
		}
	})

	it("recovers extra comma with Deleted diagnostic", () => {
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			enc.encode('{"a": 1,, "b": 2, "c": 3}')
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual({ a: 1, b: 2, c: 3 })
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Deleted")
			if (d._tag === "Deleted") {
				expect(d.token.kind).toBe("Comma")
				expect(d.expected.length).toBeGreaterThan(0)
				expect(d.context.length).toBeGreaterThan(0)
				expect(describeErr(d)).toContain("Deleted unexpected Comma")
			}
		}
	})

	it("recovers missing closing brace via EOF completion", () => {
		const input = enc.encode('{"a": [1, 2], "b": 3')
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual({ a: [1, 2], b: 3 })
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Inserted")
			if (d._tag === "Inserted") {
				expect(d.kind).toBe("RBrace")
				expect(d.at).toBe(input.length)
			}
		}
	})

	it("recovers stray token with Deleted diagnostic", () => {
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			enc.encode('{"a": : 1, "b": 2, "c": 3}')
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual({ a: 1, b: 2, c: 3 })
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Deleted")
			if (d._tag === "Deleted") {
				expect(d.token.kind).toBe("Colon")
			}
		}
	})

	it("recovers wrong punctuation with Replaced diagnostic and replaced synthetic token origin", () => {
		const colonTokens: Token<(typeof JsonTokens.kinds)[number]>[] = []
		const PairGrammar = grammar(JsonTokens).define<{ obj: Record<string, number> }>((g) => ({
			obj: seq(
				g.tok("LBrace"),
				sepBy(
					seq(g.tok("Str"), g.tok("Colon"), g.tok("Num")).map(([k, col, n]) => {
						colonTokens.push(col)
						return [k.text.slice(1, -1), Number(n.text)] as const
					}),
					g.tok("Comma")
				),
				g.tok("RBrace")
			).map(([, pairs]) => {
				const out: Record<string, number> = {}
				for (const [k, v] of pairs) out[k] = v
				return out
			})
		}))
		const pairIR = buildCompiledIR(PairGrammar)

		// Comma in place of Colon: Delete fails (1 not expected), Insert fails (, not expected), Replace , -> : wins at cost 3!
		const input = enc.encode('{"a", 1, "b": 2, "c": 3}')
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], Record<string, number>>(
			pairIR,
			JsonTokens,
			"obj",
			input
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual({ a: 1, b: 2, c: 3 })
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Replaced")
			if (d._tag === "Replaced") {
				expect(d.token.kind).toBe("Comma")
				expect(d.by).toBe("Colon")
				expect(describeErr(d)).toContain("Replaced Comma with Colon")
			}
			const replaced = colonTokens[0]!
			expect(replaced.origin).toBe("replaced")
			expect(replaced.kind).toBe("Colon")
			expect(replaced.bytes.length).toBe(0)
			expect(replaced.span).toEqual({ start: 4, end: 5 })
		}
	})

	it("recovers invalid character with InvalidCharacters diagnostic", () => {
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			enc.encode('{"a": @1, "b": 2}')
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual({ a: 1, b: 2 })
			expect(res.diagnostics).toEqual([{ _tag: "InvalidCharacters", span: { start: 6, end: 7 } }])
		}
	})

	it("recovers all JSON error kinds combined in one document", () => {
		// invalid '@' + missing comma + extra comma + stray Colon + wrong punctuation + missing closing brace
		const input = enc.encode('{"a": @1 "b": 2,, "c": : 3, "d", 4, "e": 5')
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual({ a: 1, b: 2, c: 3, d: 4, e: 5 })
			const tags = res.diagnostics.map((d) => d._tag)
			expect(tags).toContain("InvalidCharacters")
			expect(tags).toContain("Inserted")
			expect(tags).toContain("Deleted")
			expect(tags).toContain("Replaced")
		}
	})

	it("stops with Rejected and collected diagnostics when maxSites is exceeded", () => {
		const input = enc.encode("[1 2, 3, 4 5, 6, 7 8, 9, 10 11, 12]")
		const res = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input,
			{ maxSites: 2 }
		)
		expect(res._tag).toBe("Rejected")
		if (res._tag === "Rejected") {
			expect(res.error._tag).toBe("UnexpectedToken")
			expect(res.diagnostics).toHaveLength(2)
			expect(res.diagnostics.every((d) => d._tag === "Inserted" && d.kind === "Comma")).toBe(true)
		}

		// maxSites: 0 rejects immediately on first error but still passes valid inputs
		const zeroValid = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			enc.encode("[1, 2]"),
			{ maxSites: 0 }
		)
		expect(zeroValid._tag).toBe("Parsed")

		const zeroBroken = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			enc.encode("[1 2]"),
			{ maxSites: 0 }
		)
		expect(zeroBroken._tag).toBe("Rejected")
		if (zeroBroken._tag === "Rejected") {
			expect(zeroBroken.diagnostics).toHaveLength(0)
		}
	})

	it("is 100% deterministic across repeated runs (G7)", () => {
		const input = enc.encode('{"a": @1 "b": 2,, "c": : 3, "d", 4, "e": [1 2 3')
		const r1 = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input
		)
		const r2 = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input
		)
		const r3 = parseRecovering<(typeof JsonTokens.kinds)[number], JsonVal>(
			JsonIR,
			JsonTokens,
			"value",
			input
		)
		expect(r1._tag).toBe("Recovered")
		expect(r1).toEqual(r2)
		expect(r2).toEqual(r3)
	})
})

// ---- T-RECOVER-WIDE (Bug 5 Regression) ----

describe("T-RECOVER-WIDE: wide expected sets (35+ expected tokens) never drop Delete", () => {
	const WideTokens = tokens({
		K01: /k01/u,
		K02: /k02/u,
		K03: /k03/u,
		K04: /k04/u,
		K05: /k05/u,
		K06: /k06/u,
		K07: /k07/u,
		K08: /k08/u,
		K09: /k09/u,
		K10: /k10/u,
		K11: /k11/u,
		K12: /k12/u,
		K13: /k13/u,
		K14: /k14/u,
		K15: /k15/u,
		K16: /k16/u,
		K17: /k17/u,
		K18: /k18/u,
		K19: /k19/u,
		K20: /k20/u,
		K21: /k21/u,
		K22: /k22/u,
		K23: /k23/u,
		K24: /k24/u,
		K25: /k25/u,
		K26: /k26/u,
		K27: /k27/u,
		K28: /k28/u,
		K29: /k29/u,
		K30: /k30/u,
		K31: /k31/u,
		K32: /k32/u,
		K33: /k33/u,
		K34: /k34/u,
		K35: /k35/u,
		Ident: { pattern: /[a-z]+/u, avoidInsert: true },
		Semi: /;/u,
		Stray: /\?/u,
		WS: { pattern: /\s+/u, skip: true }
	})

	type WideKind = (typeof WideTokens.kinds)[number]

	const WideGrammar = grammar(WideTokens).define<{
		program: readonly string[]
		stmt: string
	}>((g) => ({
		program: many(g.ref("stmt")),
		stmt: seq(
			alt(
				g.tok("K01"),
				g.tok("K02"),
				g.tok("K03"),
				g.tok("K04"),
				g.tok("K05"),
				g.tok("K06"),
				g.tok("K07"),
				g.tok("K08"),
				g.tok("K09"),
				g.tok("K10"),
				g.tok("K11"),
				g.tok("K12"),
				g.tok("K13"),
				g.tok("K14"),
				g.tok("K15"),
				g.tok("K16"),
				g.tok("K17"),
				g.tok("K18"),
				g.tok("K19"),
				g.tok("K20"),
				g.tok("K21"),
				g.tok("K22"),
				g.tok("K23"),
				g.tok("K24"),
				g.tok("K25"),
				g.tok("K26"),
				g.tok("K27"),
				g.tok("K28"),
				g.tok("K29"),
				g.tok("K30"),
				g.tok("K31"),
				g.tok("K32"),
				g.tok("K33"),
				g.tok("K34"),
				g.tok("K35")
			),
			g.tok("Ident"),
			g.tok("Semi")
		).map(([kw, id]) => `${kw.kind}:${id.text}`)
	}))

	const WideIR = buildCompiledIR(WideGrammar)

	it("deletes a single stray token when 35 statement-start tokens are expected", () => {
		const input = enc.encode("? k01 alpha; k17 beta; k35 gamma;")
		const res = parseRecovering<WideKind, readonly string[]>(WideIR, WideTokens, "program", input)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual(["K01:alpha", "K17:beta", "K35:gamma"])
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Deleted")
			if (d._tag === "Deleted") {
				expect(d.token.kind).toBe("Stray")
			}
		}
	})

	it("still selects Delete over 35 tied Insert candidates when stray token could follow any keyword", () => {
		// Here `Ident` (not `Stray`) is the stray token at start: inserting ANY of K01..K35 makes `Ident` shiftable
		// at cost 2, EXCEPT the token right after `Ident` is `k01`, NOT `;`! Only Delete(Ident) parses cleanly!
		const input = enc.encode("oops k01 alpha; k17 beta; k35 gamma;")
		const res = parseRecovering<WideKind, readonly string[]>(WideIR, WideTokens, "program", input)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual(["K01:alpha", "K17:beta", "K35:gamma"])
			expect(res.diagnostics).toHaveLength(1)
			const d = res.diagnostics[0]!
			expect(d._tag).toBe("Deleted")
			if (d._tag === "Deleted") {
				expect(d.token.kind).toBe("Ident")
				expect(d.token.text).toBe("oops")
			}
		}
	})
})

// ---- T-RECOVER-EOF (Zero-Search Exact EOF Completion) ----

describe("T-RECOVER-EOF: zero-search exact EOF completion", () => {
	const ParenTokens = tokens({
		LParen: /\(/u,
		RParen: /\)/u,
		Plus: /\+/u,
		Num: { pattern: /[0-9]+/u, avoidInsert: true },
		WS: { pattern: /\s+/u, skip: true }
	})

	type ParenKind = (typeof ParenTokens.kinds)[number]

	const ParenGrammar = grammar(ParenTokens).define<{ expr: number }>((g) => ({
		expr: branches(
			prec.left(
				1,
				seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => l + r)
			),
			seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
			g.tok("Num").map((t) => (t.origin === "source" ? Number(t.text) : 0))
		)
	}))

	const ParenIR = buildCompiledIR(ParenGrammar)

	it("closes 20 unclosed parens in zero search even with tiny maxCostPerSite", () => {
		const input = enc.encode(`${"(".repeat(20)}1`)
		const res = parseRecovering<ParenKind, number>(ParenIR, ParenTokens, "expr", input, {
			maxCostPerSite: 2
		})
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toBe(1)
			expect(res.diagnostics).toHaveLength(20)
			for (const d of res.diagnostics) {
				expect(d._tag).toBe("Inserted")
				if (d._tag === "Inserted") {
					expect(d.kind).toBe("RParen")
					expect(d.at).toBe(input.length)
				}
			}
		}
	})

	it("closes 50 unclosed parens in zero search even with maxCostPerSite = 0", () => {
		const input = enc.encode(`${"(".repeat(50)}1`)
		const res = parseRecovering<ParenKind, number>(ParenIR, ParenTokens, "expr", input, {
			maxCostPerSite: 0
		})
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toBe(1)
			expect(res.diagnostics).toHaveLength(50)
			expect(res.diagnostics.every((d) => d._tag === "Inserted" && d.kind === "RParen")).toBe(true)
		}
	})

	it("handles left-recursive GSS cycles cleanly in computeUpwardCost and completeEof", () => {
		const input = enc.encode("1 + ((2 + ")
		const res = parseRecovering<ParenKind, number>(ParenIR, ParenTokens, "expr", input)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toBe(3) // 1 + ((2 + 0))
			const insertedKinds = res.diagnostics.map((d) => (d._tag === "Inserted" ? d.kind : d._tag))
			expect(insertedKinds).toEqual(["Num", "RParen", "RParen"])
		}

		// Direct check of computeUpwardCost & computeEofHeuristic on left-recursive live state
		let st = createGllState<ParenKind, number>(ParenIR, "expr", true)
		for (const tok of ParenTokens.lex(enc.encode("1 + (")).tokens) {
			st = st.feed(tok)
		}
		const impl = getInternalState(st)
		expect(impl).not.toBeNull()
		if (impl !== null && impl.tag === "Live") {
			const dUp = computeUpwardCost(impl.frontier, ParenIR, impl.session.root)
			expect(impl.session.root).not.toBeNull()
			if (impl.session.root !== null) {
				expect(dUp.get(impl.session.root.id)).toBe(0)
			}
			// Must insert Num (cost 6, avoidInsert) + RParen (cost 2) = 8
			expect(computeEofHeuristic(impl, ParenIR)).toBe(8)
			const done = completeEof(st, ParenIR, 5, 64)
			expect(done).not.toBeNull()
			expect(done?.state.canFinish).toBe(true)
			const doneImpl = done !== null ? getInternalState(done.state) : null
			expect(
				doneImpl !== null && doneImpl.tag === "Live" ? computeEofHeuristic(doneImpl, ParenIR) : -1
			).toBe(0)
		}
	})

	it("handles deep right-recursive Leo chains in O(1) upward hops at EOF", () => {
		const RightTokens = tokens({ A: /a/u, B: /b/u })
		type RK = (typeof RightTokens.kinds)[number]
		const RightGrammar = grammar(RightTokens).define<{ S: number }>((g) => ({
			S: alt(
				seq(g.tok("A"), g.ref("S")).map(([, n]) => n + 1),
				g.tok("B").map(() => 0)
			)
		}))
		const rightIR = buildCompiledIR(RightGrammar)
		const input = enc.encode("a".repeat(200))
		const res = parseRecovering<RK, number>(rightIR, RightTokens, "S", input, {
			maxCostPerSite: 0
		})
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toBe(200)
			expect(res.diagnostics).toHaveLength(1)
			expect(res.diagnostics[0]?._tag).toBe("Inserted")
			if (res.diagnostics[0]?._tag === "Inserted") {
				expect(res.diagnostics[0].kind).toBe("B")
			}
		}
	})

	it("rejects with UnexpectedEnd when required EOF insertions exceed maxEofInsertions", () => {
		const input = enc.encode(`${"(".repeat(20)}1`)
		const res = parseRecovering<ParenKind, number>(ParenIR, ParenTokens, "expr", input, {
			maxEofInsertions: 10
		})
		expect(res._tag).toBe("Rejected")
		if (res._tag === "Rejected") {
			expect(res.error._tag).toBe("UnexpectedEnd")
			expect(res.diagnostics).toHaveLength(0)
		}
	})
})

// ---- avoidInsert Preference ----

describe("avoidInsert preference over fabricating empty value tokens", () => {
	const ExprTokens = tokens({
		Num: { pattern: /[0-9]+/u, avoidInsert: true },
		Ident: { pattern: /[a-z]+/u, avoidInsert: true },
		Plus: /\+/u,
		LParen: /\(/u,
		RParen: /\)/u,
		WS: { pattern: /\s+/u, skip: true }
	})

	type ExprKind = (typeof ExprTokens.kinds)[number]

	const ExprGrammar = grammar(ExprTokens).define<{ expr: string }>((g) => ({
		expr: branches(
			prec.left(
				1,
				seq(g.ref("expr"), g.tok("Plus"), g.ref("expr")).map(([l, , r]) => `(${l}+${r})`)
			),
			seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => e),
			g.tok("Num").map((t) => (t.origin === "source" ? t.text : "<num>")),
			g.tok("Ident").map((t) => (t.origin === "source" ? t.text : "<id>"))
		)
	}))

	const ExprIR = buildCompiledIR(ExprGrammar)

	it("prefers deleting a stray '+' over inserting an empty Num/Ident", () => {
		const res = parseRecovering<ExprKind, string>(
			ExprIR,
			ExprTokens,
			"expr",
			enc.encode("1 + + 2 + 3 + 4")
		)
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toBe("(((1+2)+3)+4)")
			expect(res.diagnostics).toHaveLength(1)
			expect(res.diagnostics[0]?._tag).toBe("Deleted")
			if (res.diagnostics[0]?._tag === "Deleted") {
				expect(res.diagnostics[0].token.kind).toBe("Plus")
			}
		}
	})

	it("prefers inserting punctuation over fabricating an avoidInsert value token when both repair cleanly", () => {
		// Grammar where either Insert(Semi, cost 2) or Insert(Ident, avoidInsert cost 6) fixes `1 x; 2; 3;`
		const T = tokens({
			Semi: /;/u,
			Ident: { pattern: /[a-z]+/u, avoidInsert: true },
			Num: { pattern: /[0-9]+/u, avoidInsert: true },
			WS: { pattern: /\s+/u, skip: true }
		})
		type TK = (typeof T.kinds)[number]
		const G = grammar(T).define<{ prog: readonly string[]; stmt: string }>((g) => ({
			prog: many(g.ref("stmt")),
			stmt: alt(
				seq(g.tok("Num"), g.tok("Semi")).map(([n]) => `N:${n.text}`),
				seq(g.tok("Num"), g.tok("Ident"), g.tok("Num"), g.tok("Semi")).map(
					([a, id, b]) => `BIN:${a.text}${id.text}${b.text}`
				),
				seq(g.tok("Num"), g.tok("Num"), g.tok("Semi")).map(([a, b]) => `PAIR:${a.text},${b.text}`)
			)
		}))
		const ir = buildCompiledIR(G)
		// Input: `1 2 3; 4; 5;` -> after `1 2`, seeing `3`:
		// Insert Semi (cost 2) yields `PAIR:1,2`, then `3;`? Wait: after `1 2`, inserting `Semi` shifts `3`, `;`, `4`!
		// Whereas inserting `Ident` is NOT even needed — here `Insert Semi` costs 2 vs `Delete 3` costs 2,
		// and `Insert Ident` (if allowed after `1`) costs 6!
		const res = parseRecovering<TK, readonly string[]>(ir, T, "prog", enc.encode("1 2 3; 4; 5;"))
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.diagnostics.every((d) => d._tag !== "Inserted" || d.kind !== "Ident")).toBe(true)
			expect(res.diagnostics.every((d) => d._tag !== "Inserted" || d.kind !== "Num")).toBe(true)
		}
	})
})

// ---- CPCT+ Forward Ranking ----

describe("CPCT+ forward ranking: chooses non-cascading equal-cost repair", () => {
	// OpenA has smaller declaration KindId (0) than OpenB (1), so WITHOUT CPCT+ canonical tie-breaking
	// would pick OpenA first!
	const CpctTokens = tokens({
		OpenA: /\[/u,
		OpenB: /\{/u,
		CloseA: /\]/u,
		CloseB: /\}/u,
		Item: /x/u,
		Comma: /,/u,
		Semi: /;/u,
		WS: { pattern: /\s+/u, skip: true }
	})

	type CpctKind = (typeof CpctTokens.kinds)[number]

	const CpctGrammar = grammar(CpctTokens).define<{
		doc: { readonly kind: "A" | "B"; readonly items: number; readonly tail: number }
		list: readonly string[]
	}>((g) => ({
		doc: seq(
			alt(
				seq(g.tok("OpenA"), g.ref("list"), g.tok("CloseA")).map(([, items]) => ({
					kind: "A" as const,
					items: items.length
				})),
				seq(g.tok("OpenB"), g.ref("list"), g.tok("CloseB")).map(([, items]) => ({
					kind: "B" as const,
					items: items.length
				}))
			),
			many(seq(g.tok("Semi"), g.tok("Item")).map(() => 1))
		).map(([head, tail]) => ({ kind: head.kind, items: head.items, tail: tail.length })),
		list: sepBy1(
			g.tok("Item").map((t) => t.text),
			g.tok("Comma")
		)
	}))

	const CpctIR = buildCompiledIR(CpctGrammar)

	it("picks repair B (parses 20+ tokens cleanly) over equal-cost repair A (cascades 5 tokens later)", () => {
		// Missing opening delimiter before `x, x, x } ; x ; x ; x ; x ; x ; x ; x ; x ; x ; x`
		// - Repair A = Insert OpenA (cost 2, kindId 0): confirms 3 tokens `x , x`, then CASCADES at `}` (5 tokens later)!
		// - Repair B = Insert OpenB (cost 2, kindId 1): confirms 3 tokens `x , x`, then parses cleanly for 25 tokens!
		const input = enc.encode("x, x, x } ; x ; x ; x ; x ; x ; x ; x ; x ; x ; x")

		// Proof that without CPCT+ (rankWindow: 0), canonical tie-breaker picks OpenA and triggers a cascading error:
		const noRank = parseRecovering<
			CpctKind,
			{ readonly kind: "A" | "B"; readonly items: number; readonly tail: number }
		>(CpctIR, CpctTokens, "doc", input, { rankWindow: 0 })
		expect(noRank._tag).toBe("Recovered")
		if (noRank._tag === "Recovered") {
			expect(noRank.value.kind).toBe("A")
			expect(noRank.diagnostics.length).toBeGreaterThanOrEqual(2)
		}

		// With CPCT+ (default rankWindow: 64), Repair B wins with ONLY 1 diagnostic and zero cascading errors!
		const withCpct = parseRecovering<
			CpctKind,
			{ readonly kind: "A" | "B"; readonly items: number; readonly tail: number }
		>(CpctIR, CpctTokens, "doc", input)
		expect(withCpct._tag).toBe("Recovered")
		if (withCpct._tag === "Recovered") {
			expect(withCpct.value).toEqual({ kind: "B", items: 3, tail: 10 })
			expect(withCpct.diagnostics).toHaveLength(1)
			const d = withCpct.diagnostics[0]!
			expect(d._tag).toBe("Inserted")
			if (d._tag === "Inserted") {
				expect(d.kind).toBe("OpenB")
				expect(d.at).toBe(0)
			}
		}
	})
})

// ---- Synchronization Fallback with Balanced syncDelimiters ----

describe("syncFallback: 15 consecutive garbage tokens with syncDelimiters", () => {
	const SyncTokens = tokens({
		LBrace: /\{/u,
		RBrace: /\}/u,
		Let: /let/u,
		Eq: /=/u,
		Semi: /;/u,
		Ident: { pattern: /[a-z]+/u, avoidInsert: true },
		Num: { pattern: /[0-9]+/u, avoidInsert: true },
		Bang: /!/u,
		WS: { pattern: /\s+/u, skip: true }
	})

	type SyncKind = (typeof SyncTokens.kinds)[number]

	type Stmt =
		| { readonly tag: "assign"; readonly name: string; readonly val: number }
		| { readonly tag: "block"; readonly stmts: readonly Stmt[] }

	const SyncGrammar = grammar(SyncTokens).define<{
		program: readonly Stmt[]
		stmt: Stmt
		block: Stmt
	}>((g) => ({
		program: many(g.ref("stmt")),
		stmt: alt(
			g.ref("block"),
			seq(g.tok("Let"), g.tok("Ident"), g.tok("Eq"), g.tok("Num"), g.tok("Semi")).map(
				([, id, , n]): Stmt => ({
					tag: "assign",
					name: id.origin === "source" ? id.text : "",
					val: n.origin === "source" ? Number(n.text) : 0
				})
			)
		),
		block: seq(g.tok("LBrace"), many(g.ref("stmt")), g.tok("RBrace")).map(([, stmts]): Stmt => ({
			tag: "block",
			stmts
		}))
	}))

	const SyncIR = buildCompiledIR(SyncGrammar)

	it("skips 15 consecutive garbage tokens including a nested balanced { ... } block and recovers cleanly", () => {
		const garbage = "! ! ! { ! ! ! ! ! } ! ! ! ! ! !"
		const input = enc.encode(`{ let a = 1; ${garbage} let b = 2; let c = 3; }`)
		const res = parseRecovering<SyncKind, readonly Stmt[]>(SyncIR, SyncTokens, "program", input, {
			syncDelimiters: [["LBrace", "RBrace"]]
		})
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual([
				{
					tag: "block",
					stmts: [
						{ tag: "assign", name: "a", val: 1 },
						{ tag: "assign", name: "b", val: 2 },
						{ tag: "assign", name: "c", val: 3 }
					]
				}
			])
			// All 16 garbage tokens (14 `!` + `{` + `}`) deleted cleanly in a single sync fallback!
			expect(res.diagnostics.length).toBe(16)
			expect(res.diagnostics.every((d) => d._tag === "Deleted")).toBe(true)
		}
	})

	it("does not prematurely synchronize on tokens hidden inside a balanced { ... } garbage block", () => {
		// In a flat list of `let x = 1;` statements (where `{` is NOT a valid statement),
		// `{ let inner = 9; let fake = 8; }` is inside garbage delimiters and must be skipped as a whole!
		const FlatGrammar = grammar(SyncTokens).define<{
			program: readonly { readonly name: string; readonly val: number }[]
		}>((g) => ({
			program: many(
				seq(g.tok("Let"), g.tok("Ident"), g.tok("Eq"), g.tok("Num"), g.tok("Semi")).map(
					([, id, , n]) => ({
						name: id.text,
						val: Number(n.text)
					})
				)
			)
		}))
		const flatIR = buildCompiledIR(FlatGrammar)

		const input = enc.encode(
			"let a = 1; ! ! ! ! { let inner = 9; let fake = 8; } ! ! ! ! let b = 2; let c = 3;"
		)
		const res = parseRecovering<
			SyncKind,
			readonly { readonly name: string; readonly val: number }[]
		>(flatIR, SyncTokens, "program", input, { syncDelimiters: [["LBrace", "RBrace"]] })
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual([
				{ name: "a", val: 1 },
				{ name: "b", val: 2 },
				{ name: "c", val: 3 }
			])
		}
	})

	it("closes an enclosing construct via FOLLOW sync when 15 garbage tokens precede its closing '}'", () => {
		// Error occurs mid-statement (`let a =`), followed by 15 `!` tokens, then `}` closing the block, then `let b = 2;`
		const input = enc.encode(`{ let a = ${"! ".repeat(15)}} let b = 2; let c = 3;`)
		const res = parseRecovering<SyncKind, readonly Stmt[]>(SyncIR, SyncTokens, "program", input, {
			syncDelimiters: [["LBrace", "RBrace"]]
		})
		expect(res._tag).toBe("Recovered")
		if (res._tag === "Recovered") {
			expect(res.value).toEqual([
				{ tag: "block", stmts: [{ tag: "assign", name: "a", val: 0 }] },
				{ tag: "assign", name: "b", val: 2 },
				{ tag: "assign", name: "c", val: 3 }
			])
			expect(res.diagnostics.filter((d) => d._tag === "Deleted")).toHaveLength(15)
			expect(res.diagnostics.some((d) => d._tag === "Inserted" && d.kind === "Num")).toBe(true)
			expect(res.diagnostics.some((d) => d._tag === "Inserted" && d.kind === "Semi")).toBe(true)
		}
	})
})

// ---- T-CST-ROUNDTRIP for parseRecoveringCst (G11) ----

describe("T-CST-ROUNDTRIP: parseRecoveringCst guarantees cst.toBytes() === input byte-for-byte", () => {
	it("returns Parsed CST on valid JSON with Roslyn and Swift trivia", () => {
		const input = enc.encode('  // lead\n{ "a": [1, 2], // mid\n  "b": true } // tail\n')
		for (const trivia of ["roslyn", "swift"] as const) {
			const res = parseRecoveringCst<
				(typeof JsonTokens.kinds)[number],
				JsonVal,
				(typeof JsonTokens.skipKinds)[number]
			>(JsonIR, JsonTokens, "value", input, { trivia })
			expect(res._tag).toBe("Parsed")
			if (res._tag === "Parsed") {
				expect(res.value).toEqual({ a: [1, 2], b: true })
				expect(res.cst.toBytes()).toEqual(input)
				expect(res.cst.green.byteWidth).toBe(input.length)
			}
		}
	})

	it("preserves exact byte-for-byte round-trip with broken JSON, invalid UTF-8, deleted, inserted, and replaced tokens", () => {
		const badUtf8Lead = new Uint8Array([0xff, 0xfe, 0xed, 0xa0, 0x80])
		const badUtf8Mid = new Uint8Array([0xc0, 0xaf, 0x80])
		const badUtf8Tail = new Uint8Array([0xf5, 0x90, 0x80, 0x80])

		const input = concatBytes(
			enc.encode("  // header\n"),
			badUtf8Lead,
			enc.encode(' { "a": 1 "b": '), // missing comma between "a": 1 and "b"
			badUtf8Mid,
			enc.encode('2,, "c": : 3, "d", 4 // missing brace\n'), // extra comma + stray colon + replaced comma->colon + missing }
			badUtf8Tail,
			enc.encode("  // eof\n")
		)

		for (const trivia of ["roslyn", "swift"] as const) {
			const res = parseRecoveringCst<
				(typeof JsonTokens.kinds)[number],
				JsonVal,
				(typeof JsonTokens.skipKinds)[number]
			>(JsonIR, JsonTokens, "value", input, { trivia })
			expect(res._tag).toBe("Recovered")
			if (res._tag === "Recovered") {
				expect(res.value).toEqual({ a: 1, b: 2, c: 3, d: 4 })
				expect(res.cst.toBytes()).toEqual(input)
				expect(res.cst.green.byteWidth).toBe(input.length)
				expect(res.diagnostics.some((d) => d._tag === "InvalidCharacters")).toBe(true)
				expect(res.diagnostics.some((d) => d._tag === "Inserted")).toBe(true)
				expect(res.diagnostics.some((d) => d._tag === "Deleted")).toBe(true)
				expect(res.diagnostics.some((d) => d._tag === "Replaced")).toBe(true)
			}
		}
	})

	it("property: cst.toBytes() === input byte-for-byte across random broken JSON + invalid UTF-8 + trivia", () => {
		const wsArb = fc.constantFrom("", " ", "\t", "\n", "  // note\n ")
		const badBytesArb = fc.constantFrom(
			new Uint8Array(0),
			new Uint8Array([0xff]),
			new Uint8Array([0xc0, 0xaf]),
			new Uint8Array([0x40]) // '@' invalid char
		)
		const sepArb = fc.constantFrom(",", ",,", " ", ", ,")
		const colonArb = fc.constantFrom(":", "::", ",")

		const pairArb = fc
			.tuple(
				wsArb,
				fc.integer({ min: 0, max: 99 }),
				wsArb,
				colonArb,
				wsArb,
				badBytesArb,
				fc.integer({ min: 0, max: 99 })
			)
			.map(([w0, k, w1, col, w2, bad, v]) =>
				concatBytes(enc.encode(`${w0}"k${k}"${w1}${col}${w2}`), bad, enc.encode(`${v}`))
			)

		fc.assert(
			fc.property(
				wsArb,
				badBytesArb,
				fc.array(pairArb, { minLength: 1, maxLength: 5 }),
				fc.array(sepArb, { minLength: 4, maxLength: 4 }),
				fc.boolean(),
				wsArb,
				badBytesArb,
				fc.constantFrom<"roslyn" | "swift">("roslyn", "swift"),
				(leadWs, leadBad, pairs, seps, dropClose, tailWs, tailBad, trivia) => {
					const chunks: Uint8Array[] = [enc.encode(`${leadWs}{`), leadBad]
					for (let i = 0; i < pairs.length; i += 1) {
						if (i > 0) chunks.push(enc.encode(seps[i - 1] ?? ","))
						chunks.push(pairs[i]!)
					}
					if (!dropClose) chunks.push(enc.encode("}"))
					chunks.push(enc.encode(tailWs), tailBad)
					const input = concatBytes(...chunks)

					const res = parseRecoveringCst<
						(typeof JsonTokens.kinds)[number],
						JsonVal,
						(typeof JsonTokens.skipKinds)[number]
					>(JsonIR, JsonTokens, "value", input, { trivia })

					if (res._tag === "Parsed" || res._tag === "Recovered") {
						expect(res.cst.toBytes()).toEqual(input)
						expect(res.cst.green.byteWidth).toBe(input.length)
					}
				}
			),
			{ numRuns: 80, seed: 20261210 }
		)
	})

	it("handles optional/nullable entry rules cleanly on empty and invalid-only inputs", () => {
		const OptTokens = tokens({
			Num: /[0-9]+/u,
			WS: { pattern: /\s+/u, skip: true }
		})
		type OK = (typeof OptTokens.kinds)[number]
		const OptGrammar = grammar(OptTokens).define<{ root: number | null }>((g) => ({
			root: opt(g.tok("Num").map((t) => Number(t.text))).map((v) => v ?? null)
		}))
		const optIR = buildCompiledIR(OptGrammar)

		const emptyRes = parseRecovering<OK, number | null>(optIR, OptTokens, "root", enc.encode(""))
		expect(emptyRes._tag).toBe("Parsed")
		if (emptyRes._tag === "Parsed") {
			expect(emptyRes.value).toBeNull()
		}

		const badOnly = new Uint8Array([0xff, 0xfe, 0x20])
		const cstBad = parseRecoveringCst<OK, number | null, (typeof OptTokens.skipKinds)[number]>(
			optIR,
			OptTokens,
			"root",
			badOnly
		)
		expect(cstBad._tag).toBe("Recovered")
		if (cstBad._tag === "Recovered") {
			expect(cstBad.value).toBeNull()
			expect(cstBad.cst.toBytes()).toEqual(badOnly)
			expect(cstBad.diagnostics).toEqual([
				{ _tag: "InvalidCharacters", span: { start: 0, end: 2 } }
			])
		}
	})
})
