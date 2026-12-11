import { describe, expect, it } from "vitest"
import type { Token } from "../src/errors.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { json, toJsonSchema } from "../src/json.ts"
import type { ParseKind, SkipKind, TokenSet } from "../src/lex/types.ts"
import {
	alt,
	between,
	hide,
	label,
	many,
	many1,
	type Nullability,
	opt,
	type Parser,
	select,
	sepBy,
	sepBy1,
	seq,
	succeed
} from "../src/parser.ts"
import type { DeterministicParseResult } from "../src/results.ts"

type Assert<T extends true> = T
type IsEqual<A, B> =
	(<T>() => T extends A ? 1 : 2) extends <T>() => T extends B ? 1 : 2 ? true : false

// Minimal mock typed TokenSet matching ParseKind<S> / SkipKind<S>
declare const T: TokenSet<
	"Num" | "Ident" | "Plus" | "Comma" | "LParen" | "RParen" | "Let" | "Ret",
	"Space"
>

function compileTokenAndRuleTypeChecks(): void {
	// Valid grammar compiles in TS
	grammar(T).define<{ expr: number; item: string }>((g) => ({
		expr: g.tok("Num").map((t) => Number(t.text)),
		item: g.tok("Ident").map((t) => t.text)
	}))

	// Unknown token kind is a type error
	grammar(T).define<{ a: unknown }>((g) => ({
		// @ts-expect-error unknown token kind
		a: g.tok("DoesNotExist")
	}))

	// Skip token kind is a type error in grammar
	grammar(T).define<{ a: unknown }>((g) => ({
		// @ts-expect-error skip token cannot be used in grammar
		a: g.tok("Space")
	}))

	// Unknown token kind or skip kind in notFollowedBy is a type error
	grammar(T).define<{ a: unknown }>((g) => ({
		// @ts-expect-error unknown kind in notFollowedBy
		a: g.notFollowedBy(g.tok("Num"), "DoesNotExist")
	}))
	grammar(T).define<{ a: unknown }>((g) => ({
		// @ts-expect-error skip kind in notFollowedBy
		a: g.notFollowedBy(g.tok("Num"), "Space")
	}))

	// Undefined rule in g.ref is a type error
	grammar(T).define<{ expr: number; item: string }>((g) => ({
		// @ts-expect-error undefined rule name
		expr: g.ref("nope"),
		item: g.tok("Ident").map((t) => t.text)
	}))

	// Missing rule in define<Rules> is a type error
	// @ts-expect-error missing required rule `item`
	grammar(T).define<{ expr: number; item: string }>((g) => ({
		expr: g.tok("Num").map((t) => Number(t.text))
	}))

	// Mismatched rule return type is a type error
	grammar(T).define<{ expr: number; item: string }>((g) => ({
		// @ts-expect-error string is not assignable to number
		expr: g.tok("Ident").map((t) => t.text),
		item: g.tok("Ident").map((t) => t.text)
	}))

	// prec.* outside branches() is a type error
	grammar(T).define<{ expr: number }>((g) => ({
		// @ts-expect-error PrecBranch is not a Parser or RuleBody
		expr: prec.left(
			1,
			g.tok("Num").map((t) => Number(t.text))
		)
	}))

	// branches() inside seq/alt (not whole rule body) is a type error
	grammar(T).define<{ expr: unknown }>((g) => ({
		// @ts-expect-error RuleBody is not a Parser
		expr: seq(g.tok("LParen"), branches(g.tok("Num")), g.tok("RParen"))
	}))
}

function compileNullabilityTypeChecks(): void {
	grammar(T).define<{
		ok1: readonly (Token<"Num"> | null)[]
		ok2: readonly number[]
		ok3: readonly [number, ...number[]]
		ok4: number | null
		ok5: readonly (readonly [Token<"Num"> | null, Token<"Ident">])[]
		ok6: readonly (Token<"Num"> | null)[]
		ok7: readonly (Token<"Num"> | Token<"Ident">)[]
		ok8: readonly (Token<"Num"> | number)[]
		ok9: readonly Token<"Num">[]
		rec: number
	}>((g) => {
		const num = g.tok("Num")
		const id = g.tok("Ident")
		const comma = g.tok("Comma")
		const optNum = opt(num)
		const succ = succeed(42)

		// ---- Negative compile-time tests (MUST fail tsc!) ----
		// @ts-expect-error many(opt(x)) is statically cyclic
		many(optNum)
		// @ts-expect-error many(succeed(v)) is statically cyclic
		many(succ)
		// @ts-expect-error many(many(x)) is statically cyclic
		many(many(num))
		// @ts-expect-error many1(opt(x)) is statically cyclic
		many1(optNum)
		// @ts-expect-error many1(succeed(v)) is statically cyclic
		many1(succ)
		// @ts-expect-error opt(opt(x)) has EmptyAmbiguity
		opt(optNum)
		// @ts-expect-error opt(succeed(v)) has EmptyAmbiguity
		opt(succ)
		// @ts-expect-error opt(many(x)) has EmptyAmbiguity
		opt(many(num))
		// @ts-expect-error sepBy(opt(x), opt(y)) is statically cyclic
		sepBy(optNum, opt(comma))
		// @ts-expect-error sepBy1(succeed(v), opt(y)) is statically cyclic
		sepBy1(succ, opt(comma))
		// @ts-expect-error many(seq(opt(x), opt(y))) is definitely nullable
		many(seq(optNum, opt(id)))
		// @ts-expect-error many(alt(x, opt(y))) is definitely nullable
		many(alt(num, opt(id)))
		// @ts-expect-error label preserves "nullable" so many(label(opt(x))) fails
		many(label(optNum, "n"))
		// @ts-expect-error hide preserves "nullable" so opt(hide(succeed(1))) fails
		opt(hide(succ))
		// @ts-expect-error map preserves "nullable" so many(opt(x).map(...)) fails
		many(optNum.map((v) => v))

		// ---- Positive tests (MUST pass tsc cleanly!) ----
		const p1 = sepBy(optNum, comma) // empty CSV cells!
		const p2 = many(g.ref("rec")) // recursive ref has Nullability
		const p3 = many1(g.ref("rec"))
		const p4 = opt(g.ref("rec"))
		const p5 = many(seq(optNum, id)) // SeqNull -> "nonempty"
		const p6 = many(between(g.tok("LParen"), optNum, g.tok("RParen"))) // SeqNull -> "nonempty"
		const p7 = many(alt(num, id)) // AltNull -> "nonempty"
		const p8 = many(alt(num, g.ref("rec"))) // AltNull -> Nullability
		const p9 = many(label(hide(num), "number")) // preserves "nonempty"

		// Check exact inferred parser nullabilities
		const _nNonEmpty: Parser<Token<"Num">, "nonempty"> = num
		const _nNullable: Parser<Token<"Num"> | null, "nullable"> = optNum
		const _nUnknown: Parser<number, Nullability> = g.ref("rec")
		void _nNonEmpty
		void _nNullable
		void _nUnknown

		return {
			ok1: p1,
			ok2: p2,
			ok3: p3,
			ok4: p4,
			ok5: p5,
			ok6: p6,
			ok7: p7,
			ok8: p8,
			ok9: p9,
			rec: num.map((t) => Number(t.text))
		}
	})
}

function compileCombinatorTypeChecks(): void {
	grammar(T).define<{
		tup: readonly [Token<"Num">, Token<"Plus">, Token<"Ident">]
		u: Token<"Num"> | Token<"Ident">
		sel:
			| { readonly kind: "let"; readonly name: string }
			| { readonly kind: "ret"; readonly n: number }
	}>((g) => {
		const tup = seq(g.tok("Num"), g.tok("Plus"), g.tok("Ident"))
		const u = alt(g.tok("Num"), g.tok("Ident"))

		const tagParser = alt(
			g.tok("Let").map(() => "let" as const),
			g.tok("Ret").map(() => "ret" as const)
		)
		const sel = select(tagParser, {
			let: g.tok("Ident").map((t) => ({ kind: "let" as const, name: t.text })),
			ret: g.tok("Num").map((t) => ({ kind: "ret" as const, n: Number(t.text) }))
		})

		// Missing case in select() is a type error
		// @ts-expect-error missing `ret` case in select()
		select(tagParser, {
			let: g.tok("Ident")
		})

		return { tup, u, sel }
	})
}

// DeterministicParseResult has NO Ambiguous variant (exhaustive 2-branch switch!)
function unwrapDeterministic(res: DeterministicParseResult<"Num", number>): number {
	switch (res._tag) {
		case "Parsed":
			return res.value
		case "Rejected":
			return -1
	}
}

describe("T-TYPES: static TypeScript type-level guarantees", () => {
	it("enforces ParseKind / SkipKind separation and token/rule checking", () => {
		type Spec = {
			readonly Num: RegExp
			readonly Space: { readonly pattern: RegExp; readonly skip: true }
		}
		type _PK = Assert<IsEqual<ParseKind<Spec>, "Num">>
		type _SK = Assert<IsEqual<SkipKind<Spec>, "Space">>
		const _checkPk: _PK = true
		const _checkSk: _SK = true
		expect(_checkPk && _checkSk).toBe(true)
		expect(typeof compileTokenAndRuleTypeChecks).toBe("function")
	})

	it("enforces 3-valued Kleene Nullability guards at tsc time", () => {
		expect(typeof compileNullabilityTypeChecks).toBe("function")
	})

	it("infers precise tuple, union, select, json.object, and DeterministicParseResult types", () => {
		expect(typeof compileCombinatorTypeChecks).toBe("function")

		// json.* type inference + runtime schema generation
		const PlanSchema = json.object(
			{
				steps: json.array(
					json.object({
						action: json.union(json.literal("search"), json.literal("edit"), json.literal("test")),
						target: json.string({ minLength: 1 })
					})
				),
				confidence: json.number({ minimum: 0, maximum: 1 }),
				note: json.string()
			},
			{ optional: ["note"] }
		)

		type Plan = typeof PlanSchema extends Parser<infer V, "nonempty"> ? V : never
		const validPlan: Plan = {
			steps: [{ action: "search", target: "foo" }],
			confidence: 0.9
		}
		const validPlanWithNote: Plan = {
			steps: [{ action: "edit", target: "bar" }],
			confidence: 1,
			note: "ok"
		}
		expect(validPlan.confidence).toBe(0.9)
		expect(validPlanWithNote.note).toBe("ok")

		// @ts-expect-error invalid optional key not in fields
		json.object({ a: json.number() }, { optional: ["nonexistent"] })

		const schemaObj = toJsonSchema(PlanSchema._jsonSchema)
		expect(schemaObj["type"]).toBe("object")
		expect(schemaObj["additionalProperties"]).toBe(false)
		expect(schemaObj["required"]).toEqual(["steps", "confidence"])

		expect(unwrapDeterministic({ _tag: "Parsed", value: 7, span: { start: 0, end: 1 } })).toBe(7)
	})
})
