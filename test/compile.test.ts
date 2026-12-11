import { describe, expect, it } from "vitest"
import { buildCompiledIR, certifyEntryDeterministic, evalBuild } from "../src/compile/pipeline.ts"
import { GrammarError, type Token } from "../src/errors.ts"
import { branches, grammar, prec } from "../src/grammar.ts"
import { eraseMap } from "../src/internal/erased.ts"
import { TESTING_CONFIG } from "../src/internal/testing.ts"
import { json, toJsonSchema } from "../src/json.ts"
import type {
	CompiledTokenMeta,
	ShadowedTokenInfo,
	TokenSet,
	TokenSetInternal
} from "../src/lex/types.ts"
import {
	alt,
	between,
	hide,
	label,
	many,
	many1,
	opt,
	select,
	sepBy,
	sepBy1,
	seq,
	succeed
} from "../src/parser.ts"

// ---- Lightweight self-contained mock TokenSet (zero dependency on src/tokens.ts) ----

interface MockTokDef {
	readonly skip?: true
	readonly constantString?: string
	readonly overlap?: true
	readonly display?: string
	readonly avoidInsert?: true
	readonly insertCost?: number
	readonly deleteCost?: number
}

interface MockTokenSetOptions {
	readonly shadowed?: readonly ShadowedTokenInfo[]
	readonly gluingPairs?: ReadonlyMap<string, string> // `${left}|${right}` -> witness
	readonly overlapGroups?: readonly (readonly string[])[]
}

function mockTokens<const K extends string, const SK extends string = never>(
	specs: Readonly<Record<K | SK, MockTokDef>>,
	options?: MockTokenSetOptions
): TokenSet<K, SK> {
	const parseTokens: CompiledTokenMeta[] = []
	const skipTokens: CompiledTokenMeta[] = []
	const allTokens: CompiledTokenMeta[] = []
	const kindToId = new Map<string, number>()
	const kinds: K[] = []
	const skipKinds: SK[] = []

	let declIndex = 0
	for (const name of Object.keys(specs)) {
		const spec = specs[name as K | SK]
		const isSkip = spec.skip === true
		const parseKindId = isSkip ? -1 : parseTokens.length
		const skipKindId = isSkip ? skipTokens.length : -1
		const avoidInsert = spec.avoidInsert === true
		const meta: CompiledTokenMeta = {
			declIndex,
			name,
			isSkip,
			parseKindId,
			skipKindId,
			overlap: spec.overlap === true,
			asciiCaseInsensitive: false,
			display: spec.display,
			avoidInsert,
			insertCost: spec.insertCost ?? (avoidInsert ? 6 : 2),
			deleteCost: spec.deleteCost ?? 2,
			ast: { tag: "Empty" },
			constantString: spec.constantString ?? null,
			individualDfaStates: 2,
			exprId: declIndex
		}
		allTokens.push(meta)
		if (isSkip) {
			skipTokens.push(meta)
			skipKinds.push(name as SK)
		} else {
			parseTokens.push(meta)
			kinds.push(name as K)
			kindToId.set(name, parseKindId)
		}
		declIndex++
	}

	const overlapKinds: (readonly number[] | null)[] | null =
		options?.overlapGroups !== undefined
			? options.overlapGroups.map((grp) => grp.map((name) => kindToId.get(name) ?? 0))
			: null

	const internal: TokenSetInternal = {
		allTokens,
		parseTokens,
		skipTokens,
		kindToId,
		classes: 1,
		byteClass: new Uint8Array(256),
		classRep: new Uint8Array(1),
		stateCount: 2,
		startState: 1,
		next: new Uint16Array(2),
		accept: new Int32Array([-1, -1]),
		overlapKinds,
		repsFree: true,
		shadowed: options?.shadowed ?? [],
		tokensOverlap: () => false,
		checkGluing: (a, b) => {
			const nameA = allTokens[a]?.name
			const nameB = allTokens[b]?.name
			if (nameA === undefined || nameB === undefined) return null
			const w = options?.gluingPairs?.get(`${nameA}|${nameB}`)
			return w !== undefined ? { witness: w } : null
		},
		checkRollbackHazard: () => null,
		pullLex: () => ({ ok: true, invalidSpan: null })
	}

	return {
		kinds,
		skipKinds,
		lex: () => ({ tokens: [], invalid: [], _lookahead: new Int32Array(0) }),
		relex: (prev) => ({
			result: prev,
			firstChangedToken: 0,
			oldChangedCount: 0,
			newChangedCount: 0
		}),
		_internal: internal
	}
}

function expectGrammarErrorTags(fn: () => unknown): readonly string[] {
	try {
		fn()
	} catch (err) {
		expect(err).toBeInstanceOf(GrammarError)
		if (err instanceof GrammarError) {
			return err.problems.map((p) => p._tag)
		}
	}
	throw new Error("Expected GrammarError to be thrown")
}

function makeTok<K extends string>(kind: K, text: string, start = 0): Token<K> {
	const bytes = new TextEncoder().encode(text)
	return {
		kind,
		span: { start, end: start + bytes.length },
		origin: "source",
		bytes,
		text
	}
}

// ============================================================================
// T-LOWER & IR Optimization & evalBuild
// ============================================================================

describe("T-LOWER: lowering, optimization, json.*, and evalBuild", () => {
	const T = mockTokens({
		Num: { avoidInsert: true, display: "number" },
		Ident: { avoidInsert: true, display: "identifier" },
		Plus: { constantString: "+", display: "'+'" },
		Minus: { constantString: "-", display: "'-'" },
		Star: { constantString: "*", display: "'*'" },
		Caret: { constantString: "^", display: "'^'" },
		Bang: { constantString: "!", display: "'!'" },
		LParen: { constantString: "(", display: "'('" },
		RParen: { constantString: ")", display: "')'" },
		Comma: { constantString: ",", display: "','" },
		Let: { constantString: "let" },
		Ret: { constantString: "return" },
		Space: { skip: true }
	})

	it("lowers all combinators and memoizes shared hidden combinators per owner", () => {
		const G = grammar(T).define<{
			start: unknown
		}>((g) => {
			const shared = opt(g.tok("Num"))
			return {
				start: seq(
					shared,
					shared,
					many(g.tok("Ident")),
					many1(g.tok("Num")),
					sepBy(g.tok("Ident"), g.tok("Comma")),
					sepBy1(g.tok("Num"), g.tok("Comma")),
					between(g.tok("LParen"), g.tok("Num"), g.tok("RParen")),
					label(g.tok("Plus"), "plus-op"),
					hide(g.tok("Minus")),
					succeed("ok")
				)
			}
		})

		const prevOpt = TESTING_CONFIG.enableOptimize
		TESTING_CONFIG.enableOptimize = false
		try {
			const ir = buildCompiledIR(G)
			const startId = ir.userRuleIds.get("start")!
			const startBranch = ir.branches[ir.rules[startId]!.branches[0]!]!
			// First two items point to the EXACT same memoized hidden rule for `shared`!
			const item0 = startBranch.items[0]!
			const item1 = startBranch.items[1]!
			expect(item0.tag).toBe("Ref")
			expect(item1.tag).toBe("Ref")
			if (item0.tag === "Ref" && item1.tag === "Ref") {
				expect(item0.rule).toBe(item1.rule)
			}
			// Label and Hide hidden rules exist with proper flags
			const labeled = ir.rules.filter((r) => r.label === "plus-op")
			const hidden = ir.rules.filter((r) => r.hidden)
			expect(labeled.length).toBe(1)
			expect(hidden.length).toBe(1)
		} finally {
			TESTING_CONFIG.enableOptimize = prevOpt
		}
	})

	it("lowers select() statically into disjoint paired branches with zero dead branches", () => {
		const G = grammar(T).define<{ stmt: unknown }>((g) => ({
			stmt: select(
				alt(
					g.tok("Let").map(() => "let" as const),
					g.tok("Ret").map(() => "ret" as const)
				),
				{
					let: seq(g.tok("Ident"), g.tok("Num")),
					ret: g.tok("Num")
				}
			)
		}))

		const ir = buildCompiledIR(G)
		const stmtId = ir.userRuleIds.get("stmt")!
		const stmtBranches = ir.rules[stmtId]!.branches
		expect(stmtBranches.length).toBe(2)
		expect(ir.fast.entryTier.get("stmt")).toBe("LL1_CLEAN")
		expect(certifyEntryDeterministic(ir, "stmt")).toBe("LL1")
	})

	it("applies all 4 IR optimizations (§4.4) when enabled and preserves toggle", () => {
		// 1. Succeed folding into Splice (exposes right-final slot for Leo) + Map(Map) fusion + Map(Tok)
		const G1 = grammar(T).define<{ r: number }>((g) => ({
			r: seq(
				g
					.tok("Num")
					.map((t) => Number(t.text))
					.map((n) => n * 2),
				succeed(10)
			).map(([a, b]) => a + b)
		}))

		const irOpt = buildCompiledIR(G1)
		const rId = irOpt.userRuleIds.get("r")!
		const b = irOpt.branches[irOpt.rules[rId]!.branches[0]!]!
		// Both Map(Tok) and succeed(10) folded out -> strictly 1 item [Tok(Num)]!
		expect(b.items.length).toBe(1)
		expect(b.items[0]!.tag).toBe("Tok")
		if (b.items[0]!.tag === "Tok") {
			expect(b.items[0]!.mapFn).not.toBeNull()
			const tok = makeTok("Num", "7")
			const mappedTok = b.items[0]!.mapFn!(tok, tok.span)
			expect(mappedTok).toBe(14)
			const val = evalBuild(b.build, [mappedTok], tok.span)
			expect(val).toBe(24)
		}

		// 2. Transparent prefix left-factoring promotes alt(seq(Ident, LParen, RParen), Ident) to LL1_CLEAN!
		const G2 = grammar(T).define<{ atom: string }>((g) => ({
			atom: alt(
				seq(g.tok("Ident"), g.tok("LParen"), g.tok("RParen")).map(([id]) => `call:${id.text}`),
				g.tok("Ident").map((id) => `var:${id.text}`),
				g.tok("Num").map((n) => `num:${n.text}`)
			)
		}))

		const irFactored = buildCompiledIR(G2)
		expect(irFactored.fast.entryTier.get("atom")).toBe("LL1_CLEAN")
		expect(certifyEntryDeterministic(irFactored, "atom")).toBe("LL1")

		// Verify FactorTail / ApplyFactor reconstruct exact values and spans
		const atomRule = irFactored.rules[irFactored.userRuleIds.get("atom")!]!
		const factoredBranch = irFactored.branches[atomRule.branches[0]!]!
		expect(factoredBranch.build.tag).toBe("ApplyFactor")
		const tailItem = factoredBranch.items[1]!
		expect(tailItem.tag).toBe("Ref")
		if (tailItem.tag === "Ref") {
			const tailRule = irFactored.rules[tailItem.rule]!
			const callTailBranch = irFactored.branches[tailRule.branches[0]!]!
			const varTailBranch = irFactored.branches[tailRule.branches[1]!]!
			const idTok = makeTok("Ident", "foo", 0)
			const lpTok = makeTok("LParen", "(", 3)
			const rpTok = makeTok("RParen", ")", 4)

			const callCarrier = evalBuild(callTailBranch.build, [lpTok, rpTok], { start: 3, end: 5 })
			expect(evalBuild(factoredBranch.build, [idTok, callCarrier], { start: 0, end: 5 })).toBe(
				"call:foo"
			)

			const varCarrier = evalBuild(varTailBranch.build, [], { start: 3, end: 3 })
			expect(evalBuild(factoredBranch.build, [idTok, varCarrier], { start: 0, end: 3 })).toBe(
				"var:foo"
			)
		}

		// With enableOptimize = false, G2 is NOT LL1_CLEAN (two branches start with Ident)
		const prev = TESTING_CONFIG.enableOptimize
		TESTING_CONFIG.enableOptimize = false
		try {
			const irUnopt = buildCompiledIR(G2)
			expect(irUnopt.fast.entryTier.get("atom")).toBe("GENERAL")
			expect(certifyEntryDeterministic(irUnopt, "atom")).toBe("SLR1")
		} finally {
			TESTING_CONFIG.enableOptimize = prev
		}
	})

	it("evaluates all Build variants accurately (Lists, Inline, Splice, SelectLast)", () => {
		const sp = { start: 0, end: 5 }
		const l1 = evalBuild({ tag: "ListOne" }, ["a"], sp)
		const l2 = evalBuild({ tag: "ListSnoc" }, [l1, "b"], sp)
		const l3 = evalBuild({ tag: "ListSnocSep" }, [l2, ",", "c"], sp)
		expect(evalBuild({ tag: "ListFinalize" }, [l3], sp)).toEqual(["a", "b", "c"])

		const inlined = evalBuild(
			{
				tag: "Inline",
				outer: {
					tag: "Map",
					inner: { tag: "Tuple" },
					fn: eraseMap<readonly [string, readonly [number, number]], string>(
						([k, [x, y]]) => `${k}:${x + y}`
					)
				},
				slotIndex: 1,
				inner: { tag: "Tuple" },
				innerArity: 2
			},
			["sum", 3, 4],
			sp
		)
		expect(inlined).toBe("sum:7")
		expect(evalBuild({ tag: "SelectLast" }, ["tagVal", 99], sp)).toBe(99)
	})

	it("lowers json.* schemas into LL1_CLEAN IR and emits strict RFC 8259 JSON Schema", () => {
		const JsonT = mockTokens({
			LBrace: { constantString: "{" },
			RBrace: { constantString: "}" },
			LBracket: { constantString: "[" },
			RBracket: { constantString: "]" },
			Colon: { constantString: ":" },
			Comma: { constantString: "," },
			String: {},
			Number: {},
			True: { constantString: "true" },
			False: { constantString: "false" },
			Null: { constantString: "null" },
			Ws: { skip: true }
		})

		const ItemSchema = json.object(
			{
				kind: json.union(json.literal("add"), json.literal("del")),
				name: json.string({ minLength: 1, maxLength: 64, pattern: /^[a-z]+$/u }),
				count: json.integer({ minimum: 0, maximum: 100 }),
				ratio: json.number({ exclusiveMinimum: 0, exclusiveMaximum: 1 }),
				tags: json.array(json.string(), { minItems: 1, maxItems: 5 }),
				flag: json.boolean(),
				empty: json.null()
			},
			{ optional: ["empty"] }
		)

		const schema = toJsonSchema(ItemSchema._jsonSchema)
		expect(schema).toEqual({
			type: "object",
			properties: {
				kind: { anyOf: [{ const: "add" }, { const: "del" }] },
				name: { type: "string", pattern: "^[a-z]+$", minLength: 1, maxLength: 64 },
				count: { type: "integer", minimum: 0, maximum: 100 },
				ratio: { type: "number", exclusiveMinimum: 0, exclusiveMaximum: 1 },
				tags: { type: "array", items: { type: "string" }, minItems: 1, maxItems: 5 },
				flag: { type: "boolean" },
				empty: { type: "null" }
			},
			required: ["kind", "name", "count", "ratio", "tags", "flag"],
			additionalProperties: false
		})

		const G = grammar(JsonT).define<{ root: unknown }>(() => ({
			root: ItemSchema
		}))
		const ir = buildCompiledIR(G)
		expect(ir.jsonRootSchemas.get("root")).toBe(ItemSchema._jsonSchema)
		expect(ir.fast.entryTier.get("root")).toBe("LL1_CLEAN")
		expect(certifyEntryDeterministic(ir, "root")).toBe("LL1")
	})
})

// ============================================================================
// T-ANALYSIS: references, cycles, productivity, options, default warnings
// ============================================================================

describe("T-ANALYSIS: static checks and default warnings", () => {
	const T = mockTokens(
		{
			A: { constantString: "a" },
			B: { constantString: "b" },
			C: { constantString: "c" },
			Ret: { constantString: "return" },
			Ident: {},
			Shadowed: {}
		},
		{
			shadowed: [{ kind: "Shadowed", shadowedBy: "Ident" }],
			gluingPairs: new Map([["Ret|Ident", "returnx"]])
		}
	)

	it("collects ALL reference, label, and option errors in one GrammarError", () => {
		const OtherG = grammar(T).define<{ foreign: unknown }>((g) => ({
			foreign: g.tok("A")
		}))
		void OtherG

		// Capture a foreign ref parser from another grammar instance
		let foreignRef: ReturnType<
			Parameters<Parameters<ReturnType<typeof grammar<"A">>["define"]>[0]>[0]["ref"]
		> | null = null
		grammar(T).define<{ x: unknown }>((g) => {
			foreignRef = g.ref("x") as never
			return { x: g.tok("A") }
		})

		const BadG = grammar(T).define<{ start: unknown }>(
			(g) => ({
				start: seq(
					g.tok("UnknownTok" as "A"),
					g.ref("NoSuchRule" as "start"),
					foreignRef!,
					label(g.tok("A"), "")
				)
			}),
			{ labels: { start: "" } }
		)

		const tags = expectGrammarErrorTags(() => buildCompiledIR(BadG, { maxCandidates: 1 }))
		expect(tags).toContain("UnknownTokenKind")
		expect(tags).toContain("UndefinedRule")
		expect(tags).toContain("ForeignRule")
		expect(tags).toContain("EmptyLabel")
		expect(tags).toContain("InvalidMaxCandidates")
	})

	it("rejects direct, indirect, nullable-prefix, and many(nullable) CyclicDerivation", () => {
		// Direct self-cycle: a -> a
		const Direct = grammar(T).define<{ a: unknown }>((g) => ({
			a: alt(g.ref("a"), g.tok("A"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(Direct))).toContain("CyclicDerivation")

		// Mutual cycle: a -> b, b -> opt(A) a
		const Mutual = grammar(T).define<{ a: unknown; b: unknown }>((g) => ({
			a: alt(g.ref("b"), g.tok("A")),
			b: seq(opt(g.tok("B")), g.ref("a"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(Mutual))).toContain("CyclicDerivation")

		// Runtime-detected cycle through recursive nullable ref: many(g.ref("empty"))
		const ManyNullable = grammar(T).define<{ s: unknown; empty: unknown }>((g) => ({
			s: many(g.ref("empty")),
			empty: opt(g.tok("A"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(ManyNullable))).toContain(
			"CyclicDerivation"
		)
	})

	it("rejects UnproductiveRule (direct, mutual, and notFollowedBy-induced)", () => {
		const UnprodDirect = grammar(T).define<{ a: unknown }>((g) => ({
			a: seq(g.tok("A"), g.ref("a"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(UnprodDirect))).toContain(
			"UnproductiveRule"
		)

		const UnprodMutual = grammar(T).define<{ a: unknown; b: unknown }>((g) => ({
			a: seq(g.tok("A"), g.ref("b")),
			b: seq(g.tok("B"), g.ref("a"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(UnprodMutual))).toContain(
			"UnproductiveRule"
		)

		// notFollowedBy kills the only derivation!
		const UnprodNfb = grammar(T).define<{ s: unknown }>((g) => ({
			s: seq(g.notFollowedBy(g.tok("A"), "B"), g.tok("B"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(UnprodNfb))).toContain("UnproductiveRule")
	})

	it("emits EmptyAmbiguity, UnreferencedRule, ShadowedToken, and TokenGluingHazard warnings", () => {
		const G = grammar(T).define<{
			main: unknown
			ambigEmpty: unknown
			dead: unknown
		}>((g) => ({
			main: seq(g.tok("Ret"), g.tok("Ident"), g.ref("ambigEmpty")),
			ambigEmpty: alt(opt(g.tok("A")), opt(g.tok("B"))),
			dead: g.tok("C")
		}))

		const ir = buildCompiledIR(G)
		const wTags = ir.warnings.map((w) => w._tag)
		expect(wTags).toContain("EmptyAmbiguity")
		expect(wTags).toContain("UnreferencedRule")
		expect(wTags).toContain("ShadowedToken")
		expect(wTags).toContain("TokenGluingHazard")

		const gluing = ir.warnings.find((w) => w._tag === "TokenGluingHazard")
		expect(gluing).toEqual({
			_tag: "TokenGluingHazard",
			left: "Ret",
			right: "Ident",
			witness: "returnx"
		})
		const unref = ir.warnings.find((w) => w._tag === "UnreferencedRule")
		expect(unref).toEqual({ _tag: "UnreferencedRule", rule: "dead" })
	})

	it("disables leoAllowed on rules owned by a user rule with a resolver", () => {
		const G = grammar(T).define<{ resolved: unknown; plain: unknown }>(
			(g) => ({
				resolved: alt(seq(g.tok("A"), g.ref("resolved")), g.tok("A")),
				plain: alt(seq(g.tok("B"), g.ref("plain")), g.tok("B"))
			}),
			{
				resolve: {
					resolved: ([first]) => first
				}
			}
		)

		const ir = buildCompiledIR(G)
		expect(ir.leoAllowed[ir.userRuleIds.get("resolved")!]).toBe(0)
		expect(ir.leoAllowed[ir.userRuleIds.get("plain")!]).toBe(1)
	})
})

// ============================================================================
// T-PREC-ERRORS & Precedence DAG / Cliques / Asymmetric / Indexed Forbid (§6)
// ============================================================================

describe("T-PREC-ERRORS & §6 precedence state compilation", () => {
	const T = mockTokens({
		Num: {},
		Ident: {},
		Plus: { constantString: "+" },
		Minus: { constantString: "-" },
		Star: { constantString: "*" },
		Caret: { constantString: "^" },
		Bang: { constantString: "!" },
		Amp: { constantString: "&" },
		EqEq: { constantString: "==" },
		Eq: { constantString: "=" },
		QMark: { constantString: "?" },
		Colon: { constantString: ":" },
		Let: { constantString: "let" },
		In: { constantString: "in" },
		If: { constantString: "if" },
		Cond: {},
		Then: { constantString: "then" },
		Else: { constantString: "else" },
		Semi: { constantString: ";" },
		LParen: { constantString: "(" },
		RParen: { constantString: ")" }
	})

	it("rejects every invalid precedence, DAG, forbid, and clique configuration", () => {
		// PrecLevelNotFinite
		const GInf = grammar(T).define<{ e: unknown }>((g) => ({
			e: branches(
				prec.left(Number.POSITIVE_INFINITY, seq(g.ref("e"), g.tok("Plus"), g.ref("e"))),
				g.tok("Num")
			)
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(GInf))).toContain("PrecLevelNotFinite")

		// PrecOnClosedBranch
		const GClosed = grammar(T).define<{ e: unknown }>((g) => ({
			e: branches(prec.left(1, g.tok("Num")))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(GClosed))).toContain("PrecOnClosedBranch")

		// UnannotatedOperatorBranch
		const GUnann = grammar(T).define<{ e: unknown }>((g) => ({
			e: branches(
				prec.left(1, seq(g.ref("e"), g.tok("Plus"), g.ref("e"))),
				seq(g.ref("e"), g.tok("Star"), g.ref("e")),
				g.tok("Num")
			)
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(GUnann))).toContain(
			"UnannotatedOperatorBranch"
		)

		// PrecAssocShape: left on prefix & right on postfix
		const GShape = grammar(T).define<{ e: unknown }>((g) => ({
			e: branches(
				prec.left(1, seq(g.tok("Minus"), g.ref("e"))),
				prec.right(2, seq(g.ref("e"), g.tok("Bang"))),
				g.tok("Num")
			)
		}))
		const shapeTags = expectGrammarErrorTags(() => buildCompiledIR(GShape))
		expect(shapeTags.filter((t) => t === "PrecAssocShape").length).toBe(2)

		// PrecMixedAssoc
		const GMixedAssoc = grammar(T).define<{ e: unknown }>((g) => ({
			e: branches(
				prec.left(1, seq(g.ref("e"), g.tok("Plus"), g.ref("e"))),
				prec.right(1, seq(g.ref("e"), g.tok("Minus"), g.ref("e"))),
				g.tok("Num")
			)
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(GMixedAssoc))).toContain("PrecMixedAssoc")

		// PrecUnknownGroup
		const GUnknownGroup = grammar(T).define<{ e: unknown }>(
			(g) => ({
				e: branches(prec.group("missing", seq(g.ref("e"), g.tok("Plus"), g.ref("e"))), g.tok("Num"))
			}),
			{ precedence: { e: { groups: { add: { assoc: "left" } } } } }
		)
		expect(expectGrammarErrorTags(() => buildCompiledIR(GUnknownGroup))).toContain(
			"PrecUnknownGroup"
		)

		// PrecDagCycle
		const GCyclicDag = grammar(T).define<{ e: unknown }>(
			(g) => ({
				e: branches(
					prec.group("a", seq(g.ref("e"), g.tok("Plus"), g.ref("e"))),
					prec.group("b", seq(g.ref("e"), g.tok("Star"), g.ref("e"))),
					g.tok("Num")
				)
			}),
			{
				precedence: {
					e: {
						groups: {
							a: { assoc: "left", tighterThan: ["b"] },
							b: { assoc: "left", tighterThan: ["a"] }
						}
					}
				}
			}
		)
		expect(expectGrammarErrorTags(() => buildCompiledIR(GCyclicDag))).toContain("PrecDagCycle")

		// PrecMixedNumericAndDag
		const GMixedDag = grammar(T).define<{ e: unknown }>(
			(g) => ({
				e: branches(
					prec.left(1, seq(g.ref("e"), g.tok("Plus"), g.ref("e"))),
					prec.group("mul", seq(g.ref("e"), g.tok("Star"), g.ref("e"))),
					g.tok("Num")
				)
			}),
			{ precedence: { e: { groups: { mul: { assoc: "left" } } } } }
		)
		expect(expectGrammarErrorTags(() => buildCompiledIR(GMixedDag))).toContain(
			"PrecMixedNumericAndDag"
		)

		// UnknownForbidTag
		const GUnknownForbid = grammar(T).define<{ s: unknown }>((g) => ({
			s: branches(seq(g.tok("If"), g.ref("s", { forbid: ["Nonexistent"] })), g.tok("Num"))
		}))
		expect(expectGrammarErrorTags(() => buildCompiledIR(GUnknownForbid))).toContain(
			"UnknownForbidTag"
		)

		// InvalidClique (duplicate & rule in multiple cliques)
		const GBadClique = grammar(T).define<{ a: unknown; b: unknown }>(
			(g) => ({
				a: g.tok("Num"),
				b: g.tok("Ident")
			}),
			{ cliques: [["a", "b"], ["b"]] }
		)
		expect(expectGrammarErrorTags(() => buildCompiledIR(GBadClique))).toContain("InvalidClique")
	})

	it("compiles partial-order DAGs (reject vs ambiguous), asymmetric ternary, cliques, and deepRight forbid", () => {
		// 1. Partial-order DAG: bitAnd || eq
		const buildDagGrammar = (incomparable: "reject" | "ambiguous") =>
			grammar(T).define<{ e: unknown }>(
				(g) => ({
					e: branches(
						prec.group("add", seq(g.ref("e"), g.tok("Plus"), g.ref("e"))),
						prec.group("bitAnd", seq(g.ref("e"), g.tok("Amp"), g.ref("e"))),
						prec.group("eq", seq(g.ref("e"), g.tok("EqEq"), g.ref("e"))),
						g.tok("Num")
					)
				}),
				{
					precedence: {
						e: {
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

		const irReject = buildCompiledIR(buildDagGrammar("reject"))
		const eReject = irReject.userRuleIds.get("e")!
		const bBitAnd = irReject.rules[eReject]!.branches[1]!
		const bEq = irReject.rules[eReject]!.branches[2]!
		// In bitAnd's right corner state, eq must NOT be admitted!
		const bitAndRightSite = irReject.branches[bBitAnd]!.items[2]!
		expect(bitAndRightSite.tag).toBe("Ref")
		if (bitAndRightSite.tag === "Ref") {
			const childState = irReject.transitions[bitAndRightSite.site]![0]!
			const adm = irReject.admitted[irReject.ruleStateOffset[eReject]! + childState]!
			expect(adm).not.toContain(bEq)
		}
		// Under incomparable: "reject", DAG is PRATT_CLEAN and deterministic!
		expect(irReject.fast.entryTier.get("e")).toBe("PRATT_CLEAN")
		expect(certifyEntryDeterministic(irReject, "e")).toBe("LL1_PRATT")

		// Under incomparable: "ambiguous", bitAnd's right corner STILL admits eq -> NOT PRATT_CLEAN and NOT deterministic!
		const irAmbig = buildCompiledIR(buildDagGrammar("ambiguous"))
		const eAmbig = irAmbig.userRuleIds.get("e")!
		const bBitAndA = irAmbig.rules[eAmbig]!.branches[1]!
		const bEqA = irAmbig.rules[eAmbig]!.branches[2]!
		const bitAndRightSiteA = irAmbig.branches[bBitAndA]!.items[2]!
		if (bitAndRightSiteA.tag === "Ref") {
			const childState = irAmbig.transitions[bitAndRightSiteA.site]![0]!
			const adm = irAmbig.admitted[irAmbig.ruleStateOffset[eAmbig]! + childState]!
			expect(adm).toContain(bEqA)
		}
		expect(irAmbig.fast.entryTier.get("e")).toBe("GENERAL")
		expect(certifyEntryDeterministic(irAmbig, "e")).toBeNull()

		// 2. Asymmetric ternary: a ? b : c = d vs a = b ? c : d
		const GTernary = grammar(T).define<{ e: unknown }>(
			(g) => ({
				e: branches(
					prec.group("assign", seq(g.ref("e"), g.tok("Eq"), g.ref("e"))),
					prec.asymmetric(
						{ left: "cond", right: "assign" },
						seq(g.ref("e"), g.tok("QMark"), g.ref("e"), g.tok("Colon"), g.ref("e"))
					),
					g.tok("Ident")
				)
			}),
			{
				precedence: {
					e: {
						groups: {
							cond: { assoc: "right", tighterThan: ["assign"] },
							assign: { assoc: "right" }
						}
					}
				}
			}
		)
		const irTern = buildCompiledIR(GTernary)
		const eTern = irTern.userRuleIds.get("e")!
		const bAssign = irTern.rules[eTern]!.branches[0]!
		const bTern = irTern.rules[eTern]!.branches[1]!
		const ternLeftItem = irTern.branches[bTern]!.items[0]!
		const ternRightItem = irTern.branches[bTern]!.items[4]!
		// Left corner of ternary (cond) MUST forbid assign; right corner (assign, right-assoc) MUST admit assign!
		if (ternLeftItem.tag === "Ref") {
			const st = irTern.transitions[ternLeftItem.site]![0]!
			expect(irTern.admitted[irTern.ruleStateOffset[eTern]! + st]).not.toContain(bAssign)
		}
		if (ternRightItem.tag === "Ref") {
			const st = ternRightItem.site < 0 ? 0 : irTern.transitions[ternRightItem.site]![0]!
			expect(irTern.admitted[irTern.ruleStateOffset[eTern]! + st]).toContain(bAssign)
		}
		expect(certifyEntryDeterministic(irTern, "e")).not.toBeNull()

		// 3. Operator clique: Expr & LetExpr (1 + let x = 2 in 3 + 4)
		const GClique = grammar(T).define<{ expr: unknown; letExpr: unknown }>(
			(g) => ({
				expr: branches(
					prec.left(1, seq(g.ref("expr"), g.tok("Plus"), g.ref("expr"))),
					g.ref("letExpr"),
					g.tok("Num")
				),
				letExpr: branches(
					prec.right(
						0,
						seq(
							g.tok("Let"),
							g.tok("Ident"),
							g.tok("Eq"),
							g.ref("expr"),
							g.tok("In"),
							g.ref("expr")
						)
					)
				)
			}),
			{ cliques: [["expr", "letExpr"]] }
		)
		const irClique = buildCompiledIR(GClique)
		const exprId = irClique.userRuleIds.get("expr")!
		const letId = irClique.userRuleIds.get("letExpr")!
		const bPlus = irClique.rules[exprId]!.branches[0]!
		const bUnitLet = irClique.rules[exprId]!.branches[1]!
		const bLetBody = irClique.rules[letId]!.branches[0]!
		// Left child of Plus has rMask forbidding level 0 (letExpr); unit transfer expr -> letExpr MUST propagate it!
		const plusLeft = irClique.branches[bPlus]!.items[0]!
		const unitTransfer = irClique.branches[bUnitLet]!.items[0]!
		expect(plusLeft.tag === "Ref" && unitTransfer.tag === "Ref").toBe(true)
		if (plusLeft.tag === "Ref" && unitTransfer.tag === "Ref") {
			const exprLeftState = irClique.transitions[plusLeft.site]![0]!
			expect(irClique.admitted[irClique.ruleStateOffset[exprId]! + exprLeftState]).not.toContain(
				bUnitLet
			)
			const letState = irClique.transitions[unitTransfer.site]![exprLeftState]!
			const letAdm = irClique.admitted[irClique.ruleStateOffset[letId]! + letState]!
			expect(letAdm).not.toContain(bLetBody)
		}

		// 4. Indexed forbid with deepRight for dangling-else
		const GForbidElse = grammar(T).define<{ stmt: unknown }>((g) => ({
			stmt: branches(
				seq(
					g.tok("If"),
					g.tok("Cond"),
					g.tok("Then"),
					g.ref("stmt", { forbid: ["IfNoElse"], forbidMode: "deepRight" }),
					g.tok("Else"),
					g.ref("stmt")
				),
				prec.tagged("IfNoElse", seq(g.tok("If"), g.tok("Cond"), g.tok("Then"), g.ref("stmt"))),
				g.tok("Num")
			)
		}))
		const irForbid = buildCompiledIR(GForbidElse)
		const stmtF = irForbid.userRuleIds.get("stmt")!
		const bIfElse = irForbid.rules[stmtF]!.branches[0]!
		const bIfNoElse = irForbid.rules[stmtF]!.branches[1]!
		const thenItem = irForbid.branches[bIfElse]!.items[3]!
		const elseItem = irForbid.branches[bIfElse]!.items[5]!
		expect(thenItem.tag === "Ref" && elseItem.tag === "Ref").toBe(true)
		if (thenItem.tag === "Ref" && elseItem.tag === "Ref") {
			const restrictedState = irForbid.transitions[thenItem.site]![0]!
			expect(irForbid.admitted[irForbid.ruleStateOffset[stmtF]! + restrictedState]).not.toContain(
				bIfNoElse
			)
			// Right spine of IfElse MUST propagate restrictedState (forbidding deep IfNoElse too!)
			const deepRightState = irForbid.transitions[elseItem.site]![restrictedState]!
			expect(irForbid.admitted[irForbid.ruleStateOffset[stmtF]! + deepRightState]).not.toContain(
				bIfNoElse
			)
		}
		// Matched/unmatched dangling-else via deepRight forbid is provably SLR(1) unambiguous!
		expect(certifyEntryDeterministic(irForbid, "stmt")).toBe("SLR1")
	})
})

// ============================================================================
// §6.4 Finite-State `notFollowedBy` Specialization
// ============================================================================

describe("§6.4 compile-time finite-state notFollowedBy specialization", () => {
	const T = mockTokens({
		If: { constantString: "if" },
		Cond: {},
		Then: { constantString: "then" },
		Else: { constantString: "else" },
		Atom: {},
		Semi: { constantString: ";" },
		Num: {},
		Plus: { constantString: "+" },
		Star: { constantString: "*" },
		A: { constantString: "a" },
		B: { constantString: "b" },
		C: { constantString: "c" }
	})

	it("specializes dangling-else into pure CFG states and leaves unaffected Pratt rules untouched", () => {
		const G = grammar(T).define<{ stmt: unknown; expr: unknown }>((g) => ({
			stmt: alt(
				seq(g.tok("If"), g.ref("expr"), g.tok("Then"), g.ref("stmt"), g.tok("Else"), g.ref("stmt")),
				g.notFollowedBy(seq(g.tok("If"), g.ref("expr"), g.tok("Then"), g.ref("stmt")), "Else"),
				g.tok("Atom")
			),
			expr: branches(
				prec.left(1, seq(g.ref("expr"), g.tok("Plus"), g.ref("expr"))),
				prec.left(2, seq(g.ref("expr"), g.tok("Star"), g.ref("expr"))),
				g.tok("Num")
			)
		}))

		const ir = buildCompiledIR(G)
		// Unaffected `expr` stays PRATT_CLEAN!
		expect(ir.fast.entryTier.get("expr")).toBe("PRATT_CLEAN")
		expect(certifyEntryDeterministic(ir, "expr")).toBe("LL1_PRATT")

		// Every branch of specialized IR has followForbid === 0n (100% pure CFG)
		for (const b of ir.branches) {
			expect(b.followForbid).toBe(0n)
		}

		// Find specialized Stmt rules (one for ef=0n and one for ef=Else)
		const stmtSpecRules = ir.rules.filter((r) => r.name === "stmt")
		expect(stmtSpecRules.length).toBeGreaterThanOrEqual(3) // entry + ef=0n + ef=Else

		// Check that before `Else` in IfElse, the `then` Stmt ONLY targets ef=0n (never ef=Else)
		const stmtEfElseIds = new Set(
			stmtSpecRules
				.filter((r) => (ir.rsLabel[ir.ruleStateOffset[r.id]!] ?? "").includes("ef=Else"))
				.map((r) => r.id)
		)
		expect(stmtEfElseIds.size).toBe(1)

		for (const r of stmtSpecRules) {
			for (const bid of r.branches) {
				const b = ir.branches[bid]!
				if (b.items.length === 6) {
					const thenStmtItem = b.items[3]!
					expect(thenStmtItem.tag).toBe("Ref")
					if (thenStmtItem.tag === "Ref") {
						expect(stmtEfElseIds.has(thenStmtItem.rule)).toBe(false)
					}
				}
			}
		}
	})

	it("propagates forbidFirst through nullable rules and avoids 2^k blowup on statement sequences", () => {
		// Nullable pass-through: S -> A B C, A = a.notFollowedBy(c), B = opt(b), C = c
		// On "a c", B matches epsilon so A is immediately followed by c -> pruned!
		const GNull = grammar(T).define<{ s: unknown; a: unknown; b: unknown }>((g) => ({
			s: seq(g.ref("a"), g.ref("b"), g.tok("C")),
			a: g.notFollowedBy(g.tok("A"), "C"),
			b: opt(g.tok("B"))
		}))

		const irNull = buildCompiledIR(GNull)
		const sId = irNull.userRuleIds.get("s")!
		const sRule = irNull.rules[sId]!
		expect(sRule.branches.length).toBe(1)
		const sBranch = irNull.branches[sRule.branches[0]!]!
		const bItem = sBranch.items[1]!
		expect(bItem.tag).toBe("Ref")
		if (bItem.tag === "Ref") {
			// Specialized `b` inside `s` MUST NOT be nullable (the epsilon branch was pruned before C!)
			const bRs = irNull.ruleStateOffset[bItem.rule]!
			expect(irNull.nullable[bRs]).toBe(0)
		}

		// Sequence of 6 Stmts separated by Semi must NOT create 2^6 = 64 branches!
		const GSeq = grammar(T).define<{ prog: unknown; stmt: unknown }>((g) => ({
			prog: seq(
				g.ref("stmt"),
				g.tok("Semi"),
				g.ref("stmt"),
				g.tok("Semi"),
				g.ref("stmt"),
				g.tok("Semi"),
				g.ref("stmt"),
				g.tok("Semi"),
				g.ref("stmt"),
				g.tok("Semi"),
				g.ref("stmt")
			),
			stmt: alt(
				seq(g.tok("If"), g.tok("Cond"), g.tok("Then"), g.ref("stmt"), g.tok("Else"), g.ref("stmt")),
				g.notFollowedBy(seq(g.tok("If"), g.tok("Cond"), g.tok("Then"), g.ref("stmt")), "Else"),
				g.tok("Atom")
			)
		}))
		const irSeq = buildCompiledIR(GSeq)
		const progId = irSeq.userRuleIds.get("prog")!
		expect(irSeq.rules[progId]!.branches.length).toBeLessThanOrEqual(2)
	})
})

// ============================================================================
// §5.3 Knuth Shortest-Derivation Repair Tables & §5.4 Determinism Certification
// ============================================================================

describe("§5.3 Knuth repair tables & T-CERTIFY determinism certification", () => {
	it("computes exact Knuth minRuleCost, minRuleBranch, minSuffixCost, and minDistToShift", () => {
		const T = mockTokens({
			Num: { avoidInsert: true }, // insertCost = 6
			Semi: { constantString: ";" }, // insertCost = 2
			LParen: { constantString: "(" }, // insertCost = 2
			RParen: { constantString: ")" }, // insertCost = 2
			Cheap: { insertCost: 1 } // insertCost = 1
		})

		const G = grammar(T).define<{ stmt: unknown; expr: unknown }>((g) => ({
			stmt: seq(g.ref("expr"), g.tok("Semi")),
			expr: alt(
				seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")), // cost = 2 + 1 + 2 = 5
				g.tok("Num"), // cost = 6
				g.tok("Cheap") // cost = 1 (cheapest!)
			)
		}))

		const ir = buildCompiledIR(G)
		const exprId = ir.userRuleIds.get("expr")!
		const stmtId = ir.userRuleIds.get("stmt")!
		const exprRs = ir.ruleStateOffset[exprId]!
		const stmtRs = ir.ruleStateOffset[stmtId]!

		expect(ir.repair.minRuleCost[exprRs]).toBe(1) // Cheap
		expect(ir.repair.minRuleBranch[exprRs]).toBe(ir.rules[exprId]!.branches[2])
		expect(ir.repair.minRuleCost[stmtRs]).toBe(3) // Cheap(1) + Semi(2)

		// Check minSuffixCost on stmt: dot 0 -> 3, dot 1 (before Semi) -> 2, dot 2 (End) -> 0
		const stmtBranch = ir.branches[ir.rules[stmtId]!.branches[0]!]!
		expect(ir.repair.minSuffixCost[ir.slotStateOffset[stmtBranch.firstSlot + 0]!]).toBe(3)
		expect(ir.repair.minSuffixCost[ir.slotStateOffset[stmtBranch.firstSlot + 1]!]).toBe(2)
		expect(ir.repair.minSuffixCost[ir.slotStateOffset[stmtBranch.firstSlot + 2]!]).toBe(0)

		// Check minDistToShift at stmt dot 0:
		// - Shifting Cheap: 0 (first token of expr)
		// - Shifting Num: 0 (first token of expr)
		// - Shifting Semi: 1 (insert Cheap to complete expr, then shift Semi!)
		// - Shifting RParen: 3 (insert LParen(2) + Cheap(1), then shift RParen inside expr!)
		const slot0Off = ir.slotStateOffset[stmtBranch.firstSlot + 0]! * ir.numKinds
		const kCheap = ir.tokens.kindToId.get("Cheap")!
		const kNum = ir.tokens.kindToId.get("Num")!
		const kSemi = ir.tokens.kindToId.get("Semi")!
		const kRParen = ir.tokens.kindToId.get("RParen")!
		expect(ir.repair.minDistToShift[slot0Off + kCheap]).toBe(0)
		expect(ir.repair.minDistToShift[slot0Off + kNum]).toBe(0)
		expect(ir.repair.minDistToShift[slot0Off + kSemi]).toBe(1)
		expect(ir.repair.minDistToShift[slot0Off + kRParen]).toBe(3)
	})

	it("certifies LL1 (JSON), LL1_PRATT (Calc), SLR1, canonical LR1, and rejects ambiguous / overlap / resolver", () => {
		// 1. JSON (RFC 8259) -> LL1_CLEAN & "LL1"
		const JsonT = mockTokens({
			LBrace: { constantString: "{" },
			RBrace: { constantString: "}" },
			LBracket: { constantString: "[" },
			RBracket: { constantString: "]" },
			Colon: { constantString: ":" },
			Comma: { constantString: "," },
			Str: {},
			Num: {},
			True: { constantString: "true" },
			False: { constantString: "false" },
			Null: { constantString: "null" }
		})
		const JsonG = grammar(JsonT).define<{ value: unknown; pair: unknown }>((g) => ({
			value: alt(
				g.tok("Str"),
				g.tok("Num"),
				g.tok("True"),
				g.tok("False"),
				g.tok("Null"),
				between(g.tok("LBracket"), sepBy(g.ref("value"), g.tok("Comma")), g.tok("RBracket")),
				between(g.tok("LBrace"), sepBy(g.ref("pair"), g.tok("Comma")), g.tok("RBrace"))
			),
			pair: seq(g.tok("Str"), g.tok("Colon"), g.ref("value"))
		}))
		const jsonIr = buildCompiledIR(JsonG)
		expect(jsonIr.fast.entryTier.get("value")).toBe("LL1_CLEAN")
		expect(jsonIr.fast.ll1Lists.size).toBeGreaterThanOrEqual(2)
		expect(certifyEntryDeterministic(jsonIr, "value")).toBe("LL1")

		// 2. Calc (§3.8) -> PRATT_CLEAN & "LL1_PRATT"
		const CalcT = mockTokens({
			Num: { avoidInsert: true },
			Ident: { avoidInsert: true },
			Plus: { constantString: "+" },
			Minus: { constantString: "-" },
			Star: { constantString: "*" },
			Caret: { constantString: "^" },
			Bang: { constantString: "!" },
			LParen: { constantString: "(" },
			RParen: { constantString: ")" },
			Comma: { constantString: "," }
		})
		const CalcG = grammar(CalcT).define<{ expr: unknown; args: unknown }>((g) => ({
			expr: branches(
				prec.left(1, seq(g.ref("expr"), alt(g.tok("Plus"), g.tok("Minus")), g.ref("expr"))),
				prec.left(2, seq(g.ref("expr"), g.tok("Star"), g.ref("expr"))),
				prec.right(3, seq(g.tok("Minus"), g.ref("expr"))),
				prec.right(4, seq(g.ref("expr"), g.tok("Caret"), g.ref("expr"))),
				prec.left(5, seq(g.ref("expr"), g.tok("Bang"))),
				seq(g.tok("Ident"), g.tok("LParen"), g.ref("args"), g.tok("RParen")),
				seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")),
				g.tok("Num")
			),
			args: sepBy(g.ref("expr"), g.tok("Comma"))
		}))
		const calcIr = buildCompiledIR(CalcG)
		expect(calcIr.fast.entryTier.get("expr")).toBe("PRATT_CLEAN")
		expect(calcIr.fast.prattTables.has(calcIr.userRuleIds.get("expr")!)).toBe(true)
		expect(certifyEntryDeterministic(calcIr, "expr")).toBe("LL1_PRATT")

		// 3. Left-recursive non-LL1, non-Pratt -> SLR1
		const SlrG = grammar(CalcT).define<{ e: unknown; t: unknown }>((g) => ({
			e: alt(seq(g.ref("e"), g.tok("Plus"), g.ref("t")), g.ref("t")),
			t: g.tok("Num")
		}))
		const slrIr = buildCompiledIR(SlrG)
		expect(slrIr.fast.entryTier.get("e")).toBe("GENERAL")
		expect(certifyEntryDeterministic(slrIr, "e")).toBe("SLR1")

		// 4. Classic Dragon Book grammar: NOT LL(1), NOT SLR(1), YES canonical LR(1)!
		//    S -> L '=' R | R; L -> '*' R | 'id'; R -> L
		const Lr1T = mockTokens({
			Eq: { constantString: "=" },
			Star: { constantString: "*" },
			Id: {}
		})
		const Lr1G = grammar(Lr1T).define<{ s: unknown; l: unknown; r: unknown }>((g) => ({
			s: alt(seq(g.ref("l"), g.tok("Eq"), g.ref("r")), g.ref("r")),
			l: alt(seq(g.tok("Star"), g.ref("r")), g.tok("Id")),
			r: g.ref("l")
		}))
		const lr1Ir = buildCompiledIR(Lr1G)
		expect(lr1Ir.fast.entryTier.get("s")).toBe("GENERAL")
		expect(certifyEntryDeterministic(lr1Ir, "s")).toBe("LR1")

		// 5. Ambiguous grammar -> null
		const AmbigG = grammar(CalcT).define<{ s: unknown }>((g) => ({
			s: alt(seq(g.ref("s"), g.tok("Plus"), g.ref("s")), g.tok("Num"))
		}))
		const ambigIr = buildCompiledIR(AmbigG)
		expect(certifyEntryDeterministic(ambigIr, "s")).toBeNull()

		// 6. Grammar with resolver -> GENERAL & null
		const ResG = grammar(CalcT).define<{ s: unknown }>((g) => ({ s: g.tok("Num") }), {
			resolve: { s: ([a]) => a }
		})
		const resIr = buildCompiledIR(ResG)
		expect(resIr.fast.entryTier.get("s")).toBe("GENERAL")
		expect(certifyEntryDeterministic(resIr, "s")).toBeNull()

		// 7. Grammar with Schrödinger overlap token -> GENERAL & null
		const OverlapT = mockTokens(
			{
				Async: { overlap: true, constantString: "async" },
				Ident: {}
			},
			{ overlapGroups: [["Async", "Ident"]] }
		)
		const OverlapG = grammar(OverlapT).define<{ s: unknown }>((g) => ({
			s: alt(g.tok("Async"), g.tok("Ident"))
		}))
		const overlapIr = buildCompiledIR(OverlapG)
		expect(overlapIr.fast.entryTier.get("s")).toBe("GENERAL")
		expect(certifyEntryDeterministic(overlapIr, "s")).toBeNull()
	})
})
