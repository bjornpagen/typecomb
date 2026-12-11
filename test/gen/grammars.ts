import fc from "fast-check"
import type { CompiledIR, CompileOptions } from "../../src/compile/ir.ts"
import { buildCompiledIR } from "../../src/compile/pipeline.ts"
import { branches, grammar, prec, type PrecBranch } from "../../src/grammar.ts"
import { alt, hide, label, many, opt, sepBy, seq, succeed, type Parser } from "../../src/parser.ts"
import { tokens } from "../../src/tokens.ts"
import type { RefAssoc, RefOpShape, RefOpSpec } from "../reference/pratt.ts"

export const ABC_TOKENS = tokens({
	a: { pattern: /a/u, display: "'a'" },
	b: { pattern: /b/u, display: "'b'" },
	c: { pattern: /c/u, display: "'c'" },
	ws: { pattern: /\s+/u, skip: true }
})

export type AbcKind = "a" | "b" | "c"

export const OP_TOKENS = tokens({
	Num: { pattern: /[0-9]+/u, display: "number" },
	LParen: { pattern: /\(/u, display: "'('" },
	RParen: { pattern: /\)/u, display: "')'" },
	Op1: { pattern: /\+/u, display: "'+'" },
	Op2: { pattern: /-/u, display: "'-'" },
	Op3: { pattern: /\*/u, display: "'*'" },
	Op4: { pattern: /\^/u, display: "'^'" },
	Op5: { pattern: /!/u, display: "'!'" },
	Op6: { pattern: /~/u, display: "'~'" },
	Op7: { pattern: /</u, display: "'<'" },
	ws: { pattern: /\s+/u, skip: true }
})

export type OpKind =
	| "Num"
	| "LParen"
	| "RParen"
	| "Op1"
	| "Op2"
	| "Op3"
	| "Op4"
	| "Op5"
	| "Op6"
	| "Op7"

type RawSym =
	| { readonly kind: "tok"; readonly name: AbcKind }
	| { readonly kind: "ref"; readonly rule: string }

export interface RandomCfgSpec {
	readonly ruleNames: readonly string[]
	readonly rules: ReadonlyMap<string, readonly (readonly RawSym[])[]>
	readonly labels: ReadonlyMap<string, string>
}

export function compileRandomCfg(spec: RandomCfgSpec, options?: CompileOptions): CompiledIR | null {
	try {
		const g = grammar(ABC_TOKENS).define<Record<string, unknown>>(
			(b) => {
				const out: Record<string, Parser<unknown>> = {}
				for (const name of spec.ruleNames) {
					const alts = spec.rules.get(name) ?? []
					const builtAlts: Parser<unknown>[] = alts.map((syms, branchIdx) => {
						if (syms.length === 0) {
							return succeed(`${name}#${branchIdx}:eps`)
						}
						const parts: Parser<unknown>[] = syms.map((s) =>
							s.kind === "tok" ? b.tok(s.name).map((t) => t.kind) : b.ref(s.rule)
						)
						if (parts.length === 1) {
							return parts[0]!.map((v) => [name, branchIdx, v])
						}
						return seq(parts[0]!, ...parts.slice(1)).map((vs) => [name, branchIdx, vs])
					})
					out[name] =
						builtAlts.length === 1 ? builtAlts[0]! : alt(builtAlts[0]!, ...builtAlts.slice(1))
				}
				return out
			},
			spec.labels.size > 0 ? { labels: Object.fromEntries(spec.labels) } : undefined
		)
		return buildCompiledIR(g, options)
	} catch {
		return null
	}
}

/**
 * Generates random small CFGs (2-4 rules over `{a, b, c}`) that compile cleanly (non-cyclic, productive).
 * Includes direct & indirect left recursion, right recursion, ambiguity, and nullable rules.
 */
export function arbRandomCfg(options?: {
	readonly allowLabels?: boolean
	readonly allowNullable?: boolean
}): fc.Arbitrary<{ readonly spec: RandomCfgSpec; readonly ir: CompiledIR }> {
	const allowLabels = options?.allowLabels ?? false
	const allowNullable = options?.allowNullable ?? true
	const tokKinds: readonly AbcKind[] = ["a", "b", "c"]

	return fc
		.integer({ min: 2, max: 4 })
		.chain((numRules) => {
			const ruleNames = Array.from({ length: numRules }, (_, i) => `R${i}`)
			const symArb: fc.Arbitrary<RawSym> = fc.oneof(
				{
					weight: 3,
					arbitrary: fc.constantFrom(...tokKinds).map((name) => ({ kind: "tok" as const, name }))
				},
				{
					weight: 2,
					arbitrary: fc.constantFrom(...ruleNames).map((rule) => ({ kind: "ref" as const, rule }))
				}
			)
			const nonTermAltArb = fc.array(symArb, { minLength: allowNullable ? 0 : 1, maxLength: 3 })
			// Guarantee at least one productive terminal-only base branch per rule so compilation yield is high
			const baseAltArb = fc.array(
				fc.constantFrom(...tokKinds).map((name) => ({ kind: "tok" as const, name })),
				{ minLength: 1, maxLength: 2 }
			)
			const ruleAltsArb = fc
				.tuple(baseAltArb, fc.array(nonTermAltArb, { minLength: 1, maxLength: 3 }))
				.map(([base, rest]) => [...rest, base])

			const labelsArb = allowLabels
				? fc.array(fc.boolean(), { minLength: numRules, maxLength: numRules }).map((flags) => {
						const m = new Map<string, string>()
						for (let i = 0; i < numRules; i += 1) {
							if (flags[i]) m.set(ruleNames[i]!, `label_${ruleNames[i]!}`)
						}
						return m
					})
				: fc.constant(new Map<string, string>())

			return fc
				.tuple(fc.array(ruleAltsArb, { minLength: numRules, maxLength: numRules }), labelsArb)
				.map(([allAlts, labels]) => {
					const rules = new Map<string, readonly (readonly RawSym[])[]>()
					for (let i = 0; i < numRules; i += 1) {
						rules.set(ruleNames[i]!, allAlts[i]!)
					}
					const spec: RandomCfgSpec = { ruleNames, rules, labels }
					const ir = compileRandomCfg(spec)
					return ir !== null ? { spec, ir } : null
				})
		})
		.filter((x): x is { readonly spec: RandomCfgSpec; readonly ir: CompiledIR } => x !== null)
}

/**
 * Generates random `LL1_CLEAN` grammars (disjoint leading tokens, optional/many/sepBy, labels, hide,
 * and left-factorable alternatives) for `T-FASTPATH-EQUIV` and `T-OPT-EQUIV`.
 */
export function arbLl1Grammar(): fc.Arbitrary<{
	readonly ir: CompiledIR
	readonly irNoFast: CompiledIR
	readonly entry: "S"
}> {
	return fc
		.record({
			useOpt: fc.boolean(),
			useMany: fc.boolean(),
			useSepBy: fc.boolean(),
			useLabel: fc.boolean(),
			useHide: fc.boolean(),
			useLeftFactor: fc.boolean(),
			useSucceed: fc.boolean(),
			useNested: fc.boolean()
		})
		.map((cfg) => {
			const G = grammar(ABC_TOKENS).define<{ S: unknown; A: unknown; B: unknown }>(
				(g) => {
					const leafA = g.tok("a").map((t) => `a:${t.text}`)
					const leafB = g.tok("b").map((t) => `b:${t.text}`)
					const leafC = g.tok("c").map((t) => `c:${t.text}`)

					const ruleB: Parser<unknown> = cfg.useSepBy
						? seq(
								g.tok("b"),
								sepBy(
									g.tok("a").map((t) => t.text),
									g.tok("c")
								)
							).map(([, items]) => ["sep", items])
						: cfg.useMany
							? seq(g.tok("b"), many(g.tok("a").map((t) => t.text))).map(([, items]) => [
									"many",
									items
								])
							: seq(g.tok("b"), cfg.useOpt ? opt(leafC) : leafC).map(([, x]) => ["b", x])

					const ruleA: Parser<unknown> = cfg.useLeftFactor
						? alt(
								seq(g.tok("a"), g.tok("b")).map(([x, y]) => ["ab", x.text, y.text]),
								seq(g.tok("a"), g.tok("c")).map(([x, y]) => ["ac", x.text, y.text]),
								g.tok("a").map((x) => ["a1", x.text])
							)
						: cfg.useSucceed
							? seq(leafA, succeed(42)).map(([x, n]) => [x, n])
							: cfg.useNested
								? alt(
										seq(g.tok("a"), g.ref("A"), g.tok("c")).map(([, mid]) => ["wrap", mid]),
										leafB
									)
								: leafA

					const tailC: Parser<unknown> = cfg.useHide ? hide(leafC) : leafC
					const startBody: Parser<unknown> = cfg.useLabel
						? alt(label(g.ref("A"), "item-a"), g.ref("B"), tailC)
						: alt(g.ref("A"), g.ref("B"), tailC)

					return {
						S: startBody,
						A: ruleA,
						B: ruleB
					}
				},
				cfg.useLabel ? { labels: { B: "block-b" } } : undefined
			)

			const ir = buildCompiledIR(G, { enableFastPath: true })
			const irNoFast = buildCompiledIR(G, { enableFastPath: false })
			return { ir, irNoFast, entry: "S" as const }
		})
		.filter((x) => x.ir.fast.entryTier.get("S") === "LL1_CLEAN")
}

/**
 * Generates random valid operator tables for `T-PREC-PRATT` & `T-FASTPATH-EQUIV` (`PRATT_CLEAN`).
 */
export function arbOperatorTable(): fc.Arbitrary<{
	readonly ops: readonly RefOpSpec[]
	readonly ir: CompiledIR
	readonly irNoFast: CompiledIR
}> {
	const opKinds: readonly OpKind[] = ["Op1", "Op2", "Op3", "Op4", "Op5", "Op6", "Op7"]
	const levels = [1, 2, 3, 4] as const

	// Pick one consistent associativity per numeric level so `PrecMixedAssoc` never fires,
	// and assign disjoint tokens to prefix vs infix/postfix (allowing one shared prefix+infix token!).
	return fc
		.tuple(
			fc.array(fc.constantFrom<RefAssoc>("left", "right", "nonAssoc"), {
				minLength: 4,
				maxLength: 4
			}),
			fc.array(fc.integer({ min: 0, max: 3 }), { minLength: 3, maxLength: 6 }),
			fc.array(fc.constantFrom<RefOpShape>("infix", "prefix", "postfix"), {
				minLength: 3,
				maxLength: 6
			}),
			fc.boolean()
		)
		.map(([levelAssocs, opLvlIdxs, rawShapes, shareMinus]) => {
			const ops: RefOpSpec[] = []
			const usedLed = new Set<string>()
			const usedPre = new Set<string>()

			for (let i = 0; i < opLvlIdxs.length; i += 1) {
				const kind = opKinds[i]!
				const lvlIdx = opLvlIdxs[i]!
				const level = levels[lvlIdx]!
				const assoc = levelAssocs[lvlIdx]!
				let shape = rawShapes[i]!
				// Enforce SPEC §6.2 shape/assoc validity (no left prefix, no right postfix)
				if (shape === "prefix" && assoc === "left") shape = "infix"
				if (shape === "postfix" && assoc === "right") shape = "infix"
				if (shape === "prefix") {
					if (usedPre.has(kind)) continue
					usedPre.add(kind)
				} else {
					if (usedLed.has(kind)) continue
					usedLed.add(kind)
				}
				ops.push({ kind, shape, level, assoc })
			}

			// Optionally add a prefix operator sharing the same token kind as an infix operator (like unary `-` and binary `-`)
			if (shareMinus) {
				const infixOp = ops.find((o) => o.shape === "infix")
				const preLvlIdx = levelAssocs.findIndex((a) => a !== "left")
				if (infixOp !== undefined && preLvlIdx >= 0 && !usedPre.has(infixOp.kind)) {
					usedPre.add(infixOp.kind)
					ops.push({
						kind: infixOp.kind,
						shape: "prefix",
						level: levels[preLvlIdx]!,
						assoc: levelAssocs[preLvlIdx]!
					})
				}
			}

			// Require at least 1 led operator so the rule is genuinely PRATT_CLEAN
			if (!ops.some((o) => o.shape === "infix" || o.shape === "postfix")) return null

			const G = grammar(OP_TOKENS).define<{ expr: string }>((g) => {
				const brs: (Parser<string> | PrecBranch<string>)[] = []
				for (const op of ops) {
					const k = op.kind as OpKind
					let body: Parser<string>
					if (op.shape === "prefix") {
						body = seq(g.tok(k), g.ref("expr")).map(([, r]) => `(${op.kind} ${r})`)
					} else if (op.shape === "postfix") {
						body = seq(g.ref("expr"), g.tok(k)).map(([l]) => `(${l} ${op.kind})`)
					} else {
						body = seq(g.ref("expr"), g.tok(k), g.ref("expr")).map(
							([l, , r]) => `(${op.kind} ${l} ${r})`
						)
					}
					if (op.assoc === "left") brs.push(prec.left(op.level, body))
					else if (op.assoc === "right") brs.push(prec.right(op.level, body))
					else brs.push(prec.nonAssoc(op.level, body))
				}
				brs.push(seq(g.tok("LParen"), g.ref("expr"), g.tok("RParen")).map(([, e]) => `(${e})`))
				brs.push(g.tok("Num").map(() => "n"))
				return { expr: branches(brs[0]!, ...brs.slice(1)) }
			})

			const ir = buildCompiledIR(G, { enableFastPath: true })
			const irNoFast = buildCompiledIR(G, { enableFastPath: false })
			const res: {
				readonly ops: readonly RefOpSpec[]
				readonly ir: CompiledIR
				readonly irNoFast: CompiledIR
			} = {
				ops,
				ir,
				irNoFast
			}
			return res
		})
		.filter(
			(
				x
			): x is {
				readonly ops: readonly RefOpSpec[]
				readonly ir: CompiledIR
				readonly irNoFast: CompiledIR
			} => x !== null
		)
}
