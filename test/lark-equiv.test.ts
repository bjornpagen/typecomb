import fc from "fast-check"
import { afterAll, describe, expect, it } from "vitest"
import type { CompiledIR, KindId, RuleStateId } from "../src/compile/ir.ts"
import { buildCompiledIR } from "../src/compile/pipeline.ts"
import type { Compiled, LarkArtifact } from "../src/compile/types.ts"
import { parseInput, parseTokens, recognizeInput, recognizeTokens } from "../src/engine/state.ts"
import { evalTape } from "../src/eval/tape.ts"
import { branches, grammar, prec, type PrecBranch, type PrecGroupSpec } from "../src/grammar.ts"
import { decodeFromTape, type HadalResponseLike } from "../src/hadal/index.ts"
import { emitLark } from "../src/lark/emit.ts"
import {
	alt,
	between,
	many,
	many1,
	opt,
	sepBy,
	sepBy1,
	seq,
	succeed,
	type Parser
} from "../src/parser.ts"
import type { ParseResult } from "../src/results.ts"
import type { Span } from "../src/span.ts"
import { rx, tokens, type TokenSet } from "../src/tokens.ts"
import { ABC_TOKENS, arbOperatorTable, arbRandomCfg, OP_TOKENS } from "./gen/grammars.ts"
import { decodeHdt1Base64, HadalOracle } from "./reference/hadal-oracle.ts"

const ENCODER = new TextEncoder()

function toUtf8(text: string): Uint8Array {
	return ENCODER.encode(text)
}

/** Deterministic PRNG for sampling valid, glued, and mutated UTF-8 inputs per grammar. */
class SeededRng {
	private state: number
	constructor(seed: number) {
		this.state = seed >>> 0 || 0x9e3779b9
	}
	nextU32(): number {
		let x = this.state
		x = (x ^ (x << 13)) >>> 0
		x = (x ^ (x >>> 17)) >>> 0
		x = (x ^ (x << 5)) >>> 0
		this.state = x
		return x
	}
	nextInt(bound: number): number {
		return bound <= 1 ? 0 : this.nextU32() % bound
	}
}

/** Minimal `Compiled<K, Rules>` adapter backed directly by the real IR engine & `evalTape`. */
function createCompiledAdapter<K extends string, Rules, SK extends string = string>(
	tokenSet: TokenSet<K, SK>,
	ir: CompiledIR
): Compiled<K, Rules, SK> {
	return {
		tokens: tokenSet,
		parse(entry, input) {
			return parseInput<K, Rules[typeof entry], SK>(ir, entry, tokenSet, input)
		},
		parseTokens(entry, toks, endOffset) {
			return parseTokens<K, Rules[typeof entry]>(ir, entry, toks, endOffset)
		},
		recognize(entry, input) {
			return recognizeInput(ir, entry, input)
		},
		recognizeTokens(entry, toks) {
			return recognizeTokens(ir, entry, toks)
		},
		parseRecovering() {
			throw new Error("not used in T-TAPE-EQUIV")
		},
		parseCst() {
			throw new Error("not used in T-TAPE-EQUIV")
		},
		parseRecoveringCst() {
			throw new Error("not used in T-TAPE-EQUIV")
		},
		start() {
			throw new Error("not used in T-TAPE-EQUIV")
		},
		openIncremental() {
			throw new Error("not used in T-TAPE-EQUIV")
		},
		tierOf(entry) {
			return ir.fast.entryTier.get(entry) ?? "GENERAL"
		},
		certifyDeterministic() {
			return null
		},
		analyze() {
			return []
		},
		evalTape(entry, tape, tapeMap) {
			return evalTape<K, Rules[typeof entry]>(ir, entry, tape, tapeMap)
		},
		toLark(entry, options) {
			return emitLark<K, Rules[typeof entry]>(ir, entry, options)
		}
	}
}

function makeCompletedToolResponse(toolName: string, input: string): HadalResponseLike {
	return {
		status: "completed",
		output: [{ type: "custom_tool_call", call_id: "call_equiv", name: toolName, input }]
	}
}

/**
 * Samples 22-30 diverse UTF-8 inputs for a compiled grammar:
 * - valid derivations rendered with single space, multi/mixed whitespace, and (when non-gluing) tight spacing,
 * - mutated/truncated/extended/corrupted invalid strings,
 * - explicit adversarial strings (e.g., glued tokens `"returnx"`, `"++"`, `"=="`, non-ASCII invalid chars).
 */
function sampleUtf8Inputs(
	ir: CompiledIR,
	entry: string,
	seed: number,
	renderToken: (kindName: string, rng: SeededRng) => string,
	options: {
		readonly targetCount?: number
		readonly maxTokens?: number
		readonly allowUnspacedValid?: boolean
		readonly extras?: readonly string[]
	} = {}
): readonly string[] {
	const targetCount = options.targetCount ?? 26
	const maxTokens = options.maxTokens ?? 10
	const allowUnspacedValid = options.allowUnspacedValid ?? true
	const rng = new SeededRng(seed)

	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) return []
	const entryRs = ir.ruleStateOffset[entryRule] ?? 0

	const seen = new Set<string>()
	const inputs: string[] = []
	const addInput = (s: string): void => {
		if (!seen.has(s)) {
			seen.add(s)
			inputs.push(s)
		}
	}

	// Empty string & whitespace-only string
	addInput("")
	addInput("   ")

	if (options.extras !== undefined) {
		for (const ex of options.extras) {
			addInput(ex)
		}
	}

	const kindNames = ir.tokens.parseTokens.map((m) => m.name)
	const validSeqs: (readonly KindId[])[] = []

	for (let attempt = 0; attempt < 90 && validSeqs.length < 14; attempt += 1) {
		const syms: (
			| { readonly t: "tok"; readonly k: KindId }
			| { readonly t: "rs"; readonly rs: RuleStateId }
		)[] = [{ t: "rs", rs: entryRs }]
		let steps = 0
		const targetSteps = 2 + rng.nextInt(Math.max(2, maxTokens))
		while (steps < maxTokens * 5) {
			const refIdxs: number[] = []
			for (let i = 0; i < syms.length; i += 1) {
				if (syms[i]?.t === "rs") refIdxs.push(i)
			}
			if (refIdxs.length === 0) break
			steps += 1
			const idx = refIdxs[rng.nextInt(refIdxs.length)]!
			const rs = (syms[idx] as { readonly t: "rs"; readonly rs: RuleStateId }).rs
			const localState = ir.rsLocalState[rs] ?? 0
			const adm = ir.admitted[rs] ?? []
			if (adm.length === 0) break

			const bid =
				steps >= targetSteps || syms.length >= maxTokens
					? (ir.repair.minRuleBranch[rs] ?? adm[0]!)
					: adm[rng.nextInt(adm.length)]!
			const b = ir.branches[bid]
			if (b === undefined) break
			const repl: typeof syms = []
			for (const item of b.items) {
				if (item.tag === "Tok") {
					repl.push({ t: "tok", k: item.kind })
				} else {
					const cs = item.site < 0 ? 0 : (ir.transitions[item.site]?.[localState] ?? 0)
					repl.push({ t: "rs", rs: (ir.ruleStateOffset[item.rule] ?? 0) + cs })
				}
			}
			syms.splice(idx, 1, ...repl)
			if (syms.length > maxTokens * 2) break
		}

		if (syms.every((s) => s.t === "tok") && syms.length <= maxTokens) {
			validSeqs.push(syms.map((s) => (s as { readonly t: "tok"; readonly k: KindId }).k))
		}
	}

	const wsChoices = [" ", "  ", "\t", "\n", " \t "]
	const renderSeqSpaced = (seqKinds: readonly KindId[]): string => {
		const pieces = seqKinds.map((k) => renderToken(kindNames[k] ?? "", rng))
		let out = rng.nextInt(4) === 0 ? " " : ""
		for (let i = 0; i < pieces.length; i += 1) {
			if (i > 0) out += wsChoices[rng.nextInt(wsChoices.length)]!
			out += pieces[i]!
		}
		if (rng.nextInt(4) === 0) out += " "
		return out
	}

	const renderSeqTight = (seqKinds: readonly KindId[]): string =>
		seqKinds.map((k) => renderToken(kindNames[k] ?? "", rng)).join("")

	for (let i = 0; i < validSeqs.length && inputs.length < targetCount; i += 1) {
		const seqKinds = validSeqs[i]!
		addInput(renderSeqSpaced(seqKinds))
		if (allowUnspacedValid && seqKinds.length >= 2 && inputs.length < targetCount) {
			addInput(renderSeqTight(seqKinds))
		}

		// Emit a mutated / invalid variant
		if (kindNames.length > 0 && inputs.length < targetCount) {
			const mut = [...seqKinds]
			const mode = rng.nextInt(5)
			if (mode === 0 && mut.length > 0) {
				// Replace random token with a different kind
				const pos = rng.nextInt(mut.length)
				mut[pos] =
					(mut[pos]! + 1 + rng.nextInt(Math.max(1, kindNames.length - 1))) % kindNames.length
				addInput(renderSeqSpaced(mut))
			} else if (mode === 1 && mut.length > 0) {
				// Truncate last token
				mut.pop()
				addInput(renderSeqSpaced(mut))
			} else if (mode === 2) {
				// Append unexpected extra token
				mut.push(rng.nextInt(kindNames.length))
				addInput(renderSeqSpaced(mut))
			} else if (mode === 3 && mut.length >= 2) {
				// Duplicate an internal token
				const pos = rng.nextInt(mut.length)
				mut.splice(pos, 0, mut[pos]!)
				addInput(renderSeqSpaced(mut))
			} else {
				// Inject invalid character (non-matching ASCII or UTF-8)
				const base = renderSeqSpaced(mut)
				addInput(rng.nextInt(2) === 0 ? `${base} @` : `${base} é`)
			}
		}
	}

	// Fill any remaining budget up to targetCount with random token sequences
	let guard = 0
	while (inputs.length < targetCount && guard < 80 && kindNames.length > 0) {
		guard += 1
		const len = 1 + rng.nextInt(5)
		const seqKinds: KindId[] = []
		for (let j = 0; j < len; j += 1) {
			seqKinds.push(rng.nextInt(kindNames.length))
		}
		addInput(renderSeqSpaced(seqKinds))
	}

	return inputs.slice(0, Math.max(20, targetCount))
}

interface DifferentialCase {
	readonly label: string
	readonly tokenSet: TokenSet<string, string>
	readonly ir: CompiledIR
	readonly entry: string
	readonly renderToken: (kindName: string, rng: SeededRng) => string
	readonly allowUnspacedValid: boolean
	readonly extras: readonly string[]
}

const OP_RENDER_MAP: Readonly<Record<string, string>> = {
	Num: "7",
	LParen: "(",
	RParen: ")",
	Op1: "+",
	Op2: "-",
	Op3: "*",
	Op4: "^",
	Op5: "!",
	Op6: "~",
	Op7: "<"
}

const RICH_CFG_TOKENS = tokens({
	Num: /[0-9]+/u,
	LParen: /\(/u,
	RParen: /\)/u,
	LBrack: /\[/u,
	RBrack: /\]/u,
	Comma: /,/u,
	Semi: /;/u,
	Colon: /:/u,
	Plus: /\+/u,
	Star: /\*/u,
	Space: { pattern: /\s+/u, skip: true }
})

const DAG_TOKENS = tokens({
	Num: /[0-9]+/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Plus: /\+/u,
	Star: /\*/u,
	Amp: /&/u,
	Eq: /==/u,
	Caret: /\^/u,
	Pipe: /\|/u,
	Space: { pattern: /\s+/u, skip: true }
})

const NFB_TOKENS = tokens({
	If: /if/u,
	Then: /then/u,
	Else: /else/u,
	While: /while/u,
	Do: /do/u,
	Atom: /x/u,
	Semi: /;/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Space: { pattern: /\s+/u, skip: true }
})

const KW_TOKENS = tokens({
	If: /if/u,
	Else: /else/u,
	Then: /then/u,
	Let: /let/u,
	In: /in/u,
	True: /true/u,
	False: /false/u,
	Ident: /[a-z]+/u,
	Num: /[0-9]+/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Eq: /=/u,
	Semi: /;/u,
	Comma: /,/u,
	Plus: /\+/u,
	Space: { pattern: /\s+/u, skip: true }
})

const GLUING_TOKENS = tokens({
	Return: /return/u,
	If: /if/u,
	Else: /else/u,
	Ident: /[a-z]+/u,
	PlusPlus: /\+\+/u,
	Plus: /\+/u,
	EqEq: /==/u,
	Eq: /=/u,
	Num: /[0-9]+/u,
	Semi: /;/u,
	LParen: /\(/u,
	RParen: /\)/u,
	Space: { pattern: /\s+/u, skip: true }
})

function renderSimpleToken(kind: string, rng: SeededRng): string {
	switch (kind) {
		case "a":
		case "b":
		case "c":
			return kind
		case "Num":
			return ["0", "7", "42", "123"][rng.nextInt(4)]!
		case "LParen":
			return "("
		case "RParen":
			return ")"
		case "LBrack":
			return "["
		case "RBrack":
			return "]"
		case "Comma":
			return ","
		case "Semi":
			return ";"
		case "Colon":
			return ":"
		case "Plus":
			return "+"
		case "PlusPlus":
			return "++"
		case "Star":
			return "*"
		case "Amp":
			return "&"
		case "Eq":
			return "="
		case "EqEq":
			return "=="
		case "Caret":
			return "^"
		case "Pipe":
			return "|"
		case "If":
			return "if"
		case "Then":
			return "then"
		case "Else":
			return "else"
		case "While":
			return "while"
		case "Do":
			return "do"
		case "Let":
			return "let"
		case "In":
			return "in"
		case "True":
			return "true"
		case "False":
			return "false"
		case "Return":
			return "return"
		case "Atom":
			return "x"
		case "Ident":
			return ["x", "foo", "bar", "iff", "elsex", "returner"][rng.nextInt(6)]!
		default:
			return OP_RENDER_MAP[kind] ?? kind
	}
}

/** Family 1b: Combinator-rich CFGs (`opt`, `many`, `many1`, `sepBy`, `sepBy1`, `between`, left/right recursion). */
function arbCombinatorCfg(): fc.Arbitrary<DifferentialCase> {
	return fc
		.record({
			listStyle: fc.constantFrom("many", "many1", "sepBy", "sepBy1", "leftRec", "rightRec"),
			useOptHead: fc.boolean(),
			useOptTail: fc.boolean(),
			useBracketNest: fc.boolean(),
			useNullableItem: fc.boolean()
		})
		.map((cfg) => {
			const G = grammar(RICH_CFG_TOKENS).define<{ root: unknown; item: unknown; list: unknown }>(
				(b) => {
					const itemBody: Parser<unknown> = cfg.useBracketNest
						? alt(
								between(b.tok("LParen"), b.ref("list"), b.tok("RParen")),
								between(b.tok("LBrack"), b.ref("item"), b.tok("RBrack")),
								b.tok("Num").map((t) => Number(t.text))
							)
						: alt(
								seq(b.tok("Num"), b.tok("Colon"), b.tok("Num")).map(([x, , y]) => [x.text, y.text]),
								b.tok("Num").map((t) => Number(t.text))
							)

					let listBody: Parser<unknown>
					switch (cfg.listStyle) {
						case "many":
							listBody = many(b.ref("item"))
							break
						case "many1":
							listBody = many1(b.ref("item"))
							break
						case "sepBy":
							listBody = sepBy(b.ref("item"), b.tok("Comma"))
							break
						case "sepBy1":
							listBody = sepBy1(b.ref("item"), b.tok("Comma"))
							break
						case "leftRec":
							listBody = alt(seq(b.ref("list"), b.tok("Plus"), b.ref("item")), b.ref("item"))
							break
						case "rightRec":
							listBody = alt(seq(b.ref("item"), b.tok("Star"), b.ref("list")), b.ref("item"))
							break
					}

					const head = cfg.useOptHead ? opt(b.tok("Plus")) : b.tok("Colon")
					const tail = cfg.useOptTail ? opt(b.tok("Semi")) : succeed("end")
					const rootBody: Parser<unknown> = cfg.useNullableItem
						? seq(head, opt(b.ref("list")), tail)
						: seq(head, b.ref("list"), tail)

					return {
						root: rootBody,
						item: itemBody,
						list: listBody
					}
				}
			)

			const ir = buildCompiledIR(G)
			return {
				label: `combinator-cfg(${cfg.listStyle})`,
				tokenSet: RICH_CFG_TOKENS,
				ir,
				entry: "root",
				renderToken: renderSimpleToken,
				allowUnspacedValid: false, // `Num` followed by `Num` in `many`/`many1` glues!
				extras: [":", "+ :", ": 1, 2;", ": (1, 2)", ": 1 2 3"]
			}
		})
}

/** Family 2b: Random partial-order Precedence DAG (`incomparable: "reject"`) + indexed `forbid`. */
function arbPrecDagAndForbid(): fc.Arbitrary<DifferentialCase> {
	return fc
		.record({
			addAssoc: fc.constantFrom<"left" | "right" | "nonAssoc">("left", "right", "nonAssoc"),
			mulAssoc: fc.constantFrom<"left" | "right" | "nonAssoc">("left", "right", "nonAssoc"),
			bitAssoc: fc.constantFrom<"left" | "right" | "nonAssoc">("left", "nonAssoc"),
			eqAssoc: fc.constantFrom<"left" | "right" | "nonAssoc">("nonAssoc", "left"),
			addTighterThanBit: fc.boolean(),
			addTighterThanEq: fc.boolean(),
			useIndexedForbid: fc.boolean(),
			forbidMode: fc.constantFrom<"shallow" | "deepRight">("shallow", "deepRight")
		})
		.map((cfg) => {
			const groups: Record<string, PrecGroupSpec> = {
				mul: { assoc: cfg.mulAssoc, tighterThan: ["add"] },
				add: {
					assoc: cfg.addAssoc,
					...(cfg.addTighterThanBit || cfg.addTighterThanEq
						? {
								tighterThan: [
									...(cfg.addTighterThanBit ? ["bitAnd"] : []),
									...(cfg.addTighterThanEq ? ["eq"] : [])
								]
							}
						: {})
				},
				bitAnd: { assoc: cfg.bitAssoc },
				eq: { assoc: cfg.eqAssoc }
			}

			const G = grammar(DAG_TOKENS).define<{ expr: string }>(
				(b) => {
					const brs: (Parser<string> | PrecBranch<string>)[] = [
						prec.group(
							"mul",
							seq(b.ref("expr"), b.tok("Star"), b.ref("expr")).map(([l, , r]) => `(${l}*${r})`),
							{ tag: "mulOp" }
						),
						prec.group(
							"add",
							seq(b.ref("expr"), b.tok("Plus"), b.ref("expr")).map(([l, , r]) => `(${l}+${r})`),
							{ tag: "addOp" }
						),
						prec.group(
							"bitAnd",
							seq(b.ref("expr"), b.tok("Amp"), b.ref("expr")).map(([l, , r]) => `(${l}&${r})`)
						),
						prec.group(
							"eq",
							seq(b.ref("expr"), b.tok("Eq"), b.ref("expr")).map(([l, , r]) => `(${l}==${r})`)
						),
						seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
						b.tok("Num").map((t) => t.text)
					]

					if (cfg.useIndexedForbid) {
						brs.push(
							prec.tagged(
								"pipeTag",
								seq(
									b.tok("Pipe"),
									b.ref("expr", { forbid: ["addOp"], forbidMode: cfg.forbidMode }),
									b.tok("Pipe")
								).map(([, e]) => `|${e}|`)
							)
						)
					}

					return { expr: branches(brs[0]!, ...brs.slice(1)) }
				},
				{
					precedence: {
						expr: {
							groups,
							incomparable: "reject"
						}
					}
				}
			)

			const ir = buildCompiledIR(G)
			return {
				label: `prec-dag(forbid=${String(cfg.useIndexedForbid)})`,
				tokenSet: DAG_TOKENS,
				ir,
				entry: "expr",
				renderToken: (kind, rng) => (kind === "Eq" ? "==" : renderSimpleToken(kind, rng)),
				allowUnspacedValid: true,
				extras: [
					"1 & 2 == 3",
					"1 == 2 & 3",
					"(1 & 2) == 3",
					"1 & (2 == 3)",
					"1 + 2 * 3 & 4",
					"1 == 2 == 3",
					"| 1 + 2 |",
					"| 1 * 2 |",
					"| (1 + 2) |"
				]
			}
		})
}

/** Family 3: Random `notFollowedBy` grammars (dangling-else & nested control-flow). */
function arbNotFollowedByGrammar(): fc.Arbitrary<DifferentialCase> {
	return fc
		.record({
			includeWhile: fc.boolean(),
			multiForbid: fc.boolean(),
			allowSeqSemi: fc.boolean(),
			allowParens: fc.boolean(),
			useForbidAlt: fc.boolean()
		})
		.map((cfg) => {
			const G = grammar(NFB_TOKENS).define<{ stmt: string }>((b) => {
				if (cfg.useForbidAlt) {
					const brs: (Parser<string> | PrecBranch<string>)[] = [
						seq(
							b.tok("If"),
							b.tok("Atom"),
							b.tok("Then"),
							b.ref("stmt", { forbid: ["openIf"], forbidMode: "deepRight" }),
							b.tok("Else"),
							b.ref("stmt")
						).map(([, , , t, , e]) => `ife(${t},${e})`),
						prec.tagged(
							"openIf",
							seq(b.tok("If"), b.tok("Atom"), b.tok("Then"), b.ref("stmt")).map(
								([, , , t]) => `if(${t})`
							)
						),
						b.tok("Atom").map((t) => t.text)
					]
					if (cfg.includeWhile) {
						brs.push(
							seq(b.tok("While"), b.tok("Atom"), b.tok("Do"), b.ref("stmt")).map(
								([, , , s]) => `while(${s})`
							)
						)
					}
					return { stmt: branches(brs[0]!, ...brs.slice(1)) }
				}

				const openIfBase = seq(b.tok("If"), b.tok("Atom"), b.tok("Then"), b.ref("stmt")).map(
					([, , , s]) => `if(${s})`
				)
				const openIf = cfg.multiForbid
					? b.notFollowedBy(openIfBase, "Else", "Semi")
					: b.notFollowedBy(openIfBase, "Else")

				const alts: Parser<string>[] = [
					openIf,
					seq(
						b.tok("If"),
						b.tok("Atom"),
						b.tok("Then"),
						b.ref("stmt"),
						b.tok("Else"),
						b.ref("stmt")
					).map(([, , , t, , e]) => `ife(${t},${e})`),
					b.tok("Atom").map((t) => t.text)
				]
				if (cfg.includeWhile) {
					alts.push(
						seq(b.tok("While"), b.tok("Atom"), b.tok("Do"), b.ref("stmt")).map(
							([, , , s]) => `while(${s})`
						)
					)
				}
				if (cfg.allowSeqSemi) {
					alts.push(
						seq(b.tok("Atom"), b.tok("Semi"), b.ref("stmt")).map(([a, , s]) => `${a.text};${s}`)
					)
				}
				if (cfg.allowParens) {
					alts.push(seq(b.tok("LParen"), b.ref("stmt"), b.tok("RParen")).map(([, s]) => `(${s})`))
				}
				return { stmt: alt(alts[0]!, ...alts.slice(1)) }
			})

			const ir = buildCompiledIR(G)
			return {
				label: `notFollowedBy(while=${String(cfg.includeWhile)},multi=${String(cfg.multiForbid)},forbid=${String(cfg.useForbidAlt)})`,
				tokenSet: NFB_TOKENS,
				ir,
				entry: "stmt",
				renderToken: renderSimpleToken,
				allowUnspacedValid: false,
				extras: [
					"if x then x",
					"if x then x else x",
					"if x then if x then x else x",
					"if x then if x then if x then x else x else x",
					"if x then while x do if x then x else x",
					"if x then x ; x",
					"ifx then x"
				]
			}
		})
}

/** Family 4: Overlapping keywords & identifiers (`& ~(...)` subtraction, `rx.exclude`, `asciiCaseInsensitive`). */
function arbKeywordOverlapGrammar(): fc.Arbitrary<DifferentialCase> {
	return fc
		.record({
			includeLet: fc.boolean(),
			includeIf: fc.boolean(),
			includeBools: fc.boolean(),
			useCustomExclude: fc.boolean(),
			useCaseInsensitive: fc.boolean(),
			punctuatedOnly: fc.boolean()
		})
		.map((cfg) => {
			if (cfg.useCustomExclude || cfg.useCaseInsensitive) {
				const TCustom = tokens({
					Select: cfg.useCaseInsensitive
						? { pattern: /select/u, asciiCaseInsensitive: true }
						: /select/u,
					From: cfg.useCaseInsensitive ? { pattern: /from/u, asciiCaseInsensitive: true } : /from/u,
					Ident: cfg.useCustomExclude ? rx.exclude(/[a-z]+/u, /reserved|bad/u) : /[a-z]+/u,
					Comma: /,/u,
					Semi: /;/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				const G = grammar(TCustom).define<{ query: unknown }>((b) => ({
					query: seq(
						b.tok("Select"),
						sepBy1(b.tok("Ident"), b.tok("Comma")),
						b.tok("From"),
						b.tok("Ident"),
						opt(b.tok("Semi"))
					)
				}))
				const ir = buildCompiledIR(G)
				return {
					label: `kw-custom(excl=${String(cfg.useCustomExclude)},ci=${String(cfg.useCaseInsensitive)})`,
					tokenSet: TCustom,
					ir,
					entry: "query",
					renderToken: (kind, rng) => {
						if (kind === "Select")
							return cfg.useCaseInsensitive && rng.nextInt(2) === 0 ? "SELECT" : "select"
						if (kind === "From")
							return cfg.useCaseInsensitive && rng.nextInt(2) === 0 ? "FROM" : "from"
						if (kind === "Ident") return ["a", "col", "tbl", "fromx", "selecta"][rng.nextInt(5)]!
						return renderSimpleToken(kind, rng)
					},
					allowUnspacedValid: false,
					extras: [
						"select a, b from tbl;",
						"SELECT a from tbl",
						"select reserved from tbl",
						"select select from tbl",
						"selecta from tbl",
						"select a fromtbl"
					]
				}
			}

			const G = grammar(KW_TOKENS).define<{ expr: unknown }>((b) => {
				const alts: Parser<unknown>[] = [
					b.tok("Ident").map((t) => t.text),
					b.tok("Num").map((t) => Number(t.text)),
					between(b.tok("LParen"), b.ref("expr"), b.tok("RParen"))
				]
				if (cfg.includeBools) {
					alts.push(
						b.tok("True").map(() => true),
						b.tok("False").map(() => false)
					)
				}
				if (cfg.includeIf) {
					alts.push(
						cfg.punctuatedOnly
							? seq(
									b.tok("If"),
									b.tok("LParen"),
									b.ref("expr"),
									b.tok("RParen"),
									b.tok("LParen"),
									b.ref("expr"),
									b.tok("RParen"),
									b.tok("Else"),
									b.tok("LParen"),
									b.ref("expr"),
									b.tok("RParen")
								)
							: seq(
									b.tok("If"),
									b.ref("expr"),
									b.tok("Then"),
									b.ref("expr"),
									b.tok("Else"),
									b.ref("expr")
								)
					)
				}
				if (cfg.includeLet) {
					alts.push(
						cfg.punctuatedOnly
							? seq(
									b.tok("Let"),
									b.tok("LParen"),
									b.tok("Ident"),
									b.tok("Eq"),
									b.ref("expr"),
									b.tok("RParen"),
									b.tok("Semi"),
									b.ref("expr")
								)
							: seq(
									b.tok("Let"),
									b.tok("Ident"),
									b.tok("Eq"),
									b.ref("expr"),
									b.tok("In"),
									b.ref("expr")
								)
					)
				}
				return { expr: alt(alts[0]!, ...alts.slice(1)) }
			})

			const ir = buildCompiledIR(G)
			return {
				label: `kw-overlap(if=${String(cfg.includeIf)},let=${String(cfg.includeLet)},punct=${String(cfg.punctuatedOnly)})`,
				tokenSet: KW_TOKENS,
				ir,
				entry: "expr",
				renderToken: renderSimpleToken,
				allowUnspacedValid: cfg.punctuatedOnly,
				extras: [
					"if",
					"else",
					"then",
					"ifx",
					"let x = 1 in x",
					"let if = 1 in x",
					"if x then y else z",
					"if (x) (y) else (z)",
					"true",
					"false"
				]
			}
		})
}

/** Family 5: Gluing token pairs (`Return`+`Ident`, `Plus`+`Plus`, `Eq`+`Eq`, `Ident`+`Ident`, nullable bridges). */
function arbGluingGrammar(): fc.Arbitrary<DifferentialCase> {
	return fc
		.record({
			pattern: fc.constantFrom(
				"returnOptIdent",
				"returnIdentList",
				"plusPlusSep",
				"eqEqSep",
				"ifElseReturn",
				"mixedNullableGluing"
			),
			trailingSemi: fc.boolean(),
			allowLeadingReturn: fc.boolean(),
			useMany1: fc.boolean()
		})
		.map((cfg) => {
			const G = grammar(GLUING_TOKENS).define<{ stmt: unknown; optId: unknown }>((b) => {
				const end = cfg.trailingSemi ? b.tok("Semi") : opt(b.tok("Semi"))
				const idRun = cfg.useMany1 ? many1(b.tok("Ident")) : many(b.tok("Ident"))
				const prefix = cfg.allowLeadingReturn ? opt(b.tok("Return")) : succeed(null)
				switch (cfg.pattern) {
					case "returnOptIdent":
						return {
							stmt: seq(b.tok("Return"), b.ref("optId"), end),
							optId: opt(b.tok("Ident"))
						}
					case "returnIdentList":
						return {
							stmt: seq(b.tok("Return"), idRun, end),
							optId: succeed(null)
						}
					case "plusPlusSep":
						return {
							stmt: alt(
								seq(prefix, b.tok("Ident"), b.tok("Plus"), b.tok("Plus"), b.tok("Num"), end),
								seq(prefix, b.tok("Ident"), b.tok("PlusPlus"), end)
							),
							optId: succeed(null)
						}
					case "eqEqSep":
						return {
							stmt: alt(
								seq(prefix, b.tok("Ident"), b.tok("Eq"), b.tok("Eq"), b.tok("Ident"), end),
								seq(prefix, b.tok("Ident"), b.tok("EqEq"), b.tok("Num"), end)
							),
							optId: succeed(null)
						}
					case "ifElseReturn":
						return {
							stmt: seq(
								b.tok("If"),
								b.tok("Ident"),
								b.tok("Return"),
								b.ref("optId"),
								opt(seq(b.tok("Else"), b.tok("Return"), b.tok("Ident"))),
								end
							),
							optId: opt(b.tok("Ident"))
						}
					case "mixedNullableGluing":
						return {
							stmt: seq(b.tok("Return"), b.ref("optId"), opt(b.tok("Ident")), end),
							optId: opt(b.tok("Ident"))
						}
				}
			})

			const ir = buildCompiledIR(G)
			return {
				label: `gluing(${cfg.pattern},semi=${String(cfg.trailingSemi)},pre=${String(cfg.allowLeadingReturn)})`,
				tokenSet: GLUING_TOKENS,
				ir,
				entry: "stmt",
				renderToken: renderSimpleToken,
				allowUnspacedValid: false,
				extras: [
					"return;",
					"return x;",
					"returnx;",
					"return x y;",
					"return xy;",
					"x + + 1;",
					"x ++ 1;",
					"x ++;",
					"x = = y;",
					"x == y;",
					"x == 1;",
					"if x return y else return z;",
					"ifx returny;"
				]
			}
		})
}

async function verifyDifferentialCase(
	oracle: HadalOracle,
	c: DifferentialCase,
	seed: number
): Promise<void> {
	const hadalRes = emitLark(c.ir, c.entry, { dialect: "hadal-lark" })
	expect(hadalRes._tag, `${c.label}: emitLark(hadal-lark) failed`).toBe("Ok")
	if (hadalRes._tag !== "Ok") return
	const hadalArt = hadalRes.artifact

	const openaiRes = emitLark(c.ir, c.entry, { dialect: "openai-lark" })
	if (hadalArt.stats.bytes <= 16_000) {
		expect(openaiRes._tag, `${c.label}: emitLark(openai-lark) failed`).toBe("Ok")
		if (openaiRes._tag === "Ok") {
			// Zero proprietary dialect: exact identical Lark grammar when within OpenAI 20 KiB auto-compact threshold!
			expect(openaiRes.artifact.grammar).toBe(hadalArt.grammar)
			expect(openaiRes.artifact.sha256).toBe(hadalArt.sha256)
		}
	} else if (hadalArt.stats.bytes <= 20_000) {
		const hadalFixed = emitLark(c.ir, c.entry, { dialect: "hadal-lark", compact: true })
		const openaiFixed = emitLark(c.ir, c.entry, { dialect: "openai-lark", compact: true })
		if (hadalFixed._tag === "Ok" && openaiFixed._tag === "Ok") {
			expect(openaiFixed.artifact.grammar).toBe(hadalFixed.artifact.grammar)
		}
	}

	const inputs = sampleUtf8Inputs(c.ir, c.entry, seed, c.renderToken, {
		targetCount: 24,
		maxTokens: 9,
		allowUnspacedValid: c.allowUnspacedValid,
		extras: c.extras
	})

	const resp = await oracle.query({
		lark: hadalArt.grammar,
		inputs,
		tape: true
	})

	expect(
		resp.compiled,
		`${c.label}: hadal refused grammar: ${resp.compiled ? "" : `${resp.code}: ${resp.message}`}\n${hadalArt.grammar}`
	).toBe(true)
	if (!resp.compiled) return

	expect(resp.sha256).toBe(hadalArt.sha256)
	expect(resp.results.length).toBe(inputs.length)

	if (hadalArt.guarantees.certifiedExact) {
		for (let i = 0; i < inputs.length; i += 1) {
			const text = inputs[i]!
			const bytes = toUtf8(text)
			const hadalAccepted = resp.results[i]!.accepted
			const typecombAccepted = recognizeInput(c.ir, c.entry, bytes)

			expect(
				hadalAccepted,
				`${c.label}: mismatch on ${JSON.stringify(text)} (hadal=${String(hadalAccepted)}, typecomb=${String(typecombAccepted)})\n${hadalArt.grammar}`
			).toBe(typecombAccepted)

			// Bonus: whenever unambiguous tape is returned, verify `evalTape` matches `parseTokens`!
			const tapeB64 = resp.results[i]!.tapeBase64
			if (hadalAccepted && tapeB64 !== undefined) {
				const decoded = decodeHdt1Base64(tapeB64)
				expect(decoded.sha256Hex).toBe(hadalArt.sha256)
				expect(decoded.text).toBe(text)
				if (decoded.unambiguous) {
					const lexed = c.tokenSet.lex(bytes)
					expect(lexed.invalid).toEqual([])
					const direct = parseTokens(c.ir, c.entry, lexed.tokens, bytes.length)
					const viaTape = evalTape(c.ir, c.entry, decoded.tapeBytes, hadalArt.tapeMap)
					if (direct._tag === "Parsed") {
						expect(viaTape).toEqual(direct)
					}
				}
			}
		}
	}
}

async function assertFullTapeParity<
	K extends string,
	Rules,
	N extends keyof Rules & string,
	SK extends string = string
>(
	oracle: HadalOracle,
	tokenSet: TokenSet<K, SK>,
	ir: CompiledIR,
	entry: N,
	validInputs: readonly string[],
	invalidInputs: readonly string[] = [],
	options: {
		readonly gluingStrategy?: "auto-separate" | "strict" | "allow-unsafe"
		readonly expectCertifiedExact?: boolean
	} = {}
): Promise<LarkArtifact<K, Rules[N]>> {
	const larkRes = emitLark<K, Rules[N]>(ir, entry, {
		dialect: "hadal-lark",
		...(options.gluingStrategy !== undefined ? { gluingStrategy: options.gluingStrategy } : {})
	})
	expect(larkRes._tag).toBe("Ok")
	if (larkRes._tag !== "Ok") {
		throw new Error(`emitLark failed: ${JSON.stringify(larkRes.problems)}`)
	}
	const artifact = larkRes.artifact
	if (options.expectCertifiedExact ?? true) {
		expect(artifact.guarantees.certifiedExact).toBe(true)
	}

	const allInputs = [...validInputs, ...invalidInputs]
	const resp = await oracle.query({
		lark: artifact.grammar,
		inputs: allInputs,
		tape: true
	})
	expect(
		resp.compiled,
		resp.compiled ? "" : `hadal refused: ${resp.code}: ${resp.message}\n${artifact.grammar}`
	).toBe(true)
	if (!resp.compiled) {
		throw new Error(`hadal refused: ${resp.message}`)
	}
	expect(resp.sha256).toBe(artifact.sha256)

	const compiled = createCompiledAdapter<K, Rules, SK>(tokenSet, ir)

	for (let i = 0; i < validInputs.length; i += 1) {
		const text = validInputs[i]!
		const bytes = toUtf8(text)
		const res = resp.results[i]!
		expect(res.accepted, `hadal should accept ${JSON.stringify(text)}`).toBe(true)
		expect(res.tapeBase64, `hadal should emit HDT1 tape for ${JSON.stringify(text)}`).toBeDefined()

		const decoded = decodeHdt1Base64(res.tapeBase64!)
		expect(decoded.magic).toBe("HDT1")
		expect(decoded.unambiguous, `expected unambiguous HDT1 tape for ${JSON.stringify(text)}`).toBe(
			true
		)
		expect(decoded.sha256Hex).toBe(artifact.sha256)
		expect(decoded.text).toBe(text)

		const lexed = tokenSet.lex(bytes)
		expect(lexed.invalid).toEqual([])
		const expectedParse = parseTokens<K, Rules[N]>(ir, entry, lexed.tokens, bytes.length)
		expect(expectedParse._tag, `typecomb should parse ${JSON.stringify(text)}`).toBe("Parsed")
		if (expectedParse._tag !== "Parsed") continue

		// 1. Direct `evalTape(ir, entry, tapeBytes, artifact.tapeMap)` — bit-for-bit AST + Span equality!
		const viaEvalTape: ParseResult<K, Rules[N]> = evalTape<K, Rules[N]>(
			ir,
			entry,
			decoded.tapeBytes,
			artifact.tapeMap
		)
		expect(viaEvalTape, `evalTape mismatch on ${JSON.stringify(text)}`).toEqual(expectedParse)

		// 2. Full `decodeFromTape()` Tier 0C path — self-contained binary HDT1 directly in `custom_tool_call.input`!
		const viaDecode = decodeFromTape<K, Rules, N>(
			compiled,
			artifact,
			"tool",
			makeCompletedToolResponse("tool", res.tapeBase64!)
		)
		expect(viaDecode).toEqual({
			_tag: "Ok",
			value: expectedParse.value,
			tier: "zero-parse-tape"
		})
	}

	for (let i = 0; i < invalidInputs.length; i += 1) {
		const text = invalidInputs[i]!
		const bytes = toUtf8(text)
		const res = resp.results[validInputs.length + i]!
		expect(res.accepted, `hadal should reject ${JSON.stringify(text)}`).toBe(false)
		expect(recognizeInput(ir, entry, bytes), `typecomb should reject ${JSON.stringify(text)}`).toBe(
			false
		)
	}

	return artifact
}

describe.skipIf(!HadalOracle.isAvailable())(
	"T-LARK-EQUIV & T-TAPE-EQUIV — Live hadal differential equivalence & HDT1 tape parity",
	() => {
		const oracle = new HadalOracle()

		afterAll(async () => {
			await oracle.close()
		})

		describe("T-LARK-EQUIV — Differential property suite against live hadal (>= 60 random grammars)", () => {
			it("Family 1: Plain CFGs (left/right/indirect recursion, nullable, opt/many/many1/sepBy) — 18 random grammars", async () => {
				let checked = 0
				await fc.assert(
					fc.asyncProperty(
						arbRandomCfg({ allowNullable: true }),
						fc.integer({ min: 1, max: 100_000 }),
						async ({ ir }, seed) => {
							const entry = ir.userRuleNames[0]!
							await verifyDifferentialCase(
								oracle,
								{
									label: `plain-cfg(${ir.userRuleNames.join(",")})`,
									tokenSet: ABC_TOKENS,
									ir,
									entry,
									renderToken: renderSimpleToken,
									allowUnspacedValid: true,
									extras: ["a", "b", "c", "a b c", "abc", "aa", "xyz"]
								},
								seed
							)
							checked += 1
						}
					),
					{ numRuns: 10, seed: 202601 }
				)

				await fc.assert(
					fc.asyncProperty(
						arbCombinatorCfg(),
						fc.integer({ min: 1, max: 100_000 }),
						async (c, seed) => {
							await verifyDifferentialCase(oracle, c, seed)
							checked += 1
						}
					),
					{ numRuns: 8, seed: 202602 }
				)

				expect(checked).toBe(18)
			})

			it("Family 2: Precedence expression grammars (left/right/nonAssoc, partial-order DAGs, indexed forbid) — 18 random grammars", async () => {
				let checked = 0
				await fc.assert(
					fc.asyncProperty(
						arbOperatorTable(),
						fc.integer({ min: 1, max: 100_000 }),
						async ({ ir }, seed) => {
							await verifyDifferentialCase(
								oracle,
								{
									label: "prec-table",
									tokenSet: OP_TOKENS,
									ir,
									entry: "expr",
									renderToken: (k) => OP_RENDER_MAP[k] ?? "7",
									allowUnspacedValid: true,
									extras: ["7", "(7)", "7 + 7 * 7", "7 < 7 < 7", "7 ^ 7 ^ 7", "- 7 !", "7 +"]
								},
								seed
							)
							checked += 1
						}
					),
					{ numRuns: 10, seed: 202603 }
				)

				await fc.assert(
					fc.asyncProperty(
						arbPrecDagAndForbid(),
						fc.integer({ min: 1, max: 100_000 }),
						async (c, seed) => {
							await verifyDifferentialCase(oracle, c, seed)
							checked += 1
						}
					),
					{ numRuns: 8, seed: 202604 }
				)

				expect(checked).toBe(18)
			})

			it("Family 3: notFollowedBy & indexed forbid dangling-else grammars — 10 random grammars", async () => {
				let checked = 0
				await fc.assert(
					fc.asyncProperty(
						arbNotFollowedByGrammar(),
						fc.integer({ min: 1, max: 100_000 }),
						async (c, seed) => {
							await verifyDifferentialCase(oracle, c, seed)
							checked += 1
						}
					),
					{ numRuns: 10, seed: 202605 }
				)
				expect(checked).toBe(10)
			})

			it("Family 4: Overlapping keywords & identifiers (& ~(...) subtraction, rx.exclude, asciiCaseInsensitive) — 12 random grammars", async () => {
				let checked = 0
				await fc.assert(
					fc.asyncProperty(
						arbKeywordOverlapGrammar(),
						fc.integer({ min: 1, max: 100_000 }),
						async (c, seed) => {
							await verifyDifferentialCase(oracle, c, seed)
							checked += 1
						}
					),
					{ numRuns: 12, seed: 202606 }
				)
				expect(checked).toBe(12)
			})

			it("Family 5: Gluing token pairs (Return+Ident, Plus+Plus, Eq+Eq, nullable bridges with WS+) — 12 random grammars", async () => {
				let checked = 0
				await fc.assert(
					fc.asyncProperty(
						arbGluingGrammar(),
						fc.integer({ min: 1, max: 100_000 }),
						async (c, seed) => {
							await verifyDifferentialCase(oracle, c, seed)
							checked += 1
						}
					),
					{ numRuns: 12, seed: 202607 }
				)
				expect(checked).toBe(12)
			})
		})

		describe("T-TAPE-EQUIV — Live End-to-End HDT1 Derivation Tape Parity (evalTape + decodeFromTape === parseTokens)", () => {
			it("Calc: full precedence + prefix `-` + postfix `!` + right-assoc `^` + `call(args)`", async () => {
				const TCalc = tokens({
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
					Space: { pattern: /\s+/u, skip: true }
				})

				type ExprAst =
					| { readonly tag: "num"; readonly value: number; readonly span: Span }
					| { readonly tag: "var"; readonly name: string; readonly span: Span }
					| { readonly tag: "pre"; readonly op: "-"; readonly arg: ExprAst; readonly span: Span }
					| { readonly tag: "post"; readonly op: "!"; readonly arg: ExprAst; readonly span: Span }
					| {
							readonly tag: "bin"
							readonly op: string
							readonly left: ExprAst
							readonly right: ExprAst
							readonly span: Span
					  }
					| {
							readonly tag: "call"
							readonly fn: string
							readonly args: readonly ExprAst[]
							readonly span: Span
					  }

				interface CalcRules {
					expr: ExprAst
					args: readonly ExprAst[]
				}

				const g = grammar(TCalc).define<CalcRules>((b) => ({
					expr: branches(
						prec.left(
							1,
							seq(b.ref("expr"), alt(b.tok("Plus"), b.tok("Minus")), b.ref("expr")).map(
								([left, op, right], span): ExprAst => ({
									tag: "bin",
									op: op.text,
									left,
									right,
									span
								})
							)
						),
						prec.left(
							2,
							seq(b.ref("expr"), alt(b.tok("Star"), b.tok("Slash")), b.ref("expr")).map(
								([left, op, right], span): ExprAst => ({
									tag: "bin",
									op: op.text,
									left,
									right,
									span
								})
							)
						),
						prec.right(
							3,
							seq(b.tok("Minus"), b.ref("expr")).map(([, arg], span): ExprAst => ({
								tag: "pre",
								op: "-",
								arg,
								span
							}))
						),
						prec.right(
							4,
							seq(b.ref("expr"), b.tok("Caret"), b.ref("expr")).map(
								([left, , right], span): ExprAst => ({
									tag: "bin",
									op: "^",
									left,
									right,
									span
								})
							)
						),
						prec.left(
							5,
							seq(b.ref("expr"), b.tok("Bang")).map(([arg], span): ExprAst => ({
								tag: "post",
								op: "!",
								arg,
								span
							}))
						),
						seq(b.tok("Ident"), opt(between(b.tok("LParen"), b.ref("args"), b.tok("RParen")))).map(
							([id, maybeArgs], span): ExprAst =>
								maybeArgs === null
									? { tag: "var", name: id.text, span }
									: { tag: "call", fn: id.text, args: maybeArgs, span }
						),
						seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
						b.tok("Num").map((t, span): ExprAst => ({ tag: "num", value: Number(t.text), span }))
					),
					args: sepBy(b.ref("expr"), b.tok("Comma"))
				}))

				const ir = buildCompiledIR(g)
				expect(ir.fast.entryTier.get("expr")).toBe("PRATT_CLEAN")

				await assertFullTapeParity<(typeof TCalc.kinds)[number], CalcRules, "expr", "Space">(
					oracle,
					TCalc,
					ir,
					"expr",
					[
						"42",
						"-2 ^ 3 ^ 4",
						"-2 ^ 2! + f(1, 2 * 3, g())!",
						"  (1 + 2) * (3 - 4) / 5!  ",
						"pow(x + 1, -y!, 2 ^ 3 ^ 2)",
						"--x!!",
						"h()"
					],
					["1 +", "(1 + 2", "f(1, )", "1 2", "!1"]
				)
			})

			it("JSON: full RFC 8259 recursive JSON combinator grammar", async () => {
				const TJson = tokens({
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

				const g = grammar(TJson).define<JsonRules>((b) => ({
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
					array: between(
						b.tok("LBracket"),
						sepBy(b.ref("value"), b.tok("Comma")),
						b.tok("RBracket")
					)
				}))

				const ir = buildCompiledIR(g)
				expect(ir.fast.entryTier.get("value")).toBe("LL1_CLEAN")

				await assertFullTapeParity<(typeof TJson.kinds)[number], JsonRules, "value", "Space">(
					oracle,
					TJson,
					ir,
					"value",
					[
						"null",
						"true",
						"false",
						"-123.45e+6",
						'"hello \\"world\\" \\u00e9 😀"',
						"{}",
						"[]",
						'  { "a": [1, true, false, null, {"nested": "ok"}], "b": [] }  ',
						'[{"id":1,"tags":["x","y"]},{"id":2,"tags":[]}]'
					],
					['{"a":}', "[1, 2,]", "tru", '{"a": 01}']
				)
			})

			it("Dangling-Else: both `notFollowedBy` and indexed `forbid` variants", async () => {
				const TIf = tokens({
					If: /if/u,
					Then: /then/u,
					Else: /else/u,
					Ident: /[a-z]+/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				type StmtAst =
					| { readonly tag: "var"; readonly name: string; readonly span: Span }
					| {
							readonly tag: "if"
							readonly cond: string
							readonly thenB: StmtAst
							readonly span: Span
					  }
					| {
							readonly tag: "ifElse"
							readonly cond: string
							readonly thenB: StmtAst
							readonly elseB: StmtAst
							readonly span: Span
					  }

				// 1. `notFollowedBy("Else")`
				const gNfb = grammar(TIf).define<{ stmt: StmtAst }>((b) => ({
					stmt: alt(
						b.notFollowedBy(
							seq(b.tok("If"), b.tok("Ident"), b.tok("Then"), b.ref("stmt")).map(
								([, c, , thenB], span): StmtAst => ({ tag: "if", cond: c.text, thenB, span })
							),
							"Else"
						),
						seq(
							b.tok("If"),
							b.tok("Ident"),
							b.tok("Then"),
							b.ref("stmt"),
							b.tok("Else"),
							b.ref("stmt")
						).map(([, c, , thenB, , elseB], span): StmtAst => ({
							tag: "ifElse",
							cond: c.text,
							thenB,
							elseB,
							span
						})),
						b.tok("Ident").map((t, span): StmtAst => ({ tag: "var", name: t.text, span }))
					)
				}))

				const validCases = [
					"a",
					"if a then b",
					"if a then b else c",
					"if a then if b then c else d",
					"if a then if b then c else d else e",
					"  if a then if b then if c then d else e else f  "
				]
				const invalidCases = ["if a then", "if a then b else", "if a thenb", "if if then a"]

				await assertFullTapeParity<(typeof TIf.kinds)[number], { stmt: StmtAst }, "stmt", "Space">(
					oracle,
					TIf,
					buildCompiledIR(gNfb),
					"stmt",
					validCases,
					invalidCases
				)

				// 2. Indexed `forbid` (`deepRight`)
				const gForbid = grammar(TIf).define<{ stmt: StmtAst }>((b) => ({
					stmt: branches(
						seq(
							b.tok("If"),
							b.tok("Ident"),
							b.tok("Then"),
							b.ref("stmt", { forbid: ["openIf"], forbidMode: "deepRight" }),
							b.tok("Else"),
							b.ref("stmt")
						).map(([, c, , thenB, , elseB], span): StmtAst => ({
							tag: "ifElse",
							cond: c.text,
							thenB,
							elseB,
							span
						})),
						prec.tagged(
							"openIf",
							seq(b.tok("If"), b.tok("Ident"), b.tok("Then"), b.ref("stmt")).map(
								([, c, , thenB], span): StmtAst => ({ tag: "if", cond: c.text, thenB, span })
							)
						),
						b.tok("Ident").map((t, span): StmtAst => ({ tag: "var", name: t.text, span }))
					)
				}))

				await assertFullTapeParity<(typeof TIf.kinds)[number], { stmt: StmtAst }, "stmt", "Space">(
					oracle,
					TIf,
					buildCompiledIR(gForbid),
					"stmt",
					validCases,
					invalidCases
				)
			})

			it("Precedence DAG (`&` vs `==`, incomparable: reject, with `+` tighter than both)", async () => {
				const TDag = tokens({
					Num: /[0-9]+/u,
					Plus: /\+/u,
					Amp: /&/u,
					Eq: /==/u,
					LParen: /\(/u,
					RParen: /\)/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				type DagAst =
					| { readonly tag: "num"; readonly n: number; readonly span: Span }
					| {
							readonly tag: "bin"
							readonly op: string
							readonly l: DagAst
							readonly r: DagAst
							readonly span: Span
					  }

				const g = grammar(TDag).define<{ expr: DagAst }>(
					(b) => ({
						expr: branches(
							prec.group(
								"add",
								seq(b.ref("expr"), b.tok("Plus"), b.ref("expr")).map(([l, , r], span): DagAst => ({
									tag: "bin",
									op: "+",
									l,
									r,
									span
								}))
							),
							prec.group(
								"bitAnd",
								seq(b.ref("expr"), b.tok("Amp"), b.ref("expr")).map(([l, , r], span): DagAst => ({
									tag: "bin",
									op: "&",
									l,
									r,
									span
								}))
							),
							prec.group(
								"eq",
								seq(b.ref("expr"), b.tok("Eq"), b.ref("expr")).map(([l, , r], span): DagAst => ({
									tag: "bin",
									op: "==",
									l,
									r,
									span
								}))
							),
							seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
							b.tok("Num").map((t, span): DagAst => ({ tag: "num", n: Number(t.text), span }))
						)
					}),
					{
						precedence: {
							expr: {
								groups: {
									add: { assoc: "left", tighterThan: ["bitAnd", "eq"] },
									bitAnd: { assoc: "left" },
									eq: { assoc: "nonAssoc" }
								},
								incomparable: "reject"
							}
						}
					}
				)

				await assertFullTapeParity<(typeof TDag.kinds)[number], { expr: DagAst }, "expr", "Space">(
					oracle,
					TDag,
					buildCompiledIR(g),
					"expr",
					[
						"1 + 2 & 3 + 4",
						"1 + 2 == 3 + 4",
						"(1 & 2) == 3",
						"1 & (2 == 3)",
						"1 & 2 & 3",
						"  (1 + 2 & 3) == (4 + 5)  "
					],
					["1 & 2 == 3", "1 == 2 & 3", "1 == 2 == 3", "1 + 2 & 3 == 4"]
				)
			})

			it("Anti-Gluing Keyword Language (`return x + if c then y else z`)", async () => {
				const TLang = tokens({
					Return: /return/u,
					If: /if/u,
					Then: /then/u,
					Else: /else/u,
					Ident: /[a-z]+/u,
					Num: /[0-9]+/u,
					Plus: /\+/u,
					LParen: /\(/u,
					RParen: /\)/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				type ExprAst =
					| { readonly tag: "id"; readonly name: string; readonly span: Span }
					| { readonly tag: "num"; readonly value: number; readonly span: Span }
					| {
							readonly tag: "add"
							readonly left: ExprAst
							readonly right: ExprAst
							readonly span: Span
					  }
					| {
							readonly tag: "cond"
							readonly test: ExprAst
							readonly cons: ExprAst
							readonly alt: ExprAst
							readonly span: Span
					  }

				interface LangRules {
					stmt: { readonly tag: "return"; readonly expr: ExprAst; readonly span: Span }
					expr: ExprAst
				}

				const g = grammar(TLang).define<LangRules>((b) => ({
					stmt: seq(b.tok("Return"), b.ref("expr")).map(([, expr], span) => ({
						tag: "return" as const,
						expr,
						span
					})),
					expr: branches(
						prec.right(
							1,
							seq(
								b.tok("If"),
								b.ref("expr"),
								b.tok("Then"),
								b.ref("expr"),
								b.tok("Else"),
								b.ref("expr")
							).map(([, test, , cons, , altExpr], span): ExprAst => ({
								tag: "cond",
								test,
								cons,
								alt: altExpr,
								span
							}))
						),
						prec.left(
							2,
							seq(b.ref("expr"), b.tok("Plus"), b.ref("expr")).map(
								([left, , right], span): ExprAst => ({ tag: "add", left, right, span })
							)
						),
						seq(b.tok("LParen"), b.ref("expr"), b.tok("RParen")).map(([, e]) => e),
						b.tok("Ident").map((t, span): ExprAst => ({ tag: "id", name: t.text, span })),
						b.tok("Num").map((t, span): ExprAst => ({ tag: "num", value: Number(t.text), span }))
					)
				}))

				const ir = buildCompiledIR(g)
				const artifact = await assertFullTapeParity<
					(typeof TLang.kinds)[number],
					LangRules,
					"stmt",
					"Space"
				>(
					oracle,
					TLang,
					ir,
					"stmt",
					[
						"return x + if c then y else z",
						"return if c then x + 1 else y + 2",
						"return x + y + z",
						"  return   x + if c then (if d then a else b) else z  "
					],
					[
						"returnx",
						"return ifc then y else z",
						"return if c theny else z",
						"return if c then y elsez",
						"return if"
					]
				)
				expect(artifact.warnings.some((w) => w._tag === "GluingSeparatorInserted")).toBe(true)
			})

			it("Deep right-recursive lists (550 items testing hadal Leo tape unfolding)", async () => {
				const TList = tokens({
					Num: /[0-9]+/u,
					Comma: /,/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				interface ConsList {
					readonly head: number
					readonly span: Span
					readonly tail: ConsList | null
				}

				const g = grammar(TList).define<{ list: ConsList }>((b) => ({
					list: alt(
						seq(b.tok("Num"), b.tok("Comma"), b.ref("list")).map(([h, , tail], span): ConsList => ({
							head: Number(h.text),
							span,
							tail
						})),
						b.tok("Num").map((h, span): ConsList => ({ head: Number(h.text), span, tail: null }))
					)
				}))

				const ir = buildCompiledIR(g)
				const items550 = Array.from({ length: 550 }, (_, i) => String(i + 1)).join(", ")
				const items25 = Array.from({ length: 25 }, (_, i) => String(i * 3)).join(",")

				await assertFullTapeParity<
					(typeof TList.kinds)[number],
					{ list: ConsList },
					"list",
					"Space"
				>(oracle, TList, ir, "list", ["1", items25, items550], ["", "1, ", ", 1", "1 2"])
			})

			it("Bounded rollback: `12.foo` under Num/Float/Dot/Ident passes BOTH hadal and typecomb with identical tape AST", async () => {
				const TRoll = tokens({
					Float: /[0-9]+\.[0-9]+/u,
					Num: /[0-9]+/u,
					Dot: /\./u,
					Ident: /[a-z]+/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				type RollAst =
					| { readonly tag: "float"; readonly raw: string; readonly span: Span }
					| { readonly tag: "int"; readonly raw: string; readonly span: Span }
					| {
							readonly tag: "prop"
							readonly target: RollAst
							readonly field: string
							readonly span: Span
					  }

				const g = grammar(TRoll).define<{ expr: RollAst }>((b) => ({
					expr: alt(
						b.tok("Float").map((t, span): RollAst => ({ tag: "float", raw: t.text, span })),
						b.tok("Num").map((t, span): RollAst => ({ tag: "int", raw: t.text, span })),
						seq(b.ref("expr"), b.tok("Dot"), b.tok("Ident")).map(
							([target, , id], span): RollAst => ({
								tag: "prop",
								target,
								field: id.text,
								span
							})
						)
					)
				}))

				const ir = buildCompiledIR(g)

				// Verify openai-lark still detects the 1-byte non-backtracking RollbackHazard
				const openaiRes = emitLark(ir, "expr", { dialect: "openai-lark" })
				expect(openaiRes._tag).toBe("Ok")
				if (openaiRes._tag === "Ok") {
					expect(openaiRes.artifact.guarantees.rollbackFree).toBe(false)
					expect(openaiRes.artifact.warnings.some((w) => w._tag === "RollbackHazard")).toBe(true)
				}

				// With FOLLOW(Dot) = { Ident } gluing refinement, `(Num, Dot)` does NOT false-positive as
				// gluing: `dialect: "hadal-lark"` certifies `certifiedExact === true` AND live `hadal`
				// accepts `"12.foo"` via bounded last-accept rollback with identical HDT1 tape AST!
				const hadalArt = await assertFullTapeParity<
					(typeof TRoll.kinds)[number],
					{ expr: RollAst },
					"expr",
					"Space"
				>(
					oracle,
					TRoll,
					ir,
					"expr",
					["12.foo", "12.foo.bar", "3.14", "3.14.abs", "42", "  12.foo.baz  ", "0.5.round.str"],
					["12.", ".foo", "12.3.4", "12..foo"]
				)
				expect(hadalArt.guarantees.certifiedExact).toBe(true)
				expect(hadalArt.guarantees.rollbackFree).toBe(true)

				// Also verify certified-exact `dialect: "hadal-lark"` bounded rollback when the
				// dot+ident suffix is lexed as `Prop: /\.[a-z]+/u` (zero gluing false positive).
				const TPropRoll = tokens({
					Float: /[0-9]+\.[0-9]+/u,
					Num: /[0-9]+/u,
					Prop: /\.[a-z]+/u,
					Space: { pattern: /\s+/u, skip: true }
				})
				const gProp = grammar(TPropRoll).define<{ expr: RollAst }>((b) => ({
					expr: alt(
						b.tok("Float").map((t, span): RollAst => ({ tag: "float", raw: t.text, span })),
						b.tok("Num").map((t, span): RollAst => ({ tag: "int", raw: t.text, span })),
						seq(b.ref("expr"), b.tok("Prop")).map(([target, prop], span): RollAst => ({
							tag: "prop",
							target,
							field: prop.text.slice(1),
							span
						}))
					)
				}))
				const irProp = buildCompiledIR(gProp)
				const oaiProp = emitLark(irProp, "expr", { dialect: "openai-lark" })
				expect(oaiProp._tag).toBe("Ok")
				if (oaiProp._tag === "Ok") {
					expect(oaiProp.artifact.guarantees.rollbackFree).toBe(false)
				}
				const hadalPropArt = await assertFullTapeParity<
					(typeof TPropRoll.kinds)[number],
					{ expr: RollAst },
					"expr",
					"Space"
				>(
					oracle,
					TPropRoll,
					irProp,
					"expr",
					["12.foo", "12.foo.bar", "3.14", "3.14.abs", "42", "  12.foo.baz  "],
					["12.", ".foo", "12.3.4", "12..foo"]
				)
				expect(hadalPropArt.guarantees.rollbackFree).toBe(true)
			})

			it("Indirect left recursion (`A -> B x | a; B -> A y | b`) produces bit-for-bit identical HDT1 tape AST", async () => {
				const TInd = tokens({
					a: /a/u,
					b: /b/u,
					x: /x/u,
					y: /y/u,
					Space: { pattern: /\s+/u, skip: true }
				})

				type AstA =
					| { readonly tag: "a"; readonly span: Span }
					| { readonly tag: "Bx"; readonly inner: AstB; readonly span: Span }
				type AstB =
					| { readonly tag: "b"; readonly span: Span }
					| { readonly tag: "Ay"; readonly inner: AstA; readonly span: Span }

				const g = grammar(TInd).define<{ A: AstA; B: AstB }>((b) => ({
					A: alt(
						seq(b.ref("B"), b.tok("x")).map(([inner], span): AstA => ({ tag: "Bx", inner, span })),
						b.tok("a").map((_, span): AstA => ({ tag: "a", span }))
					),
					B: alt(
						seq(b.ref("A"), b.tok("y")).map(([inner], span): AstB => ({ tag: "Ay", inner, span })),
						b.tok("b").map((_, span): AstB => ({ tag: "b", span }))
					)
				}))

				await assertFullTapeParity<(typeof TInd.kinds)[number], { A: AstA; B: AstB }, "A", "Space">(
					oracle,
					TInd,
					buildCompiledIR(g),
					"A",
					["a", "b x", "a y x", "b x y x", "a y x y x", "  b x y x y x  "],
					["b", "a y", "b x y", "x", ""]
				)
			})

			it("Mixed gluing boundary & multi-skip ws_req (`-4`, `not x`, `\\pm x`, `x \\, y`) preserves 100% exact HDT1 parity", async () => {
				const TMixed = tokens({
					Space: { pattern: /[ \t]+/u, skip: true },
					TexSp: { pattern: /\\(?:,|quad)/u, skip: true },
					Pm: /\\pm/u,
					Not: /not/u,
					Minus: /-/u,
					Plus: /\+/u,
					Num: /[0-9]+/u,
					Ident: /[a-z]+/u,
					UnknownCmd: /\\[a-z]+/u
				})

				type MixAst =
					| { readonly tag: "num"; readonly v: string; readonly span: Span }
					| { readonly tag: "id"; readonly v: string; readonly span: Span }
					| {
							readonly tag: "unary"
							readonly op: string
							readonly arg: MixAst
							readonly span: Span
					  }
					| {
							readonly tag: "bin"
							readonly op: string
							readonly l: MixAst
							readonly r: MixAst
							readonly span: Span
					  }

				const g = grammar(TMixed).define<{ expr: MixAst }>((b) => ({
					expr: branches(
						prec.left(
							1,
							seq(
								b.ref("expr"),
								alt(b.tok("Plus"), b.tok("Minus"), b.tok("Pm")),
								b.ref("expr")
							).map(([l, op, r], span): MixAst => ({ tag: "bin", op: op.text, l, r, span }))
						),
						prec.right(
							2,
							seq(alt(b.tok("Minus"), b.tok("Pm"), b.tok("Not")), b.ref("expr")).map(
								([op, arg], span): MixAst => ({ tag: "unary", op: op.text, arg, span })
							)
						),
						b.tok("Num").map((t, span): MixAst => ({ tag: "num", v: t.text, span })),
						b.tok("Ident").map((t, span): MixAst => ({ tag: "id", v: t.text, span }))
					)
				}))

				const ir = buildCompiledIR(g)
				const art = await assertFullTapeParity<
					(typeof TMixed.kinds)[number],
					{ expr: MixAst },
					"expr",
					"Space" | "TexSp"
				>(
					oracle,
					TMixed,
					ir,
					"expr",
					[
						"-4",
						"-x",
						"1+2",
						"a-b",
						"not x",
						"not 4",
						"notx",
						"\\pm 4",
						"\\pm4",
						"\\pm x",
						"\\pm\\, x",
						"a \\pm b",
						"a\\pm\\, b",
						"not -4",
						"-not x"
					],
					["\\pmx", "\\pm\\quadx", "not\\quadx", "\\foo"]
				)
				expect(art.guarantees.certifiedExact).toBe(true)
			})
		})
	}
)
