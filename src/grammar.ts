import {
	assertNever,
	type ErrorHint,
	type Expectation,
	type ParseError,
	type Token
} from "./errors.ts"
import { type ErasedResolver, eraseResolver, recoverKind, recoverToken } from "./internal/erased.ts"
import type { TokenSet, TokenSetInternal } from "./lex/types.ts"
import {
	type BodyNode,
	type BranchNode,
	createParser,
	createPrecBranch,
	createRuleBody,
	type GrammarId,
	getParserNode,
	type Nullability,
	type Parser,
	type PrecBranch,
	type PrecBranchOptions,
	type RefOptions,
	type RuleBody,
	tryGetParserNode,
	tryGetPrecBranchNode,
	tryGetRuleBodyNode,
	type ValueOf
} from "./parser.ts"
import type { ParseResult } from "./results.ts"
import type { Span } from "./span.ts"

export type { PrecBranch, PrecBranchOptions, RefOptions, RuleBody }

export interface ParseState<K extends string, T> {
	/** Number of tokens fed so far. */
	readonly position: number
	/** True if the tokens fed so far form a complete parse of the entry rule. */
	readonly canFinish: boolean
	/** True if some continuation (possibly empty) leads to a complete parse. */
	readonly alive: boolean
	/** Exact continuations. Empty for a dead state. */
	expected(): readonly Expectation<K>[]
	/** Pure: returns a new state and never changes this one. Feeding a dead state returns a dead state. */
	feed(token: Token<K>): ParseState<K, T>
	/** Ends input at endOffset and evaluates the result. */
	finish(endOffset: number): ParseResult<K, T>
}

export interface GrammarBuilder<K extends string, Rules> {
	tok<N extends K>(kind: N): Parser<Token<N>, "nonempty">
	ref<N extends keyof Rules & string>(name: N, options?: RefOptions): Parser<Rules[N], Nullability>
	/** Tagged token-level follow restriction bound to this grammar's closed token vocabulary K. */
	notFollowedBy<T, N extends Nullability>(
		p: Parser<T, N>,
		...kinds: readonly [K, ...K[]]
	): Parser<T, N>
}

export const prec = {
	left<T>(level: number, body: Parser<T, Nullability>, options?: PrecBranchOptions): PrecBranch<T> {
		return createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Numeric", level, assoc: "left" },
			branchTag: options?.tag ?? null
		})
	},

	right<T>(
		level: number,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> {
		return createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Numeric", level, assoc: "right" },
			branchTag: options?.tag ?? null
		})
	},

	nonAssoc<T>(
		level: number,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> {
		return createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Numeric", level, assoc: "nonAssoc" },
			branchTag: options?.tag ?? null
		})
	},

	/** Assigns a branch to a named group in a partial-order Precedence DAG. */
	group<T>(
		groupName: string,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> {
		return createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Group", group: groupName },
			branchTag: options?.tag ?? null
		})
	},

	/** Asymmetric corner bounds (e.g. JS/C ternary `a ? b : c = d`): left corner binds at `left`, right at `right`. */
	asymmetric<T>(
		bounds: { readonly left: number | string; readonly right: number | string },
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> {
		return createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Asymmetric", left: bounds.left, right: bounds.right },
			branchTag: options?.tag ?? null
		})
	},

	/** Tags a non-operator (closed) branch so it can be excluded by `g.ref(rule, { forbid: [tag] })`. */
	tagged<T>(tag: string, body: Parser<T, Nullability>): PrecBranch<T> {
		return createPrecBranch<T>({
			node: getParserNode(body),
			prec: null,
			branchTag: tag
		})
	}
} as const

export function branches<
	const Bs extends readonly [
		Parser<unknown, Nullability> | PrecBranch<unknown>,
		...(Parser<unknown, Nullability> | PrecBranch<unknown>)[]
	]
>(...bs: Bs): RuleBody<ValueOf<Bs[number]>> {
	const branchList: BranchNode[] = []
	for (const entry of bs) {
		const precNode = tryGetPrecBranchNode(entry)
		if (precNode !== undefined) {
			branchList.push(precNode)
			continue
		}
		const parserNode = tryGetParserNode(entry)
		if (parserNode !== undefined) {
			branchList.push({ node: parserNode, prec: null, branchTag: null })
			continue
		}
		throw new Error("Invalid branch passed to branches()")
	}
	return createRuleBody<ValueOf<Bs[number]>>({
		tag: "Branches",
		branches: branchList
	})
}

export type Resolver<T> = (candidates: readonly [T, T, ...T[]], span: Span) => T

export interface PrecGroupSpec {
	readonly assoc?: "left" | "right" | "nonAssoc"
	/** Group names that bind strictly looser than this group (DAG edge: this > looser). */
	readonly tighterThan?: readonly string[]
}

export interface PrecDagSpec {
	readonly groups: Readonly<Record<string, PrecGroupSpec>>
	/**
	 * Behavior when two adjacent operators belong to incomparable DAG groups (e.g., `&` vs `==`):
	 * - `"reject"` (default, Rust/Zig style): requires explicit parentheses;
	 * - `"ambiguous"`: leaves both parses admitted (reported as `Ambiguous` unless resolved).
	 */
	readonly incomparable?: "reject" | "ambiguous"
}

/**
 * Post-failure verified-error hook (Parsley pattern): invoked ONLY when strict parsing fails,
 * so it has zero happy-path cost and never perturbs G6 `expected()`.
 */
export type DiagnoseHook<K extends string> = (
	error: ParseError<K>,
	tokens: readonly Token<K>[],
	state: ParseState<K, unknown>
) => ErrorHint | null

export type ErasedDiagnoseHook = (
	error: ParseError<string>,
	tokens: readonly Token<string>[],
	state: ParseState<string, unknown>
) => ErrorHint | null

export interface DefineOptions<K extends string, Rules> {
	/** Human-readable names reported by expected() instead of the rule's first tokens. */
	readonly labels?: { readonly [N in keyof Rules]?: string }
	/** Ambiguity resolvers. */
	readonly resolve?: { readonly [N in keyof Rules]?: Resolver<Rules[N]> }
	/** Partial-order precedence DAGs per operator rule or shared across an operator clique. */
	readonly precedence?: { readonly [N in keyof Rules]?: PrecDagSpec }
	/**
	 * Mutually recursive rules sharing one operator precedence clique (Afroozeh SLE 2013).
	 * Corner bounds `(lMask, rMask)` propagate across direct calls between rules in the same clique.
	 */
	readonly cliques?: readonly (readonly (keyof Rules & string)[])[]
	/** Optional post-failure diagnostic hooks. */
	readonly diagnose?: readonly DiagnoseHook<K>[]
}

export interface Grammar<K extends string, Rules, SK extends string = string> {
	readonly _grammar?: () => readonly [K, Rules, SK] // phantom
}

// ---- Internal GrammarDef storage ----

export interface GrammarDef {
	readonly id: GrammarId
	readonly tokens: TokenSetInternal
	readonly tokenSet: unknown
	readonly ruleOrder: readonly string[]
	readonly rules: ReadonlyMap<string, BodyNode>
	readonly labels: ReadonlyMap<string, string>
	readonly resolvers: ReadonlyMap<string, ErasedResolver>
	readonly precedence: ReadonlyMap<string, PrecDagSpec>
	readonly cliques: readonly (readonly string[])[]
	readonly diagnose: readonly ErasedDiagnoseHook[]
}

const grammarDefs = new WeakMap<object, GrammarDef>()

export function getGrammarDef(g: object): GrammarDef {
	const def = grammarDefs.get(g)
	if (def === undefined) {
		throw new Error("Invalid Grammar instance (not created by grammar().define())")
	}
	return def
}

function narrowExpectation<K extends string>(e: Expectation<string>): Expectation<K> {
	switch (e._tag) {
		case "Token":
			return e.display !== undefined
				? { _tag: "Token", kind: recoverKind<K>(e.kind), display: e.display }
				: { _tag: "Token", kind: recoverKind<K>(e.kind) }
		case "Label":
			return e
		case "End":
			return e
		default:
			return assertNever(e)
	}
}

function narrowParseError<K extends string>(error: ParseError<string>): ParseError<K> {
	switch (error._tag) {
		case "InvalidCharacters":
			return error
		case "CapacityExceeded":
			return error
		case "UnexpectedToken":
			return {
				_tag: "UnexpectedToken",
				token: recoverToken<K>(error.token),
				tokenIndex: error.tokenIndex,
				expected: error.expected.map((e) => narrowExpectation<K>(e)),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
		case "UnexpectedEnd":
			return {
				_tag: "UnexpectedEnd",
				offset: error.offset,
				expected: error.expected.map((e) => narrowExpectation<K>(e)),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
		default:
			return assertNever(error)
	}
}

function narrowParseState<K extends string>(
	state: ParseState<string, unknown>
): ParseState<K, unknown> {
	return {
		get position(): number {
			return state.position
		},
		get canFinish(): boolean {
			return state.canFinish
		},
		get alive(): boolean {
			return state.alive
		},
		expected(): readonly Expectation<K>[] {
			return state.expected().map((e) => narrowExpectation<K>(e))
		},
		feed(token: Token<K>): ParseState<K, unknown> {
			return narrowParseState<K>(state.feed(token))
		},
		finish(endOffset: number): ParseResult<K, unknown> {
			const res = state.finish(endOffset)
			if (res._tag === "Rejected") {
				return { _tag: "Rejected", error: narrowParseError<K>(res.error) }
			}
			return res
		}
	}
}

function eraseDiagnoseHook<K extends string>(hook: DiagnoseHook<K>): ErasedDiagnoseHook {
	return (error, tokens, state) => {
		const narrowedTokens: Token<K>[] = []
		for (const tok of tokens) {
			narrowedTokens.push(recoverToken<K>(tok))
		}
		return hook(narrowParseError<K>(error), narrowedTokens, narrowParseState<K>(state))
	}
}

export function grammar<K extends string, SK extends string = string>(
	tokens: TokenSet<K, SK>
): {
	define<Rules extends object>(
		build: (g: GrammarBuilder<K, Rules>) => {
			readonly [N in keyof Rules]: Parser<Rules[N], Nullability> | RuleBody<Rules[N]>
		},
		options?: DefineOptions<K, Rules>
	): Grammar<K, Rules, SK>
} {
	return {
		define<Rules extends object>(
			build: (g: GrammarBuilder<K, Rules>) => {
				readonly [N in keyof Rules]: Parser<Rules[N], Nullability> | RuleBody<Rules[N]>
			},
			options?: DefineOptions<K, Rules>
		): Grammar<K, Rules, SK> {
			const id: GrammarId = Symbol("typecomb.grammar")

			const builder: GrammarBuilder<K, Rules> = {
				tok<N extends K>(kind: N): Parser<Token<N>, "nonempty"> {
					return createParser<Token<N>, "nonempty">({
						tag: "Tok",
						kind
					})
				},
				ref<N extends keyof Rules & string>(
					name: N,
					refOptions?: RefOptions
				): Parser<Rules[N], Nullability> {
					return createParser<Rules[N], Nullability>({
						tag: "Ref",
						grammar: id,
						rule: name,
						refOpts: refOptions ?? null
					})
				},
				notFollowedBy<T, N extends Nullability>(
					p: Parser<T, N>,
					...kinds: readonly [K, ...K[]]
				): Parser<T, N> {
					return createParser<T, N>({
						tag: "NotFollowedBy",
						inner: getParserNode(p),
						kinds: [...kinds]
					})
				}
			}

			const built = build(builder)
			const ruleOrder: string[] = []
			const ruleMap = new Map<string, BodyNode>()

			for (const key in built) {
				if (Object.hasOwn(built, key)) {
					const entry = built[key]
					ruleOrder.push(key)
					const bodyNode = tryGetRuleBodyNode(entry)
					if (bodyNode !== undefined) {
						ruleMap.set(key, bodyNode)
						continue
					}
					const parserNode = tryGetParserNode(entry)
					if (parserNode !== undefined) {
						ruleMap.set(key, { tag: "Plain", node: parserNode })
						continue
					}
					throw new Error(`Rule "${key}" did not return a valid Parser or RuleBody`)
				}
			}

			const labelMap = new Map<string, string>()
			if (options?.labels !== undefined) {
				const labels = options.labels
				for (const key in labels) {
					if (Object.hasOwn(labels, key)) {
						const val = labels[key]
						if (val !== undefined) {
							labelMap.set(key, val)
						}
					}
				}
			}

			const resolverMap = new Map<string, ErasedResolver>()
			if (options?.resolve !== undefined) {
				const resolve = options.resolve
				for (const key in resolve) {
					if (Object.hasOwn(resolve, key)) {
						const fn = resolve[key]
						if (fn !== undefined) {
							resolverMap.set(key, eraseResolver(fn))
						}
					}
				}
			}

			const precMap = new Map<string, PrecDagSpec>()
			if (options?.precedence !== undefined) {
				const precedence = options.precedence
				for (const key in precedence) {
					if (Object.hasOwn(precedence, key)) {
						const spec = precedence[key]
						if (spec !== undefined) {
							precMap.set(key, spec)
						}
					}
				}
			}

			const cliques: readonly (readonly string[])[] =
				options?.cliques !== undefined ? options.cliques.map((c) => [...c]) : []

			const diagnose: ErasedDiagnoseHook[] = []
			if (options?.diagnose !== undefined) {
				for (const hook of options.diagnose) {
					diagnose.push(eraseDiagnoseHook(hook))
				}
			}

			const grammarObj: Grammar<K, Rules, SK> = {}
			grammarDefs.set(grammarObj, {
				id,
				tokens: tokens._internal,
				tokenSet: tokens,
				ruleOrder,
				rules: ruleMap,
				labels: labelMap,
				resolvers: resolverMap,
				precedence: precMap,
				cliques,
				diagnose
			})

			return grammarObj
		}
	}
}
