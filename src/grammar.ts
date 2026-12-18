import type { Token } from "./errors.ts"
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
import type { TokenSet, TokenSetInternal } from "./tokens.ts"

export type { PrecBranch, PrecBranchOptions, RefOptions, RuleBody }

export interface GrammarBuilder<K extends string, Rules> {
	tok<N extends K>(kind: N): Parser<Token<N>, "nonempty">
	ref<N extends keyof Rules & string>(name: N, options?: RefOptions): Parser<Rules[N], Nullability>
	notFollowedBy<T, N extends Nullability>(
		p: Parser<T, N>,
		...kinds: readonly [K, ...K[]]
	): Parser<T, N>
}

const numPrec = <T>(
	assoc: "left" | "right" | "nonAssoc",
	level: number,
	body: Parser<T, Nullability>,
	options?: PrecBranchOptions
): PrecBranch<T> =>
	createPrecBranch<T>({
		node: getParserNode(body),
		prec: { tag: "Numeric", level, assoc },
		branchTag: options?.tag ?? null
	})

export const prec = {
	left: <T>(
		level: number,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> => numPrec("left", level, body, options),
	right: <T>(
		level: number,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> => numPrec("right", level, body, options),
	nonAssoc: <T>(
		level: number,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> => numPrec("nonAssoc", level, body, options),
	group: <T>(
		group: string,
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> =>
		createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Group", group },
			branchTag: options?.tag ?? null
		}),
	asymmetric: <T>(
		bounds: { readonly left: number | string; readonly right: number | string },
		body: Parser<T, Nullability>,
		options?: PrecBranchOptions
	): PrecBranch<T> =>
		createPrecBranch<T>({
			node: getParserNode(body),
			prec: { tag: "Asymmetric", left: bounds.left, right: bounds.right },
			branchTag: options?.tag ?? null
		}),
	tagged: <T>(tag: string, body: Parser<T, Nullability>): PrecBranch<T> =>
		createPrecBranch<T>({ node: getParserNode(body), prec: null, branchTag: tag })
} as const

export function branches<
	const Bs extends readonly [
		Parser<unknown, Nullability> | PrecBranch<unknown>,
		...(Parser<unknown, Nullability> | PrecBranch<unknown>)[]
	]
>(...bs: Bs): RuleBody<ValueOf<Bs[number]>> {
	const branchList: BranchNode[] = bs.map((entry) => {
		const pn = tryGetPrecBranchNode(entry)
		if (pn !== undefined) return pn
		const node = tryGetParserNode(entry)
		if (node !== undefined) return { node, prec: null, branchTag: null }
		throw new Error("Invalid branch passed to branches()")
	})
	return createRuleBody<ValueOf<Bs[number]>>({ tag: "Branches", branches: branchList })
}

export interface PrecGroupSpec {
	readonly assoc?: "left" | "right" | "nonAssoc"
	readonly tighterThan?: readonly string[]
}
export interface PrecDagSpec {
	readonly groups: Readonly<Record<string, PrecGroupSpec>>
	readonly incomparable?: "reject" | "ambiguous"
}
export interface DefineOptions<Rules> {
	readonly labels?: { readonly [N in keyof Rules]?: string }
	readonly precedence?: { readonly [N in keyof Rules]?: PrecDagSpec }
}
export interface Grammar<K extends string, Rules, SK extends string = string> {
	readonly _grammar?: () => readonly [K, Rules, SK]
}
export interface GrammarDef {
	readonly id: GrammarId
	readonly tokens: TokenSetInternal
	readonly tokenSet: unknown
	readonly ruleOrder: readonly string[]
	readonly rules: ReadonlyMap<string, BodyNode>
	readonly labels: ReadonlyMap<string, string>
	readonly precedence: ReadonlyMap<string, PrecDagSpec>
}

const grammarDefs = new WeakMap<object, GrammarDef>()

export function getGrammarDef(g: object): GrammarDef {
	const def = grammarDefs.get(g)
	if (def === undefined)
		throw new Error("Invalid Grammar instance (not created by grammar().define())")
	return def
}

function recordToMap<V>(rec: Readonly<Record<string, V | undefined>> | undefined): Map<string, V> {
	const out = new Map<string, V>()
	if (rec !== undefined) {
		for (const [k, v] of Object.entries(rec)) if (v !== undefined) out.set(k, v)
	}
	return out
}

export function grammar<K extends string, SK extends string = string>(
	tokenSet: TokenSet<K, SK>
): {
	define<Rules extends object>(
		build: (g: GrammarBuilder<K, Rules>) => {
			readonly [N in keyof Rules]: Parser<Rules[N], Nullability> | RuleBody<Rules[N]>
		},
		options?: DefineOptions<Rules>
	): Grammar<K, Rules, SK>
} {
	return {
		define<Rules extends object>(
			build: (g: GrammarBuilder<K, Rules>) => {
				readonly [N in keyof Rules]: Parser<Rules[N], Nullability> | RuleBody<Rules[N]>
			},
			options?: DefineOptions<Rules>
		): Grammar<K, Rules, SK> {
			const id: GrammarId = Symbol("typecomb.grammar")
			const built = build({
				tok: <N extends K>(kind: N) => createParser<Token<N>, "nonempty">({ tag: "Tok", kind }),
				ref: <N extends keyof Rules & string>(name: N, refOptions?: RefOptions) =>
					createParser<Rules[N], Nullability>({
						tag: "Ref",
						grammar: id,
						rule: name,
						refOpts: refOptions ?? null
					}),
				notFollowedBy: <T, N extends Nullability>(
					p: Parser<T, N>,
					...kinds: readonly [K, ...K[]]
				) =>
					createParser<T, N>({ tag: "NotFollowedBy", inner: getParserNode(p), kinds: [...kinds] })
			})
			const ruleOrder: string[] = []
			const rules = new Map<string, BodyNode>()
			for (const [key, entry] of Object.entries(built)) {
				ruleOrder.push(key)
				if (typeof entry !== "object" || entry === null) {
					throw new Error(`Rule "${key}" did not return a valid Parser or RuleBody`)
				}
				const body = tryGetRuleBodyNode(entry)
				if (body !== undefined) rules.set(key, body)
				else {
					const node = tryGetParserNode(entry)
					if (node === undefined)
						throw new Error(`Rule "${key}" did not return a valid Parser or RuleBody`)
					rules.set(key, { tag: "Plain", node })
				}
			}
			const gObj: Grammar<K, Rules, SK> = {}
			grammarDefs.set(gObj, {
				id,
				tokens: tokenSet._internal,
				tokenSet,
				ruleOrder,
				rules,
				labels: recordToMap<string>(options?.labels),
				precedence: recordToMap<PrecDagSpec>(options?.precedence)
			})
			return gObj
		}
	}
}
