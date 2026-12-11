import { type ErasedMapFn, eraseMap } from "./internal/erased.ts"
import type { Span } from "./span.ts"

/**
 * Static 3-valued nullability lattice (Kleene logic):
 * - "nonempty": statically guaranteed to consume >= 1 token.
 * - "nullable": statically known to match epsilon.
 * - Nullability ("nonempty" | "nullable"): unknown at TS type level (e.g. recursive `g.ref()`);
 *   verified globally by `compile()` via Tarjan SCC cycle detection.
 */
export type Nullability = "nonempty" | "nullable"

export interface Parser<T, N extends Nullability = Nullability> {
	readonly _value?: () => T // phantom, covariant
	readonly _nullability?: () => N // phantom, covariant
	map<U>(fn: (value: T, span: Span) => U): Parser<U, N>
}

export interface RefOptions {
	/**
	 * Indexed priority / branch exclusion (SDF3 `P <k> .> Q`):
	 * forbids the named precedence groups or branch tags at this call site.
	 * `mode: "shallow"` (default) forbids them at the immediate root of the callee;
	 * `mode: "deepLeft"` / `"deepRight"` propagates along the open left or right spine.
	 */
	readonly forbid?: readonly string[]
	readonly forbidMode?: "shallow" | "deepLeft" | "deepRight"
}

/** A branch annotated with operator precedence or a named exclusion tag. Usable only inside branches(). */
export interface PrecBranch<T> {
	readonly _tag: "PrecBranch"
	readonly _value?: () => T
}

/** The body of an operator or disambiguated rule. Usable only as a rule's whole body. */
export interface RuleBody<T> {
	readonly _tag: "RuleBody"
	readonly _value?: () => T
}

export interface PrecBranchOptions {
	/** Optional branch tag name usable in `g.ref(rule, { forbid: [tag] })` indexed exclusions. */
	readonly tag?: string
}

export type ValueOf<P> =
	P extends Parser<infer T, Nullability> ? T : P extends PrecBranch<infer T> ? T : never

export type NullOf<P> = P extends Parser<unknown, infer N> ? N : Nullability

type IsExact<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false

type HasExactNonEmpty<Ps extends readonly Parser<unknown, Nullability>[]> = true extends {
	[I in keyof Ps]: IsExact<NullOf<Ps[I]>, "nonempty">
}[number]
	? true
	: false

type HasExactNullable<Ps extends readonly Parser<unknown, Nullability>[]> = true extends {
	[I in keyof Ps]: IsExact<NullOf<Ps[I]>, "nullable">
}[number]
	? true
	: false

export type SeqNull<Ps extends readonly Parser<unknown, Nullability>[]> =
	HasExactNonEmpty<Ps> extends true
		? "nonempty"
		: [NullOf<Ps[number]>] extends ["nullable"]
			? "nullable"
			: Nullability

export type AltNull<Ps extends readonly Parser<unknown, Nullability>[]> =
	HasExactNullable<Ps> extends true
		? "nullable"
		: [NullOf<Ps[number]>] extends ["nonempty"]
			? "nonempty"
			: Nullability

/** Rejects parsers statically known to be "nullable", while allowing "nonempty" and recursive `Nullability`. */
export type GuardNonEmpty<N extends Nullability, Msg extends string> = ["nonempty"] extends [N]
	? unknown
	: { readonly __typecomb_error: Msg }

// ---- Internal combinator IR nodes ----

export type GrammarId = symbol

export interface JsonObjectField {
	readonly key: string
	readonly schema: JsonSchemaNode
	readonly optional: boolean
}

export type JsonSchemaNode =
	| {
			readonly tag: "String"
			readonly pattern?: string
			readonly minLength?: number
			readonly maxLength?: number
	  }
	| {
			readonly tag: "Number"
			readonly minimum?: number
			readonly maximum?: number
			readonly exclusiveMinimum?: number
			readonly exclusiveMaximum?: number
	  }
	| {
			readonly tag: "Integer"
			readonly minimum?: number
			readonly maximum?: number
	  }
	| { readonly tag: "Boolean" }
	| { readonly tag: "Null" }
	| { readonly tag: "Literal"; readonly value: string | number | boolean }
	| {
			readonly tag: "Array"
			readonly item: JsonSchemaNode
			readonly minItems?: number
			readonly maxItems?: number
	  }
	| {
			readonly tag: "Object"
			readonly fields: readonly JsonObjectField[]
	  }
	| {
			readonly tag: "Union"
			readonly options: readonly JsonSchemaNode[]
	  }

export type PrecAnnotation =
	| {
			readonly tag: "Numeric"
			readonly level: number
			readonly assoc: "left" | "right" | "nonAssoc"
	  }
	| {
			readonly tag: "Group"
			readonly group: string
	  }
	| {
			readonly tag: "Asymmetric"
			readonly left: number | string
			readonly right: number | string
	  }

export type PNode =
	| { readonly tag: "Tok"; readonly kind: string }
	| {
			readonly tag: "Ref"
			readonly grammar: GrammarId
			readonly rule: string
			readonly refOpts: RefOptions | null
	  }
	| { readonly tag: "Succeed"; readonly value: unknown }
	| { readonly tag: "Seq"; readonly parts: readonly PNode[] }
	| { readonly tag: "Alt"; readonly options: readonly PNode[] }
	| { readonly tag: "Map"; readonly inner: PNode; readonly fn: ErasedMapFn }
	| { readonly tag: "Opt"; readonly inner: PNode }
	| { readonly tag: "Many"; readonly inner: PNode; readonly min: 0 | 1 }
	| { readonly tag: "SepBy"; readonly item: PNode; readonly sep: PNode; readonly min: 0 | 1 }
	| { readonly tag: "Label"; readonly inner: PNode; readonly name: string }
	| { readonly tag: "Hide"; readonly inner: PNode }
	| { readonly tag: "NotFollowedBy"; readonly inner: PNode; readonly kinds: readonly string[] }
	| { readonly tag: "Select"; readonly tagNode: PNode; readonly cases: ReadonlyMap<string, PNode> }
	| { readonly tag: "Json"; readonly schema: JsonSchemaNode }

export interface BranchNode {
	readonly node: PNode
	readonly prec: PrecAnnotation | null
	readonly branchTag: string | null
}

export type BodyNode =
	| { readonly tag: "Plain"; readonly node: PNode }
	| { readonly tag: "Branches"; readonly branches: readonly BranchNode[] }

// WeakMap side-tables keep the public Parser / PrecBranch / RuleBody interfaces 100% pure with zero casts.
const parserNodes = new WeakMap<object, PNode>()
const precBranchNodes = new WeakMap<object, BranchNode>()
const ruleBodyNodes = new WeakMap<object, BodyNode>()

export function registerParserNode(target: object, node: PNode): void {
	parserNodes.set(target, node)
}

export function createParser<T, N extends Nullability>(node: PNode): Parser<T, N> {
	const parser: Parser<T, N> = {
		map<U>(fn: (value: T, span: Span) => U): Parser<U, N> {
			return createParser<U, N>({ tag: "Map", inner: node, fn: eraseMap(fn) })
		}
	}
	parserNodes.set(parser, node)
	return parser
}

export function getParserNode(parser: Parser<unknown, Nullability>): PNode {
	const node = parserNodes.get(parser)
	if (node === undefined) {
		throw new Error("Invalid Parser instance (not created by typecomb combinators)")
	}
	return node
}

export function tryGetParserNode(obj: object): PNode | undefined {
	return parserNodes.get(obj)
}

export function createPrecBranch<T>(branch: BranchNode): PrecBranch<T> {
	const wrapped: PrecBranch<T> = { _tag: "PrecBranch" }
	precBranchNodes.set(wrapped, branch)
	return wrapped
}

export function tryGetPrecBranchNode(obj: object): BranchNode | undefined {
	return precBranchNodes.get(obj)
}

export function createRuleBody<T>(body: BodyNode): RuleBody<T> {
	const wrapped: RuleBody<T> = { _tag: "RuleBody" }
	ruleBodyNodes.set(wrapped, body)
	return wrapped
}

export function tryGetRuleBodyNode(obj: object): BodyNode | undefined {
	return ruleBodyNodes.get(obj)
}

// ---- Public combinators ----

export function seq<
	const Ps extends readonly [Parser<unknown, Nullability>, ...Parser<unknown, Nullability>[]]
>(...parts: Ps): Parser<{ readonly [I in keyof Ps]: ValueOf<Ps[I]> }, SeqNull<Ps>> {
	const nodes: PNode[] = []
	for (const part of parts) {
		nodes.push(getParserNode(part))
	}
	return createParser<{ readonly [I in keyof Ps]: ValueOf<Ps[I]> }, SeqNull<Ps>>({
		tag: "Seq",
		parts: nodes
	})
}

export function alt<
	const Ps extends readonly [Parser<unknown, Nullability>, ...Parser<unknown, Nullability>[]]
>(...options: Ps): Parser<ValueOf<Ps[number]>, AltNull<Ps>> {
	const nodes: PNode[] = []
	for (const option of options) {
		nodes.push(getParserNode(option))
	}
	return createParser<ValueOf<Ps[number]>, AltNull<Ps>>({
		tag: "Alt",
		options: nodes
	})
}

/** Matches `p` zero or one time. Statically rejects `opt(opt(x))` / `opt(succeed(v))` (EmptyAmbiguity). */
export function opt<T, N extends Nullability>(
	p: Parser<T, N> & GuardNonEmpty<N, "opt() argument is definitely nullable (EmptyAmbiguity)">
): Parser<T | null, "nullable"> {
	return createParser<T | null, "nullable">({
		tag: "Opt",
		inner: getParserNode(p)
	})
}

/** Matches `p` zero or more times. Statically rejects `many(opt(x))` / `many(succeed(v))` (CyclicDerivation). */
export function many<T, N extends Nullability>(
	p: Parser<T, N> & GuardNonEmpty<N, "many() argument is definitely nullable (CyclicDerivation)">
): Parser<readonly T[], "nullable"> {
	return createParser<readonly T[], "nullable">({
		tag: "Many",
		inner: getParserNode(p),
		min: 0
	})
}

export function many1<T, N extends Nullability>(
	p: Parser<T, N> & GuardNonEmpty<N, "many1() argument is definitely nullable (CyclicDerivation)">
): Parser<readonly [T, ...T[]], "nonempty"> {
	return createParser<readonly [T, ...T[]], "nonempty">({
		tag: "Many",
		inner: getParserNode(p),
		min: 1
	})
}

/**
 * Matches `item` separated by `sep`. Valid whenever at least one of `item` or `sep` is not definitely nullable
 * (allows e.g. `sepBy(opt(cell), tok("Comma"))` for empty CSV fields while statically rejecting `sepBy(opt(x), opt(y))`).
 */
export function sepBy<T, NI extends Nullability, NS extends Nullability>(
	item: Parser<T, NI>,
	sep: Parser<unknown, NS> &
		GuardNonEmpty<
			SeqNull<[Parser<T, NI>, Parser<unknown, NS>]>,
			"sepBy() item and sep are both definitely nullable (CyclicDerivation)"
		>
): Parser<readonly T[], "nullable"> {
	return createParser<readonly T[], "nullable">({
		tag: "SepBy",
		item: getParserNode(item),
		sep: getParserNode(sep),
		min: 0
	})
}

export function sepBy1<T, NI extends Nullability, NS extends Nullability>(
	item: Parser<T, NI>,
	sep: Parser<unknown, NS> &
		GuardNonEmpty<
			SeqNull<[Parser<T, NI>, Parser<unknown, NS>]>,
			"sepBy1() item and sep are both definitely nullable (CyclicDerivation)"
		>
): Parser<readonly [T, ...T[]], NI> {
	return createParser<readonly [T, ...T[]], NI>({
		tag: "SepBy",
		item: getParserNode(item),
		sep: getParserNode(sep),
		min: 1
	})
}

export function between<T, NO extends Nullability, NB extends Nullability, NC extends Nullability>(
	open: Parser<unknown, NO>,
	body: Parser<T, NB>,
	close: Parser<unknown, NC>
): Parser<T, SeqNull<[Parser<unknown, NO>, Parser<T, NB>, Parser<unknown, NC>]>> {
	return createParser<T, SeqNull<[Parser<unknown, NO>, Parser<T, NB>, Parser<unknown, NC>]>>({
		tag: "Map",
		inner: {
			tag: "Seq",
			parts: [getParserNode(open), getParserNode(body), getParserNode(close)]
		},
		fn: eraseMap<readonly [unknown, T, unknown], T>(([, value]) => value)
	})
}

/** Matches the empty string and produces `value`. The same value object is returned for every match. */
export function succeed<T>(value: T): Parser<T, "nullable"> {
	return createParser<T, "nullable">({
		tag: "Succeed",
		value
	})
}

/** Combinator-level expectation label (replaces inner first tokens in `expected()`). */
export function label<T, N extends Nullability>(p: Parser<T, N>, name: string): Parser<T, N> {
	return createParser<T, N>({
		tag: "Label",
		inner: getParserNode(p),
		name
	})
}

/** Suppresses `p`'s expectations from `expected()` unless all active expectations are hidden. */
export function hide<T, N extends Nullability>(p: Parser<T, N>): Parser<T, N> {
	return createParser<T, N>({
		tag: "Hide",
		inner: getParserNode(p)
	})
}

/**
 * Finite-domain selective combinator (Willis, Wu & Pickering, ICFP 2020):
 * parses `tag` into a finite string-literal union `Tag`, then dispatches statically to `cases[tag]`.
 * 100% statically analyzable: lowers into flat IR branches with full cycle, FIRST/FOLLOW, and Lark support.
 */
export function select<
	const Tag extends string,
	NT extends Nullability,
	const Cases extends { readonly [T in Tag]: Parser<unknown, Nullability> }
>(
	tag: Parser<Tag, NT>,
	cases: Cases
): Parser<ValueOf<Cases[Tag]>, SeqNull<[Parser<Tag, NT>, Cases[Tag]]>> {
	const caseMap = new Map<string, PNode>()
	for (const key in cases) {
		if (Object.hasOwn(cases, key)) {
			const branchParser = cases[key]
			caseMap.set(key, getParserNode(branchParser))
		}
	}
	return createParser<ValueOf<Cases[Tag]>, SeqNull<[Parser<Tag, NT>, Cases[Tag]]>>({
		tag: "Select",
		tagNode: getParserNode(tag),
		cases: caseMap
	})
}
