import { type ErasedMapFn, eraseMap } from "./internal/erased.ts"
import type { Span } from "./span.ts"

/** 3-valued static nullability lattice: "nonempty", "nullable", or recursive `Nullability`. */
export type Nullability = "nonempty" | "nullable"

export interface Parser<T, N extends Nullability = Nullability> {
	readonly _value?: () => T
	readonly _nullability?: () => N
	map<U>(fn: (value: T, span: Span) => U): Parser<U, N>
}
export interface RefOptions {
	readonly forbid?: readonly string[]
	readonly forbidMode?: "shallow" | "deepLeft" | "deepRight"
}
export interface PrecBranch<T> {
	readonly _tag: "PrecBranch"
	readonly _value?: () => T
}
export interface RuleBody<T> {
	readonly _tag: "RuleBody"
	readonly _value?: () => T
}
export interface PrecBranchOptions {
	readonly tag?: string
}

export type ValueOf<P> =
	P extends Parser<infer T, Nullability> ? T : P extends PrecBranch<infer T> ? T : never
export type NullOf<P> = P extends Parser<unknown, infer N> ? N : Nullability
type IsExact<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false
type HasExact<
	Ps extends readonly Parser<unknown, Nullability>[],
	Target extends Nullability
> = true extends {
	[I in keyof Ps]: IsExact<NullOf<Ps[I]>, Target>
}[number]
	? true
	: false

export type SeqNull<Ps extends readonly Parser<unknown, Nullability>[]> =
	HasExact<Ps, "nonempty"> extends true
		? "nonempty"
		: [NullOf<Ps[number]>] extends ["nullable"]
			? "nullable"
			: Nullability
export type AltNull<Ps extends readonly Parser<unknown, Nullability>[]> =
	HasExact<Ps, "nullable"> extends true
		? "nullable"
		: [NullOf<Ps[number]>] extends ["nonempty"]
			? "nonempty"
			: Nullability
export type GuardNonEmpty<N extends Nullability, Msg extends string> = ["nonempty"] extends [N]
	? unknown
	: { readonly __typecomb_error: Msg }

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
	| { readonly tag: "Integer"; readonly minimum?: number; readonly maximum?: number }
	| { readonly tag: "Boolean" }
	| { readonly tag: "Null" }
	| { readonly tag: "Literal"; readonly value: string | number | boolean }
	| {
			readonly tag: "Array"
			readonly item: JsonSchemaNode
			readonly minItems?: number
			readonly maxItems?: number
	  }
	| { readonly tag: "Object"; readonly fields: readonly JsonObjectField[] }
	| { readonly tag: "Union"; readonly options: readonly JsonSchemaNode[] }

export type PrecAnnotation =
	| {
			readonly tag: "Numeric"
			readonly level: number
			readonly assoc: "left" | "right" | "nonAssoc"
	  }
	| { readonly tag: "Group"; readonly group: string }
	| { readonly tag: "Asymmetric"; readonly left: number | string; readonly right: number | string }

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

const parserNodes = new WeakMap<object, PNode>()
const precBranchNodes = new WeakMap<object, BranchNode>()
const ruleBodyNodes = new WeakMap<object, BodyNode>()

export const registerParserNode = (target: object, node: PNode): void => {
	parserNodes.set(target, node)
}
export function createParser<T, N extends Nullability>(node: PNode): Parser<T, N> {
	const p: Parser<T, N> = {
		map: <U>(fn: (value: T, span: Span) => U) =>
			createParser<U, N>({ tag: "Map", inner: node, fn: eraseMap(fn) })
	}
	parserNodes.set(p, node)
	return p
}
export function getParserNode(parser: Parser<unknown, Nullability>): PNode {
	const node = parserNodes.get(parser)
	if (node === undefined)
		throw new Error("Invalid Parser instance (not created by typecomb combinators)")
	return node
}
export const tryGetParserNode = (obj: object): PNode | undefined => parserNodes.get(obj)
export function createPrecBranch<T>(branch: BranchNode): PrecBranch<T> {
	const w: PrecBranch<T> = { _tag: "PrecBranch" }
	precBranchNodes.set(w, branch)
	return w
}
export const tryGetPrecBranchNode = (obj: object): BranchNode | undefined =>
	precBranchNodes.get(obj)
export function createRuleBody<T>(body: BodyNode): RuleBody<T> {
	const w: RuleBody<T> = { _tag: "RuleBody" }
	ruleBodyNodes.set(w, body)
	return w
}
export const tryGetRuleBodyNode = (obj: object): BodyNode | undefined => ruleBodyNodes.get(obj)

// ---- Public combinators ----

export function seq<
	const Ps extends readonly [Parser<unknown, Nullability>, ...Parser<unknown, Nullability>[]]
>(...parts: Ps): Parser<{ readonly [I in keyof Ps]: ValueOf<Ps[I]> }, SeqNull<Ps>> {
	return createParser({ tag: "Seq", parts: parts.map(getParserNode) })
}

export function alt<
	const Ps extends readonly [Parser<unknown, Nullability>, ...Parser<unknown, Nullability>[]]
>(...options: Ps): Parser<ValueOf<Ps[number]>, AltNull<Ps>> {
	return createParser({ tag: "Alt", options: options.map(getParserNode) })
}

export function opt<T, N extends Nullability>(
	p: Parser<T, N> & GuardNonEmpty<N, "opt() argument is definitely nullable (EmptyAmbiguity)">
): Parser<T | null, "nullable"> {
	return createParser({ tag: "Opt", inner: getParserNode(p) })
}

export function many<T, N extends Nullability>(
	p: Parser<T, N> & GuardNonEmpty<N, "many() argument is definitely nullable (CyclicDerivation)">
): Parser<readonly T[], "nullable"> {
	return createParser({ tag: "Many", inner: getParserNode(p), min: 0 })
}

export function many1<T, N extends Nullability>(
	p: Parser<T, N> & GuardNonEmpty<N, "many1() argument is definitely nullable (CyclicDerivation)">
): Parser<readonly [T, ...T[]], "nonempty"> {
	return createParser({ tag: "Many", inner: getParserNode(p), min: 1 })
}

export function sepBy<T, NI extends Nullability, NS extends Nullability>(
	item: Parser<T, NI>,
	sep: Parser<unknown, NS> &
		GuardNonEmpty<
			SeqNull<[Parser<T, NI>, Parser<unknown, NS>]>,
			"sepBy() item and sep are both definitely nullable (CyclicDerivation)"
		>
): Parser<readonly T[], "nullable"> {
	return createParser({ tag: "SepBy", item: getParserNode(item), sep: getParserNode(sep), min: 0 })
}

export function sepBy1<T, NI extends Nullability, NS extends Nullability>(
	item: Parser<T, NI>,
	sep: Parser<unknown, NS> &
		GuardNonEmpty<
			SeqNull<[Parser<T, NI>, Parser<unknown, NS>]>,
			"sepBy1() item and sep are both definitely nullable (CyclicDerivation)"
		>
): Parser<readonly [T, ...T[]], NI> {
	return createParser({ tag: "SepBy", item: getParserNode(item), sep: getParserNode(sep), min: 1 })
}

export function between<T, NO extends Nullability, NB extends Nullability, NC extends Nullability>(
	open: Parser<unknown, NO>,
	body: Parser<T, NB>,
	close: Parser<unknown, NC>
): Parser<T, SeqNull<[Parser<unknown, NO>, Parser<T, NB>, Parser<unknown, NC>]>> {
	return createParser({
		tag: "Map",
		inner: { tag: "Seq", parts: [getParserNode(open), getParserNode(body), getParserNode(close)] },
		fn: eraseMap<readonly [unknown, T, unknown], T>(([, value]) => value)
	})
}

export const succeed = <T>(value: T): Parser<T, "nullable"> =>
	createParser({ tag: "Succeed", value })
export const label = <T, N extends Nullability>(p: Parser<T, N>, name: string): Parser<T, N> =>
	createParser({ tag: "Label", inner: getParserNode(p), name })
export const hide = <T, N extends Nullability>(p: Parser<T, N>): Parser<T, N> =>
	createParser({ tag: "Hide", inner: getParserNode(p) })

export function select<
	const Tag extends string,
	NT extends Nullability,
	const Cases extends { readonly [T in Tag]: Parser<unknown, Nullability> }
>(
	tag: Parser<Tag, NT>,
	cases: Cases
): Parser<ValueOf<Cases[Tag]>, SeqNull<[Parser<Tag, NT>, Cases[Tag]]>> {
	const caseMap = new Map<string, PNode>()
	for (const [k, p] of Object.entries<Parser<unknown, Nullability>>(cases))
		caseMap.set(k, getParserNode(p))
	return createParser({ tag: "Select", tagNode: getParserNode(tag), cases: caseMap })
}
