import type { Span } from "./span.ts"

export function assertNever(x: never): never {
	throw new Error(`Unreachable variant: ${String(x)}`)
}

export type RegexFeature =
	| "anchor"
	| "wordBoundary"
	| "lookaround"
	| "backreference"
	| "lazyQuantifier"

export type GrammarProblem =
	| { readonly _tag: "InvalidTokenName"; readonly name: string }
	| { readonly _tag: "UnsupportedRegexFlags"; readonly kind: string; readonly flags: string }
	| {
			readonly _tag: "UnsupportedRegexFeature"
			readonly kind: string
			readonly feature: RegexFeature
			readonly at: number
	  }
	| {
			readonly _tag: "RegexSyntax"
			readonly kind: string
			readonly message: string
			readonly at: number
	  }
	| { readonly _tag: "UnknownUnicodeProperty"; readonly kind: string; readonly name: string }
	| { readonly _tag: "EmptyMatchingToken"; readonly kind: string }
	| { readonly _tag: "OverlapOnSkipToken"; readonly kind: string }
	| { readonly _tag: "ShadowedToken"; readonly kind: string; readonly shadowedBy: string }
	| { readonly _tag: "NoParseKinds" }
	| { readonly _tag: "UnknownTokenKind"; readonly rule: string; readonly kind: string }
	| { readonly _tag: "UndefinedRule"; readonly from: string; readonly name: string }
	| { readonly _tag: "ForeignRule"; readonly from: string; readonly name: string }
	| { readonly _tag: "CyclicDerivation"; readonly cycle: readonly string[] }
	| { readonly _tag: "UnproductiveRule"; readonly rule: string; readonly context: string }
	| { readonly _tag: "PrecLevelNotFinite"; readonly rule: string; readonly branch: number }
	| { readonly _tag: "PrecMixedAssoc"; readonly rule: string; readonly level: number }
	| { readonly _tag: "PrecUnknownGroup"; readonly rule: string; readonly group: string }
	| { readonly _tag: "PrecDagCycle"; readonly rule: string; readonly cycle: readonly string[] }
	| { readonly _tag: "PrecMixedNumericAndDag"; readonly rule: string }
	| {
			readonly _tag: "UnknownForbidTag"
			readonly from: string
			readonly target: string
			readonly tag: string
	  }
	| { readonly _tag: "EmptyLabel"; readonly rule: string }
	| { readonly _tag: "KernelError"; readonly message: string }

export function formatGrammarProblem(p: GrammarProblem): string {
	switch (p._tag) {
		case "InvalidTokenName":
			return `Invalid token name "${p.name}"`
		case "UnsupportedRegexFlags":
			return `Token "${p.kind}" has unsupported regex flags "${p.flags}"`
		case "UnsupportedRegexFeature":
			return `Token "${p.kind}" uses unsupported regex feature "${p.feature}" at offset ${p.at}`
		case "RegexSyntax":
			return `Token "${p.kind}" regex syntax error at ${p.at}: ${p.message}`
		case "UnknownUnicodeProperty":
			return `Token "${p.kind}" uses unsupported Unicode property "\\p{${p.name}}"`
		case "EmptyMatchingToken":
			return `Token "${p.kind}" matches the empty string`
		case "OverlapOnSkipToken":
			return `Skip token "${p.kind}" cannot set overlap: true`
		case "ShadowedToken":
			return `Token "${p.kind}" is shadowed by higher-priority token "${p.shadowedBy}"`
		case "NoParseKinds":
			return "TokenSet must declare at least one non-skip parse kind"
		case "UnknownTokenKind":
			return `Rule "${p.rule}" references unknown token kind "${p.kind}"`
		case "UndefinedRule":
			return `Rule "${p.from}" references undefined rule "${p.name}"`
		case "ForeignRule":
			return `Rule "${p.from}" references rule "${p.name}" from another grammar`
		case "CyclicDerivation":
			return `Cyclic derivation detected: ${p.cycle.join(" -> ")}`
		case "UnproductiveRule":
			return `Rule "${p.rule}" is unproductive in context ${p.context}`
		case "PrecLevelNotFinite":
			return `Rule "${p.rule}" branch ${p.branch} has non-finite precedence level`
		case "PrecMixedAssoc":
			return `Rule "${p.rule}" mixes associativities at precedence level ${p.level}`
		case "PrecUnknownGroup":
			return `Rule "${p.rule}" references unknown precedence group "${p.group}"`
		case "PrecDagCycle":
			return `Rule "${p.rule}" precedence DAG has a cycle: ${p.cycle.join(" -> ")}`
		case "PrecMixedNumericAndDag":
			return `Rule "${p.rule}" mixes numeric precedence levels and named DAG groups`
		case "UnknownForbidTag":
			return `Rule "${p.from}" forbids unknown tag/group "${p.tag}" on rule "${p.target}"`
		case "EmptyLabel":
			return `Rule "${p.rule}" has an empty label`
		case "KernelError":
			return `Idris kernel error: ${p.message}`
		default:
			return assertNever(p)
	}
}

export class GrammarError extends Error {
	readonly problems: readonly GrammarProblem[]
	constructor(problems: readonly [GrammarProblem, ...GrammarProblem[]]) {
		super(problems.map(formatGrammarProblem).join("; "))
		this.name = "GrammarError"
		this.problems = problems
	}
}

export interface Ambiguity {
	readonly rule: string
	readonly span: Span
	readonly reason: "no_resolver" | "too_many_candidates"
}
export interface ErrorContext {
	readonly rule: string
	readonly label: string | null
	readonly startOffset: number
}
export interface ErrorHint {
	readonly message: string
	readonly help?: string
	readonly span?: Span
}
export type Expectation<K extends string = string> =
	| { readonly _tag: "Token"; readonly kind: K; readonly display?: string }
	| { readonly _tag: "Label"; readonly label: string }
	| { readonly _tag: "End" }

export interface Token<K extends string = string> {
	readonly kind: K
	readonly altKinds?: readonly K[]
	readonly span: Span
	readonly origin: "source" | "inserted" | "replaced"
	readonly bytes: Uint8Array
	readonly text: string
}

export type ParseError<K extends string = string> =
	| { readonly _tag: "InvalidCharacters"; readonly span: Span }
	| {
			readonly _tag: "UnexpectedToken"
			readonly token: Token<K>
			readonly tokenIndex: number
			readonly expected: readonly Expectation<K>[]
			readonly context: readonly ErrorContext[]
			readonly hint?: ErrorHint
	  }
	| {
			readonly _tag: "UnexpectedEnd"
			readonly offset: number
			readonly expected: readonly Expectation<K>[]
			readonly context: readonly ErrorContext[]
			readonly hint?: ErrorHint
	  }
	| { readonly _tag: "CapacityExceeded" }

function formatExpectedList(expected: readonly Expectation<string>[]): string {
	const parts = expected.map((e) =>
		e._tag === "Token" ? (e.display ?? e.kind) : e._tag === "Label" ? e.label : "end of input"
	)
	if (parts.length <= 1) return parts[0] ?? "nothing"
	if (parts.length === 2) return `${parts[0]} or ${parts[1]}`
	return `${parts.slice(0, -1).join(", ")}, or ${parts[parts.length - 1]}`
}

function suffixFor(context: readonly ErrorContext[], hint: ErrorHint | undefined): string {
	const top = context[0]
	const ctx =
		top === undefined
			? ""
			: ` while parsing ${top.label ?? top.rule} starting at byte ${top.startOffset}`
	return `${ctx}${hint !== undefined ? ` (${hint.message})` : ""}`
}

/** Formats a ParseError or Ambiguity as one English sentence. */
export function describe(x: ParseError<string> | Ambiguity): string {
	if (!("_tag" in x)) {
		const why =
			x.reason === "no_resolver"
				? "multiple derivations with no resolver"
				: "more candidates than maxCandidates"
		return `Ambiguous rule "${x.rule}" at bytes ${x.span.start}..${x.span.end} (${why}).`
	}
	switch (x._tag) {
		case "InvalidCharacters":
			return `Invalid characters at bytes ${x.span.start}..${x.span.end}.`
		case "UnexpectedToken":
			return `Unexpected token ${x.token.kind} at bytes ${x.token.span.start}..${x.token.span.end}; expected ${formatExpectedList(x.expected)}${suffixFor(x.context, x.hint)}.`
		case "UnexpectedEnd":
			return `Unexpected end of input at byte ${x.offset}; expected ${formatExpectedList(x.expected)}${suffixFor(x.context, x.hint)}.`
		case "CapacityExceeded":
			return "Internal parse node capacity exceeded."
		default:
			return assertNever(x)
	}
}
