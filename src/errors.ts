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
	// token set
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
	| {
			readonly _tag: "TokenAutomatonTooLarge"
			readonly kind: string | null
			readonly exprNodes: number
			readonly dfaStates: number
	  }
	| { readonly _tag: "EmptyMatchingToken"; readonly kind: string }
	| { readonly _tag: "OverlapOnSkipToken"; readonly kind: string }
	| {
			readonly _tag: "InvalidRepairCost"
			readonly kind: string
			readonly field: "insertCost" | "deleteCost"
			readonly value: number
	  }
	| { readonly _tag: "NoParseKinds" }
	// references
	| { readonly _tag: "UnknownTokenKind"; readonly rule: string; readonly kind: string }
	| { readonly _tag: "UndefinedRule"; readonly from: string; readonly name: string }
	| { readonly _tag: "ForeignRule"; readonly from: string; readonly name: string }
	// structure
	| { readonly _tag: "CyclicDerivation"; readonly cycle: readonly string[] }
	| { readonly _tag: "UnproductiveRule"; readonly rule: string; readonly context: string }
	// precedence & disambiguation
	| { readonly _tag: "PrecLevelNotFinite"; readonly rule: string; readonly branch: number }
	| { readonly _tag: "PrecOnClosedBranch"; readonly rule: string; readonly branch: number }
	| { readonly _tag: "UnannotatedOperatorBranch"; readonly rule: string; readonly branch: number }
	| {
			readonly _tag: "PrecAssocShape"
			readonly rule: string
			readonly branch: number
			readonly assoc: "left" | "right"
			readonly shape: "prefix" | "postfix"
	  }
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
	| { readonly _tag: "InvalidClique"; readonly rules: readonly string[]; readonly reason: string }
	// options and limits
	| { readonly _tag: "EmptyLabel"; readonly rule: string }
	| { readonly _tag: "InvalidMaxCandidates"; readonly value: number }
	| { readonly _tag: "GrammarTooLarge"; readonly slots: number; readonly states: number }

export type GrammarWarning<K extends string = string> =
	| { readonly _tag: "EmptyAmbiguity"; readonly rule: string }
	| { readonly _tag: "UnreferencedRule"; readonly rule: string }
	| { readonly _tag: "ShadowedToken"; readonly kind: K; readonly shadowedBy: K }
	| {
			readonly _tag: "TokenGluingHazard"
			readonly left: K
			readonly right: K
			readonly witness: string
	  }
	| {
			readonly _tag: "AmbiguityWitness"
			readonly entry: string
			readonly rule: string
			readonly tokens: readonly K[]
			readonly witnessCount: number
	  }
	| {
			/**
			 * `analyze({ checkAmbiguity: true })` could neither prove the entry unambiguous (it is not
			 * certified deterministic and the SLR(1) NU-filter left a residual) nor find a witness
			 * within the search bounds. CFG ambiguity is undecidable, so this is not a proof of
			 * unambiguity: an ambiguous witness may be longer or farther than the search reached.
			 */
			readonly _tag: "AmbiguityUnproven"
			readonly entry: string
			readonly maxWitnessLength: number
			readonly maxSearchSteps: number
	  }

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
		case "TokenAutomatonTooLarge":
			return `Token automaton${p.kind !== null ? ` "${p.kind}"` : ""} exceeds limit (exprNodes=${p.exprNodes}, dfaStates=${p.dfaStates})`
		case "EmptyMatchingToken":
			return `Token "${p.kind}" matches the empty string`
		case "OverlapOnSkipToken":
			return `Skip token "${p.kind}" cannot set overlap: true`
		case "InvalidRepairCost":
			return `Token "${p.kind}" has invalid ${p.field}=${p.value} (must be a non-negative integer)`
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
		case "PrecOnClosedBranch":
			return `Rule "${p.rule}" branch ${p.branch} declares precedence on a closed branch`
		case "UnannotatedOperatorBranch":
			return `Operator rule "${p.rule}" branch ${p.branch} is operator-shaped without precedence annotation`
		case "PrecAssocShape":
			return `Rule "${p.rule}" branch ${p.branch} uses "${p.assoc}" associativity on a ${p.shape} operator`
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
		case "InvalidClique":
			return `Invalid operator clique [${p.rules.join(", ")}]: ${p.reason}`
		case "EmptyLabel":
			return `Rule "${p.rule}" has an empty label`
		case "InvalidMaxCandidates":
			return `Invalid maxCandidates=${p.value} (must be an integer >= 2)`
		case "GrammarTooLarge":
			return `Grammar exceeds table limits (slots=${p.slots}, states=${p.states})`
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
	/** The user rule whose node has more than one derivation. */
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

export type Diagnostic<K extends string = string> =
	| { readonly _tag: "InvalidCharacters"; readonly span: Span }
	| {
			readonly _tag: "Inserted"
			readonly kind: K
			readonly at: number
			readonly expected: readonly Expectation<K>[]
			readonly context: readonly ErrorContext[]
	  }
	| {
			readonly _tag: "Deleted"
			readonly token: Token<K>
			readonly expected: readonly Expectation<K>[]
			readonly context: readonly ErrorContext[]
	  }
	| {
			readonly _tag: "Replaced"
			readonly token: Token<K>
			readonly by: K
			readonly expected: readonly Expectation<K>[]
			readonly context: readonly ErrorContext[]
	  }

function formatExpectation(e: Expectation<string>): string {
	switch (e._tag) {
		case "Token":
			return e.display ?? e.kind
		case "Label":
			return e.label
		case "End":
			return "end of input"
		default:
			return assertNever(e)
	}
}

function formatExpectedList(expected: readonly Expectation<string>[]): string {
	if (expected.length === 0) return "nothing"
	const parts = expected.map(formatExpectation)
	if (parts.length === 1) return parts[0] ?? "nothing"
	if (parts.length === 2) return `${parts[0]} or ${parts[1]}`
	return `${parts.slice(0, -1).join(", ")}, or ${parts[parts.length - 1]}`
}

function formatContextSuffix(context: readonly ErrorContext[]): string {
	const top = context[0]
	if (top === undefined) return ""
	const name = top.label ?? top.rule
	return ` while parsing ${name} starting at byte ${top.startOffset}`
}

/** Formats a ParseError, Ambiguity or Diagnostic as one English sentence. */
export function describe(x: ParseError<string> | Ambiguity | Diagnostic<string>): string {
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
		case "UnexpectedToken": {
			const suffix = formatContextSuffix(x.context)
			const hintText = x.hint !== undefined ? ` (${x.hint.message})` : ""
			return `Unexpected token ${x.token.kind} at bytes ${x.token.span.start}..${x.token.span.end}; expected ${formatExpectedList(x.expected)}${suffix}${hintText}.`
		}
		case "UnexpectedEnd": {
			const suffix = formatContextSuffix(x.context)
			const hintText = x.hint !== undefined ? ` (${x.hint.message})` : ""
			return `Unexpected end of input at byte ${x.offset}; expected ${formatExpectedList(x.expected)}${suffix}${hintText}.`
		}
		case "CapacityExceeded":
			return "Internal parse node capacity exceeded."
		case "Inserted":
			return `Inserted missing ${x.kind} at byte ${x.at}; expected ${formatExpectedList(x.expected)}${formatContextSuffix(x.context)}.`
		case "Deleted":
			return `Deleted unexpected ${x.token.kind} at bytes ${x.token.span.start}..${x.token.span.end}; expected ${formatExpectedList(x.expected)}${formatContextSuffix(x.context)}.`
		case "Replaced":
			return `Replaced ${x.token.kind} with ${x.by} at bytes ${x.token.span.start}..${x.token.span.end}; expected ${formatExpectedList(x.expected)}${formatContextSuffix(x.context)}.`
		default:
			return assertNever(x)
	}
}
