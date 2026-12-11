import { GrammarError } from "./errors.ts"
import type { GrammarProblem, Token } from "./errors.ts"
import { recoverKind, recoverSkipKind } from "./internal/erased.ts"
import { buildTokenDfas } from "./lex/dfa.ts"
import { AutomatonTooLargeError, ExprStore, NOTHING_ID } from "./lex/expr-store.ts"
import { createLexerOps } from "./lex/lexer.ts"
import { extractConstantString, parseTokenPattern } from "./lex/regex-parse.ts"
import type {
	CompiledTokenMeta,
	LexOptions,
	LexResult,
	ParseKind,
	RegexAst,
	RelexResult,
	SkipKind,
	TokenPattern,
	TokenSet,
	TokenSetInternal,
	TokenSpec,
	TriviaMode,
	TriviaPiece,
	TriviaTable
} from "./lex/types.ts"

export type {
	LexOptions,
	LexResult,
	ParseKind,
	RelexResult,
	SkipKind,
	Token,
	TokenPattern,
	TokenSet,
	TokenSpec,
	TriviaMode,
	TriviaPiece,
	TriviaTable
}

/** Boolean regular-language combinators for token patterns (compiled directly via symbolic derivatives). */
export const rx: {
	and(left: TokenPattern, right: TokenPattern): TokenPattern
	/** Valid-UTF-8 complement: matches every well-formed UTF-8 string NOT matched by `inner`. */
	not(inner: TokenPattern): TokenPattern
	/** Set difference: `base & ~excluded`. */
	exclude(base: TokenPattern, excluded: TokenPattern): TokenPattern
	or(...options: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern
	seq(...parts: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern
} = {
	and(left: TokenPattern, right: TokenPattern): TokenPattern {
		return { _tag: "And", left, right }
	},
	not(inner: TokenPattern): TokenPattern {
		return { _tag: "Not", inner }
	},
	exclude(base: TokenPattern, excluded: TokenPattern): TokenPattern {
		return { _tag: "And", left: base, right: { _tag: "Not", inner: excluded } }
	},
	or(...options: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern {
		return { _tag: "Or", options }
	},
	seq(...parts: readonly [TokenPattern, ...TokenPattern[]]): TokenPattern {
		return { _tag: "Seq", parts }
	}
}

function isValidTokenName(name: string): boolean {
	if (name.length === 0) return false
	const first = name.charCodeAt(0)
	const validFirst =
		(first >= 0x41 && first <= 0x5a) || (first >= 0x61 && first <= 0x7a) || first === 0x5f
	if (!validFirst) return false
	for (let i = 1; i < name.length; i += 1) {
		const ch = name.charCodeAt(i)
		const ok =
			(ch >= 0x41 && ch <= 0x5a) ||
			(ch >= 0x61 && ch <= 0x7a) ||
			(ch >= 0x30 && ch <= 0x39) ||
			ch === 0x5f
		if (!ok) return false
	}
	return true
}

function isTokenPattern(spec: TokenSpec): spec is TokenPattern {
	return spec instanceof RegExp || "_tag" in spec
}

interface ParsedEntry {
	readonly declIndex: number
	readonly name: string
	readonly isSkip: boolean
	readonly parseKindId: number
	readonly skipKindId: number
	readonly overlap: boolean
	readonly asciiCaseInsensitive: boolean
	readonly display: string | undefined
	readonly avoidInsert: boolean
	readonly insertCost: number
	readonly deleteCost: number
	readonly ast: RegexAst
	readonly constantString: string | null
	readonly hadParseError: boolean
}

/** Compiles token specs into one byte-level DFA via symbolic Boolean derivatives. Throws `GrammarError` on invalid specs. */
export function tokens<const S extends Readonly<Record<string, TokenSpec>>>(
	specs: S
): TokenSet<ParseKind<S>, SkipKind<S>> {
	const problems: GrammarProblem[] = []
	const entries = Object.entries(specs)
	const parsed: ParsedEntry[] = []

	let parseCount = 0
	let skipCount = 0

	for (let i = 0; i < entries.length; i += 1) {
		const entry = entries[i]
		if (entry === undefined) continue
		const [name, rawSpec] = entry

		if (!isValidTokenName(name)) {
			problems.push({ _tag: "InvalidTokenName", name })
		}

		const pattern: TokenPattern = isTokenPattern(rawSpec) ? rawSpec : rawSpec.pattern
		const isSkip = !isTokenPattern(rawSpec) && rawSpec.skip === true
		const asciiCaseInsensitive = !isTokenPattern(rawSpec) && rawSpec.asciiCaseInsensitive === true
		const overlap = !isTokenPattern(rawSpec) && rawSpec.overlap === true
		const display = !isTokenPattern(rawSpec) ? rawSpec.display : undefined
		const avoidInsert = !isTokenPattern(rawSpec) && rawSpec.avoidInsert === true
		const rawInsertCost = !isTokenPattern(rawSpec) ? rawSpec.insertCost : undefined
		const rawDeleteCost = !isTokenPattern(rawSpec) ? rawSpec.deleteCost : undefined

		if (isSkip && overlap) {
			problems.push({ _tag: "OverlapOnSkipToken", kind: name })
		}

		let insertCost = avoidInsert ? 6 : 2
		if (rawInsertCost !== undefined) {
			if (!Number.isInteger(rawInsertCost) || rawInsertCost < 0) {
				problems.push({
					_tag: "InvalidRepairCost",
					kind: name,
					field: "insertCost",
					value: rawInsertCost
				})
			} else {
				insertCost = rawInsertCost
			}
		}

		let deleteCost = 2
		if (rawDeleteCost !== undefined) {
			if (!Number.isInteger(rawDeleteCost) || rawDeleteCost < 0) {
				problems.push({
					_tag: "InvalidRepairCost",
					kind: name,
					field: "deleteCost",
					value: rawDeleteCost
				})
			} else {
				deleteCost = rawDeleteCost
			}
		}

		const problemsBefore = problems.length
		const ast = parseTokenPattern(name, pattern, asciiCaseInsensitive, problems)
		const hadParseError = problems.length > problemsBefore
		const constantString = hadParseError ? null : extractConstantString(ast)

		const parseKindId = isSkip ? -1 : parseCount
		const skipKindId = isSkip ? skipCount : -1
		if (isSkip) {
			skipCount += 1
		} else {
			parseCount += 1
		}

		parsed.push({
			declIndex: i,
			name,
			isSkip,
			parseKindId,
			skipKindId,
			overlap,
			asciiCaseInsensitive,
			display,
			avoidInsert,
			insertCost,
			deleteCost,
			ast,
			constantString,
			hadParseError
		})
	}

	if (parseCount === 0) {
		problems.push({ _tag: "NoParseKinds" })
	}

	// Compile ASTs into ExprStore and check EmptyMatchingToken across all valid patterns
	const store = new ExprStore()
	const exprIds: number[] = []
	for (let i = 0; i < parsed.length; i += 1) {
		const p = parsed[i]
		if (p === undefined) continue
		if (p.hadParseError) {
			exprIds.push(NOTHING_ID)
			continue
		}
		store.setCurrentKind(p.name)
		try {
			const exprId = store.compileAst(p.ast)
			exprIds.push(exprId)
			if (store.isNullable(exprId)) {
				problems.push({ _tag: "EmptyMatchingToken", kind: p.name })
			}
		} catch (err) {
			if (err instanceof AutomatonTooLargeError) {
				problems.push({
					_tag: "TokenAutomatonTooLarge",
					kind: err.kind,
					exprNodes: err.exprNodes,
					dfaStates: err.dfaStates
				})
				exprIds.push(NOTHING_ID)
			} else {
				throw err
			}
		}
	}

	const firstProblem = problems[0]
	if (firstProblem !== undefined) {
		throw new GrammarError([firstProblem, ...problems.slice(1)])
	}

	// Build preliminary metadata, minterms, and individual + combined minimized DFAs
	const prelimTokens: CompiledTokenMeta[] = []
	const prelimParseTokens: CompiledTokenMeta[] = []
	for (let i = 0; i < parsed.length; i += 1) {
		const p = parsed[i]
		if (p === undefined) continue
		const meta: CompiledTokenMeta = {
			declIndex: p.declIndex,
			name: p.name,
			isSkip: p.isSkip,
			parseKindId: p.parseKindId,
			skipKindId: p.skipKindId,
			overlap: p.overlap,
			asciiCaseInsensitive: p.asciiCaseInsensitive,
			display: p.display,
			avoidInsert: p.avoidInsert,
			insertCost: p.insertCost,
			deleteCost: p.deleteCost,
			ast: p.ast,
			constantString: p.constantString,
			individualDfaStates: 0,
			exprId: exprIds[i] ?? NOTHING_ID
		}
		prelimTokens.push(meta)
		if (!meta.isSkip) prelimParseTokens.push(meta)
	}

	let dfaBundle
	try {
		const minterms = store.computeGlobalMinterms(exprIds)
		dfaBundle = buildTokenDfas(store, prelimTokens, prelimParseTokens, minterms)
	} catch (err) {
		if (err instanceof AutomatonTooLargeError) {
			throw new GrammarError([
				{
					_tag: "TokenAutomatonTooLarge",
					kind: err.kind,
					exprNodes: err.exprNodes,
					dfaStates: err.dfaStates
				}
			])
		}
		throw err
	}

	// Populate final metadata with individualDfaStates
	const allTokens: CompiledTokenMeta[] = []
	const parseTokens: CompiledTokenMeta[] = []
	const skipTokens: CompiledTokenMeta[] = []
	const kindToId = new Map<string, number>()

	for (let i = 0; i < prelimTokens.length; i += 1) {
		const m = prelimTokens[i]
		if (m === undefined) continue
		const meta: CompiledTokenMeta = {
			...m,
			individualDfaStates: dfaBundle.individualDfaStates[i] ?? 1
		}
		allTokens.push(meta)
		if (meta.isSkip) {
			skipTokens.push(meta)
		} else {
			parseTokens.push(meta)
			kindToId.set(meta.name, meta.parseKindId)
		}
	}

	let pullLexRef: TokenSetInternal["pullLex"] | null = null

	const internal: TokenSetInternal = {
		allTokens,
		parseTokens,
		skipTokens,
		kindToId,
		classes: dfaBundle.classes,
		byteClass: dfaBundle.byteClass,
		classRep: dfaBundle.classRep,
		stateCount: dfaBundle.stateCount,
		startState: dfaBundle.startState,
		next: dfaBundle.next,
		accept: dfaBundle.accept,
		overlapKinds: dfaBundle.overlapKinds,
		repsFree: dfaBundle.repsFree,
		shadowed: dfaBundle.shadowed,
		tokensOverlap: dfaBundle.tokensOverlap,
		checkGluing: dfaBundle.checkGluing,
		checkRollbackHazard: dfaBundle.checkRollbackHazard,
		pullLex(input, onToken) {
			if (pullLexRef === null) {
				throw new Error("pullLex not initialized")
			}
			return pullLexRef(input, onToken)
		}
	}

	const ops = createLexerOps<ParseKind<S>, SkipKind<S>>({
		internal,
		maxNonAcceptDepth: dfaBundle.maxNonAcceptDepth
	})
	pullLexRef = ops.pullLex

	const kinds: readonly ParseKind<S>[] = parseTokens.map((t) => recoverKind<ParseKind<S>>(t.name))
	const skipKinds: readonly SkipKind<S>[] = skipTokens.map((t) =>
		recoverSkipKind<SkipKind<S>>(t.name)
	)

	return {
		kinds,
		skipKinds,
		lex: ops.lex,
		relex: ops.relex,
		_internal: internal
	}
}
