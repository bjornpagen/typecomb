import { type Expectation, GrammarError, type GrammarProblem, type Token } from "./errors.ts"
import { evalEvents } from "./eval/events.ts"
import { getGrammarDef, type Grammar } from "./grammar.ts"
import { asObjectRecord, recoverKind, recoverTokenSet, recoverValue } from "./internal/erased.ts"
import { JsonSchemaViolation, toJsonSchema } from "./json.ts"
import type { ParseResult } from "./results.ts"
import {
	createToken,
	encodeUtf8,
	type LexResult,
	registerTokenLexBackend,
	type TokenSet,
	type TokenSetInternal
} from "./tokens.ts"
import { getKernelSync, type IdrisModuleInstance } from "./wasm-host.ts"
import { encodeGrammarToTgs1, encodeTokensOnlyTgs1, type EncodedGrammar } from "./wire-tgs1.ts"

export type ExecutionTier = "Tier0A_Fused" | "Tier0B_Direct" | "Tier1_Gll"
export interface ByteGrammar {
	readonly id: string
	readonly bytes: Uint8Array
}
export type GluingStrategy = "strict" | "allow-unsafe"

export interface CompileOptions {
	readonly strictShadowing?: boolean
	readonly kernel?: IdrisModuleInstance
}
export interface LarkOptions {
	readonly compact?: boolean
	readonly gluingStrategy?: GluingStrategy
	readonly maxBytes?: number
}
export interface LarkStats {
	readonly bytes: number
	readonly rules: number
	readonly terminals: number
}
export interface LarkGuarantees {
	readonly certifiedExact: boolean
	readonly lexEquiv: boolean
	readonly syntaxEquiv: boolean
	readonly isJsonIsomorphic: boolean
}
export type LarkProblem<K extends string = string> =
	| { readonly _tag: "LayoutNotProjected" }
	| { readonly _tag: "LexicalMergeConflict"; readonly left: K; readonly right: K }
	| { readonly _tag: "ShadowedConflict"; readonly shadowed: K; readonly shadower: K }
	| { readonly _tag: "UnrepresentableSelect" }
	| { readonly _tag: "GrammarTooLarge"; readonly actual: number; readonly limit: number }
	| { readonly _tag: "KernelLarkError"; readonly message: string }

export interface LarkArtifact<K extends string, T> {
	readonly _type?: () => T
	readonly _kinds?: () => K
	readonly entry: string
	readonly grammar: string
	readonly sha256: string
	readonly stats: LarkStats
	readonly guarantees: LarkGuarantees
	readonly jsonSchema?: Readonly<Record<string, unknown>>
}
export type LarkResult<K extends string, T> =
	| { readonly _tag: "Ok"; readonly artifact: LarkArtifact<K, T> }
	| { readonly _tag: "Err"; readonly problems: readonly LarkProblem<K>[] }

export interface AnalyzeOptions {
	readonly checkAmbiguity?: boolean
	readonly maxWitnessLength?: number
	readonly maxSearchSteps?: number
}
export type AmbiguityAnalysis<K extends string = string> =
	| { readonly _tag: "ProvenDeterministic" }
	| {
			readonly _tag: "Found"
			readonly witness: readonly K[]
			readonly witnessCount: number
	  }
	| {
			readonly _tag: "Unproven"
			readonly maxWitnessLength: number
			readonly maxSearchSteps: number
	  }
	| { readonly _tag: "Skipped" }

export interface AnalysisReport<K extends string = string> {
	readonly entry: string
	readonly tier: ExecutionTier
	readonly isDeterministic: boolean
	readonly nStates: number
	readonly dfaStates: number
	readonly dfaClasses: number
	readonly ambiguity: AmbiguityAnalysis<K>
}

/** Internal to the package. Registered batches must finish parsing before running any action. */
export const deferParse = Symbol("deferParse")

export interface CompiledEntry<K extends string, T, SK extends string = string> {
	readonly entry: string
	readonly tier: ExecutionTier
	readonly isDeterministic: boolean
	readonly nStates: number
	readonly dfaStates: number
	readonly dfaClasses: number
	readonly tokens: TokenSet<K, SK>
	lex(input: string | Uint8Array): LexResult<K, SK>
	parse(input: string | Uint8Array): ParseResult<K, T>
	[deferParse](input: string | Uint8Array): ParseResult<K, () => ParseResult<K, T>>
	toByteGrammar(): ByteGrammar
	recognize(input: string | Uint8Array): boolean
	analyze(options?: AnalyzeOptions): AnalysisReport<K>
	toLark(options?: LarkOptions): LarkResult<K, T>
}

export interface Compiled<K extends string, Rules, SK extends string = string> {
	readonly tokens: TokenSet<K, SK>
	entry<N extends keyof Rules & string>(name: N): CompiledEntry<K, Rules[N], SK>
	lex(input: string | Uint8Array): LexResult<K, SK>
	parse<N extends keyof Rules & string>(
		entry: N,
		input: string | Uint8Array
	): ParseResult<K, Rules[N]>
	toByteGrammar<N extends keyof Rules & string>(entry: N): ByteGrammar
	recognize<N extends keyof Rules & string>(entry: N, input: string | Uint8Array): boolean
	tierOf<N extends keyof Rules & string>(entry: N): ExecutionTier
	isDeterministic<N extends keyof Rules & string>(entry: N): boolean
	analyze<N extends keyof Rules & string>(entry: N, options?: AnalyzeOptions): AnalysisReport<K>
	toLark<N extends keyof Rules & string>(entry: N, options?: LarkOptions): LarkResult<K, Rules[N]>
}

const recOf = (x: unknown): Readonly<Record<string, unknown>> | null =>
	x !== null && typeof x === "object" ? asObjectRecord(x) : null
const numOf = (x: unknown, fb = 0): number => (typeof x === "number" ? x : fb)
const strOf = (x: unknown, fb = ""): string => (typeof x === "string" ? x : fb)
const boolOf = (x: unknown, fb = false): boolean => (typeof x === "boolean" ? x : fb)
const tierOfCode = (c: number): ExecutionTier =>
	c === 0 ? "Tier0A_Fused" : c === 1 ? "Tier0B_Direct" : "Tier1_Gll"

function unpackKernelErr(err: unknown): {
	readonly tag: string
	readonly args: readonly unknown[]
} {
	const rec = recOf(err)
	if (rec === null) return { tag: "", args: [String(err)] }
	return {
		tag: strOf(rec["_tag"]),
		args: Object.entries(rec)
			.filter(([k]) => k !== "_tag")
			.map(([, v]) => v)
	}
}

function grammarProblemFromKernel(err: unknown, entryName: string): GrammarProblem {
	const { tag, args } = unpackKernelErr(err)
	const msg = strOf(args[0], `${tag}: ${JSON.stringify(args)}`)
	if (msg.includes("nullable rule cycle:")) return { _tag: "CyclicDerivation", cycle: [entryName] }
	if (msg.includes("unproductive grammar rule"))
		return { _tag: "UnproductiveRule", rule: entryName, context: msg }
	if (msg.includes("accepts the empty string")) return { _tag: "EmptyMatchingToken", kind: msg }
	if (msg.includes("is shadowed by")) return { _tag: "ShadowedToken", kind: msg, shadowedBy: "" }
	return { _tag: "KernelError", message: msg }
}

function callLexTokens(
	kernel: IdrisModuleInstance,
	compiledBytes: Uint8Array,
	tokens: TokenSetInternal,
	inputBytes: Uint8Array
): LexResult<string, string> {
	const res = kernel.call("lexCompiled", compiledBytes, inputBytes)
	if (res._tag === "Refused") {
		const off = numOf(unpackKernelErr(res.error).args[0])
		return { tokens: [], invalid: [{ start: off, end: Math.min(off + 1, inputBytes.byteLength) }] }
	}
	const out: Token<string>[] = []
	if (Array.isArray(res.value)) {
		for (let i = 0; i + 2 < res.value.length; i += 3) {
			const meta = tokens.allTokens[numOf(res.value[i], -1)]
			const start = numOf(res.value[i + 1])
			const end = numOf(res.value[i + 2], start)
			if (meta !== undefined && !meta.isSkip) {
				out.push(createToken(meta.name, { start, end }, inputBytes.subarray(start, end)))
			}
		}
	}
	return { tokens: out, invalid: [] }
}

function decodeExpected<K extends string>(
	raw: unknown,
	tokens: TokenSetInternal
): Expectation<K>[] {
	const expected: Expectation<K>[] = []
	if (Array.isArray(raw)) {
		for (const rawId of raw) {
			const meta = tokens.allTokens[numOf(rawId, -1)]
			if (meta !== undefined && !meta.isSkip) {
				expected.push(
					meta.display !== undefined
						? { _tag: "Token", kind: recoverKind<K>(meta.name), display: meta.display }
						: { _tag: "Token", kind: recoverKind<K>(meta.name) }
				)
			}
		}
	}
	return expected
}

function parseFailureFromKernel<K extends string>(
	err: unknown,
	encoded: EncodedGrammar,
	tokens: TokenSetInternal,
	inputBytes: Uint8Array
): ParseResult<K, never> {
	const { tag, args } = unpackKernelErr(err)
	if (tag === "ErrAmbiguous") {
		return {
			_tag: "Ambiguous",
			ambiguity: {
				rule: encoded.ruleNames[numOf(args[0], encoded.entryRuleId)] ?? encoded.entryName,
				span: { start: numOf(args[1]), end: numOf(args[2], inputBytes.byteLength) },
				reason: "no_resolver"
			}
		}
	}
	if (tag === "ErrLex") {
		const off = numOf(args[0])
		return {
			_tag: "Rejected",
			error: {
				_tag: "InvalidCharacters",
				span: { start: off, end: Math.min(off + 1, inputBytes.byteLength) }
			}
		}
	}
	const context = [{ rule: encoded.entryName, label: encoded.entryLabel, startOffset: 0 }]
	if (tag === "ErrUnexpectedToken") {
		const rawStart = numOf(args[0])
		const rawEnd = numOf(args[1], rawStart)
		const tokId = numOf(args[2], -1)
		const tokenIndex = numOf(args[3])
		const expected = decodeExpected<K>(args[4], tokens)
		const start = Math.max(0, Math.min(rawStart, inputBytes.byteLength))
		const end = Math.max(start, Math.min(rawEnd, inputBytes.byteLength))
		const span = { start, end }
		const meta = tokens.allTokens[tokId]
		const kindName = meta !== undefined ? meta.name : `token#${tokId}`
		const token = createToken(recoverKind<K>(kindName), span, inputBytes.subarray(start, end))
		return {
			_tag: "Rejected",
			error: { _tag: "UnexpectedToken", token, tokenIndex, expected, context }
		}
	}
	const off = numOf(args[0], inputBytes.byteLength)
	const msg = strOf(args[2], tag)
	const expected = decodeExpected<K>(args[3], tokens)
	return {
		_tag: "Rejected",
		error: {
			_tag: "UnexpectedEnd",
			offset: off,
			expected,
			context,
			...(msg ? { hint: { message: msg } } : {})
		}
	}
}

function callAnalyzeSpec<K extends string>(
	kernel: IdrisModuleInstance,
	encoded: EncodedGrammar,
	tokens: TokenSetInternal,
	options?: AnalyzeOptions
): AnalysisReport<K> {
	const checkAmbig = options?.checkAmbiguity ?? false
	const maxWitnessLen = Math.max(0, Math.floor(options?.maxWitnessLength ?? 16))
	const maxSearchSteps = Math.max(0, Math.floor(options?.maxSearchSteps ?? 500))
	const res = kernel.call(
		"analyzeSpec",
		encoded.specBytes,
		checkAmbig ? 1 : 0,
		maxWitnessLen,
		maxSearchSteps
	)
	if (res._tag === "Refused") {
		throw new GrammarError([grammarProblemFromKernel(res.error, encoded.entryName)])
	}
	const r = recOf(res.value)
	const tier = tierOfCode(numOf(r?.["tier"], 2))
	const ambTag = numOf(r?.["ambiguityTag"], 3)
	let ambiguity: AmbiguityAnalysis<K>
	if (ambTag === 0) {
		ambiguity = { _tag: "ProvenDeterministic" }
	} else if (ambTag === 1) {
		const rawToks = Array.isArray(r?.["witnessToks"]) ? r["witnessToks"] : []
		const witness: K[] = []
		for (const rawId of rawToks) {
			const meta = tokens.allTokens[numOf(rawId, -1)]
			if (meta !== undefined) witness.push(recoverKind<K>(meta.name))
		}
		ambiguity = {
			_tag: "Found",
			witness,
			witnessCount: numOf(r?.["witnessCount"], 2)
		}
	} else if (ambTag === 2) {
		ambiguity = {
			_tag: "Unproven",
			maxWitnessLength: numOf(r?.["maxWitnessLen"], maxWitnessLen),
			maxSearchSteps: numOf(r?.["maxSearchSteps"], maxSearchSteps)
		}
	} else {
		ambiguity = { _tag: "Skipped" }
	}
	return {
		entry: encoded.entryName,
		tier,
		isDeterministic: boolOf(r?.["isDeterministic"], tier !== "Tier1_Gll"),
		nStates: numOf(r?.["nStates"]),
		dfaStates: numOf(r?.["dfaStates"]),
		dfaClasses: numOf(r?.["dfaClasses"]),
		ambiguity
	}
}

function callEmitLark<K extends string, T>(
	kernel: IdrisModuleInstance,
	encoded: EncodedGrammar,
	options?: LarkOptions
): LarkResult<K, T> {
	const gluingStrategy: GluingStrategy = options?.gluingStrategy ?? "strict"
	const rawMaxBytes = options?.maxBytes
	const wireMaxBytes = rawMaxBytes !== undefined && rawMaxBytes > 0 ? Math.floor(rawMaxBytes) : 0
	const res = kernel.call(
		"emitLarkFromSpec",
		encoded.specBytes,
		options?.compact ? 1 : 0,
		gluingStrategy === "allow-unsafe" ? 1 : 0,
		wireMaxBytes
	)
	if (res._tag === "Refused") {
		const { tag, args } = unpackKernelErr(res.error)
		if (tag === "ErrLarkTooLarge") {
			return {
				_tag: "Err",
				problems: [{ _tag: "GrammarTooLarge", actual: numOf(args[0]), limit: numOf(args[1]) }]
			}
		}
		const msg = strOf(args[0], JSON.stringify(res.error))
		const prob: LarkProblem<K> = msg.includes("layout-sensitive")
			? { _tag: "LayoutNotProjected" }
			: msg.includes("Select")
				? { _tag: "UnrepresentableSelect" }
				: { _tag: "KernelLarkError", message: msg }
		return { _tag: "Err", problems: [prob] }
	}
	const r = recOf(res.value)
	const lexEquiv = boolOf(r?.["lexEquiv"], false)
	const syntaxEquiv = boolOf(r?.["syntaxEquiv"], false)
	const certifiedExact = boolOf(r?.["certifiedExact"], lexEquiv && syntaxEquiv)
	const stats: LarkStats = {
		bytes: numOf(r?.["statsBytes"]),
		rules: numOf(r?.["statsRules"]),
		terminals: numOf(r?.["statsTerminals"])
	}
	if (rawMaxBytes !== undefined && rawMaxBytes <= 0 && stats.bytes > rawMaxBytes) {
		return {
			_tag: "Err",
			problems: [
				{
					_tag: "GrammarTooLarge",
					actual: stats.bytes,
					limit: Math.max(0, Math.floor(rawMaxBytes))
				}
			]
		}
	}
	const jsonSchema =
		encoded.jsonRootSchema !== null ? toJsonSchema(encoded.jsonRootSchema) : undefined
	return {
		_tag: "Ok",
		artifact: {
			entry: encoded.entryName,
			grammar: strOf(r?.["grammarText"]),
			sha256: strOf(r?.["sha256Hex"]),
			stats,
			guarantees: {
				certifiedExact,
				lexEquiv,
				syntaxEquiv,
				isJsonIsomorphic: encoded.jsonRootSchema !== null
			},
			...(jsonSchema !== undefined ? { jsonSchema } : {})
		}
	}
}

const tokenCompiledCache = new WeakMap<TokenSetInternal, Uint8Array>()
registerTokenLexBackend((internal, inputBytes) => {
	const kernel = getKernelSync()
	let compiled = tokenCompiledCache.get(internal)
	if (compiled === undefined) {
		const spec = encodeTokensOnlyTgs1(internal)
		const chk = kernel.call("compileSpec", spec)
		if (chk._tag === "Refused")
			throw new GrammarError([grammarProblemFromKernel(chk.error, "tokens")])
		const bytes = recOf(chk.value)?.["compiledBytes"]
		if (!(bytes instanceof Uint8Array))
			throw new GrammarError([{ _tag: "KernelError", message: "compileSpec returned no bytes" }])
		compiled = bytes
		tokenCompiledCache.set(internal, compiled)
	}
	return callLexTokens(kernel, compiled, internal, inputBytes)
})

function compileSingleEntry<K extends string, T, SK extends string>(
	def: ReturnType<typeof getGrammarDef>,
	entry: string,
	options?: CompileOptions
): CompiledEntry<K, T, SK> {
	const encoded = encodeGrammarToTgs1(
		def,
		entry,
		options?.strictShadowing !== undefined ? { strictShadowing: options.strictShadowing } : {}
	)
	const kernel = options?.kernel ?? getKernelSync()
	const chk = kernel.call("compileSpec", encoded.specBytes)
	if (chk._tag === "Refused") throw new GrammarError([grammarProblemFromKernel(chk.error, entry)])
	const r = recOf(chk.value)
	const compiledBytes = r?.["compiledBytes"]
	if (!(compiledBytes instanceof Uint8Array)) {
		throw new GrammarError([{ _tag: "KernelError", message: "compileSpec returned no TGC1 bytes" }])
	}
	const tier = tierOfCode(numOf(r?.["tier"], 2))
	const tokenSet = recoverTokenSet<K, SK>(def.tokenSet)

	let cachedGrammar: ByteGrammar | undefined
	const toByteGrammar = (): ByteGrammar => {
		if (encoded.hasJsonValidator)
			throw new GrammarError([
				{
					_tag: "KernelError",
					message: "TCB1 cannot project local JSON validators. Use JSON Schema output."
				}
			])
		if (cachedGrammar === undefined) {
			const res = kernel.call("emitByteGrammarFromSpec", encoded.specBytes)
			if (res._tag === "Refused")
				throw new GrammarError([grammarProblemFromKernel(res.error, entry)])
			const bundle = recOf(res.value)
			const bytes = bundle?.["bytes"]
			const id = bundle?.["sha256Hex"]
			if (!(bytes instanceof Uint8Array) || typeof id !== "string" || !/^[0-9a-f]{64}$/u.test(id))
				throw new GrammarError([{ _tag: "KernelError", message: "Invalid TCB1 export result" }])
			cachedGrammar = { id, bytes }
		}
		return { id: cachedGrammar.id, bytes: cachedGrammar.bytes.slice() }
	}

	const catchJsonViolation = (fn: () => ParseResult<K, T>): ParseResult<K, T> => {
		try {
			return fn()
		} catch (err) {
			if (err instanceof JsonSchemaViolation) {
				return {
					_tag: "Rejected",
					error: {
						_tag: "UnexpectedEnd",
						offset: err.span.end,
						expected: [{ _tag: "Label", label: err.expectedLabel }],
						context: [{ rule: entry, label: null, startOffset: err.span.start }],
						hint: { message: err.message, span: err.span }
					}
				}
			}
			throw err
		}
	}

	const runParseEvents = (bytes: Uint8Array): ParseResult<K, readonly number[]> => {
		const res = kernel.call("parseCompiled", compiledBytes, bytes)
		if (res._tag === "Refused")
			return parseFailureFromKernel<K>(res.error, encoded, def.tokens, bytes)
		const rec = recOf(res.value)
		const rawEvents = rec?.["events"]
		if (!Array.isArray(rawEvents)) {
			return {
				_tag: "Rejected",
				error: { _tag: "UnexpectedEnd", offset: 0, expected: [], context: [] }
			}
		}
		return {
			_tag: "Parsed",
			value: recoverValue<readonly number[]>(rawEvents),
			span: { start: 0, end: bytes.byteLength }
		}
	}

	const prepare = (input: string | Uint8Array): ParseResult<K, () => ParseResult<K, T>> => {
		const bytes = encodeUtf8(input)
		const events = runParseEvents(bytes)
		if (events._tag !== "Parsed") return events
		return {
			_tag: "Parsed",
			span: events.span,
			value: () =>
				catchJsonViolation(() => evalEvents<K, T>(def.tokens, encoded, events.value, bytes))
		}
	}
	const runParse = (input: string | Uint8Array): ParseResult<K, T> => {
		const result = prepare(input)
		return result._tag === "Parsed" ? result.value() : result
	}

	return {
		entry,
		tier,
		isDeterministic: boolOf(r?.["isDeterministic"], tier !== "Tier1_Gll"),
		nStates: numOf(r?.["nStates"]),
		dfaStates: numOf(r?.["dfaStates"]),
		dfaClasses: numOf(r?.["dfaClasses"]),
		tokens: tokenSet,
		lex(input: string | Uint8Array): LexResult<K, SK> {
			const raw = callLexTokens(kernel, compiledBytes, def.tokens, encodeUtf8(input))
			return {
				tokens: raw.tokens.map((t) =>
					createToken(recoverKind<K>(t.kind), t.span, t.bytes, t.origin)
				),
				invalid: raw.invalid
			}
		},
		parse: runParse,
		[deferParse]: prepare,
		toByteGrammar,
		recognize: (input) => {
			const bytes = encodeUtf8(input)
			return (
				(encoded.jsonRootSchema !== null ? runParse(bytes) : runParseEvents(bytes))._tag ===
				"Parsed"
			)
		},
		analyze: (analyzeOptions) => callAnalyzeSpec<K>(kernel, encoded, def.tokens, analyzeOptions),
		toLark: (larkOptions) => callEmitLark<K, T>(kernel, encoded, larkOptions)
	}
}

/** Compiles a typed `Grammar` via the verified Idris 2 Wasm64 kernel. */
export function compile<
	K extends string,
	Rules,
	N extends keyof Rules & string,
	SK extends string = string
>(g: Grammar<K, Rules, SK>, entry: N, options?: CompileOptions): CompiledEntry<K, Rules[N], SK>
export function compile<K extends string, Rules, SK extends string = string>(
	g: Grammar<K, Rules, SK>,
	options?: CompileOptions
): Compiled<K, Rules, SK>
export function compile<K extends string, Rules, SK extends string = string>(
	g: Grammar<K, Rules, SK>,
	entryOrOptions?: (keyof Rules & string) | CompileOptions,
	maybeOptions?: CompileOptions
): CompiledEntry<K, unknown, SK> | Compiled<K, Rules, SK> {
	const def = getGrammarDef(g)
	if (typeof entryOrOptions === "string") {
		return compileSingleEntry<K, unknown, SK>(def, entryOrOptions, maybeOptions)
	}
	const tokenSet = recoverTokenSet<K, SK>(def.tokenSet)
	const cache = new Map<string, CompiledEntry<K, unknown, SK>>()
	const getEntry = <N extends keyof Rules & string>(name: N): CompiledEntry<K, Rules[N], SK> => {
		const hit = cache.get(name)
		if (hit !== undefined) return recoverValue<CompiledEntry<K, Rules[N], SK>>(hit)
		const c = compileSingleEntry<K, Rules[N], SK>(def, name, entryOrOptions)
		cache.set(name, c)
		return c
	}
	if (def.ruleOrder[0] !== undefined) {
		cache.set(
			def.ruleOrder[0],
			compileSingleEntry<K, unknown, SK>(def, def.ruleOrder[0], entryOrOptions)
		)
	}
	return {
		tokens: tokenSet,
		entry: getEntry,
		lex: (input) => tokenSet.lex(input),
		parse: (entry, input) => getEntry(entry).parse(input),
		toByteGrammar: (entry) => getEntry(entry).toByteGrammar(),
		recognize: (entry, input) => getEntry(entry).recognize(input),
		tierOf: (entry) => getEntry(entry).tier,
		isDeterministic: (entry) => getEntry(entry).isDeterministic,
		analyze: (entry, analyzeOptions) => getEntry(entry).analyze(analyzeOptions),
		toLark: (entry, larkOptions) => getEntry(entry).toLark(larkOptions)
	}
}
