import { assertNever, type GrammarProblem, type Token } from "../errors.ts"
import type { GrammarDef } from "../grammar.ts"
import { eraseMap } from "../internal/erased.ts"
import type { CompiledTokenMeta, TokenSetInternal } from "../lex/types.ts"
import type { BodyNode, JsonSchemaNode, PNode, PrecAnnotation } from "../parser.ts"
import type { Span } from "../span.ts"
import type { BranchId, Build, KindId, RawBranch, RawIR, RawItem, RawRule, RuleId } from "./ir.ts"

const EMPTY_ARRAY: readonly unknown[] = []
const EMPTY_BYTES = new Uint8Array(0)
const ZERO_SPAN: Span = { start: 0, end: 0 }

interface LoweredBranchSpec {
	readonly items: readonly RawItem[]
	readonly build: Build
	readonly followForbid: bigint
}

export interface LowerResult {
	readonly ir: RawIR
	readonly problems: readonly GrammarProblem[]
	readonly hasFatalRefErrors: boolean
}

const parseJsonStringFn = eraseMap<Token<string>, unknown>((tok) => {
	try {
		return JSON.parse(tok.text)
	} catch {
		return tok.text
	}
})

const parseJsonNumberFn = eraseMap<Token<string>, number>((tok) => Number(tok.text))

const buildJsonPairFn = eraseMap<
	readonly [unknown, Token<string>, unknown],
	readonly [string, unknown]
>(([k, , v]) => [typeof k === "string" ? k : String(k), v])

const buildJsonObjectFn = eraseMap<
	readonly (readonly [string, unknown])[],
	Readonly<Record<string, unknown>>
>((pairs) => {
	const obj: Record<string, unknown> = {}
	for (const [k, v] of pairs) {
		obj[k] = v
	}
	return obj
})

const buildBetweenMiddleFn = eraseMap<readonly [unknown, unknown, unknown], unknown>(
	([, mid]) => mid
)

function findTokenByConstOrNames(
	tokens: TokenSetInternal,
	constLit: string | null,
	fallbackNames: readonly string[]
): KindId {
	if (constLit !== null) {
		for (const meta of tokens.parseTokens) {
			if (meta.constantString === constLit) {
				return meta.parseKindId
			}
		}
	}
	for (const name of fallbackNames) {
		const id = tokens.kindToId.get(name)
		if (id !== undefined) return id
	}
	return -1
}

function findConstToken(tokens: TokenSetInternal, constLit: string): CompiledTokenMeta | null {
	for (const meta of tokens.parseTokens) {
		if (meta.constantString === constLit) return meta
	}
	return null
}

function extractStaticTagBranches(
	node: PNode,
	def: GrammarDef,
	tokens: TokenSetInternal,
	visitedRules: Set<string>
): readonly { readonly tagValue: string; readonly parserNode: PNode }[] | null {
	switch (node.tag) {
		case "Succeed":
			return typeof node.value === "string" ? [{ tagValue: node.value, parserNode: node }] : null
		case "Json":
			if (node.schema.tag === "Literal" && typeof node.schema.value === "string") {
				return [{ tagValue: node.schema.value, parserNode: node }]
			}
			if (node.schema.tag === "Union") {
				const out: { readonly tagValue: string; readonly parserNode: PNode }[] = []
				for (const opt of node.schema.options) {
					const sub = extractStaticTagBranches(
						{ tag: "Json", schema: opt },
						def,
						tokens,
						visitedRules
					)
					if (sub === null) return null
					for (const entry of sub) out.push(entry)
				}
				return out
			}
			return null
		case "Alt": {
			const out: { readonly tagValue: string; readonly parserNode: PNode }[] = []
			for (const opt of node.options) {
				const sub = extractStaticTagBranches(opt, def, tokens, visitedRules)
				if (sub === null) return null
				for (const entry of sub) out.push(entry)
			}
			return out
		}
		case "Label": {
			const sub = extractStaticTagBranches(node.inner, def, tokens, visitedRules)
			if (sub === null) return null
			return sub.map((entry) => ({
				tagValue: entry.tagValue,
				parserNode: { tag: "Label", inner: entry.parserNode, name: node.name }
			}))
		}
		case "Hide": {
			const sub = extractStaticTagBranches(node.inner, def, tokens, visitedRules)
			if (sub === null) return null
			return sub.map((entry) => ({
				tagValue: entry.tagValue,
				parserNode: { tag: "Hide", inner: entry.parserNode }
			}))
		}
		case "NotFollowedBy": {
			const sub = extractStaticTagBranches(node.inner, def, tokens, visitedRules)
			if (sub === null) return null
			return sub.map((entry) => ({
				tagValue: entry.tagValue,
				parserNode: { tag: "NotFollowedBy", inner: entry.parserNode, kinds: node.kinds }
			}))
		}
		case "Map": {
			// Soundness: only probe when `fn` takes 0 args, or `inner` has a single deterministic value.
			if (node.fn.length === 0) {
				try {
					const res = node.fn(undefined, ZERO_SPAN)
					if (typeof res === "string") {
						return [{ tagValue: res, parserNode: node.inner }]
					}
				} catch {
					return null
				}
				return null
			}
			if (node.inner.tag === "Succeed") {
				try {
					const res = node.fn(node.inner.value, ZERO_SPAN)
					if (typeof res === "string") {
						return [{ tagValue: res, parserNode: node.inner }]
					}
				} catch {
					return null
				}
				return null
			}
			if (node.inner.tag === "Tok") {
				const kindId = tokens.kindToId.get(node.inner.kind)
				const meta = kindId !== undefined ? tokens.parseTokens[kindId] : undefined
				if (meta !== undefined && meta.constantString !== null) {
					const probeToken: Token<string> = {
						kind: node.inner.kind,
						span: ZERO_SPAN,
						origin: "source",
						bytes: EMPTY_BYTES,
						text: meta.constantString
					}
					try {
						const res = node.fn(probeToken, ZERO_SPAN)
						if (typeof res === "string") {
							return [{ tagValue: res, parserNode: node.inner }]
						}
					} catch {
						return null
					}
				}
			}
			return null
		}
		case "Ref": {
			if (node.grammar !== def.id || node.refOpts !== null) return null
			if (visitedRules.has(node.rule)) return null
			const body = def.rules.get(node.rule)
			if (body === undefined || body.tag !== "Plain") return null
			const nextVisited = new Set(visitedRules)
			nextVisited.add(node.rule)
			return extractStaticTagBranches(body.node, def, tokens, nextVisited)
		}
		case "Tok":
		case "Seq":
		case "Opt":
		case "Many":
		case "SepBy":
		case "Select":
			return null
		default:
			return assertNever(node)
	}
}

export function lowerGrammar(def: GrammarDef): LowerResult {
	const tokens = def.tokens
	const problems: GrammarProblem[] = []
	let hasFatalRefErrors = false

	const userRuleIds = new Map<string, RuleId>()
	const userRuleNames: string[] = []
	const rules: {
		id: RuleId
		name: string
		owner: RuleId
		isUser: boolean
		label: string | null
		hidden: boolean
		resolver: ReturnType<typeof def.resolvers.get> | null
		branches: BranchId[]
		sourceNode: PNode | BodyNode
		jsonSchema: JsonSchemaNode | null
	}[] = []
	const branches: RawBranch[] = []
	const jsonRootSchemas = new Map<string, JsonSchemaNode>()

	// 1. Pre-allocate user rules in declaration order
	for (const name of def.ruleOrder) {
		const id = rules.length
		userRuleIds.set(name, id)
		userRuleNames.push(name)
		const body = def.rules.get(name)
		const rawLabel = def.labels.get(name) ?? null
		if (rawLabel !== null && rawLabel.length === 0) {
			problems.push({ _tag: "EmptyLabel", rule: name })
		}
		const jsonSchema =
			body !== undefined && body.tag === "Plain" && body.node.tag === "Json"
				? body.node.schema
				: null
		if (jsonSchema !== null) {
			jsonRootSchemas.set(name, jsonSchema)
		}
		rules.push({
			id,
			name,
			owner: id,
			isUser: true,
			label: rawLabel,
			hidden: false,
			resolver: def.resolvers.get(name) ?? null,
			branches: [],
			sourceNode: body ?? { tag: "Plain", node: { tag: "Succeed", value: undefined } },
			jsonSchema
		})
	}

	const hiddenCounters = new Map<RuleId, number>()
	const hiddenMemo = new Map<RuleId, Map<PNode, RuleId>>()
	const jsonSchemaMemo = new Map<RuleId, Map<JsonSchemaNode, RuleId>>()

	function ownerNameOf(owner: RuleId): string {
		return rules[owner]?.name ?? "<unknown>"
	}

	function allocHiddenRule(
		owner: RuleId,
		sourceNode: PNode,
		opts?: {
			readonly label?: string | null
			readonly hidden?: boolean
			readonly jsonSchema?: JsonSchemaNode | null
		}
	): RuleId {
		const id = rules.length
		const count = hiddenCounters.get(owner) ?? 0
		hiddenCounters.set(owner, count + 1)
		rules.push({
			id,
			name: `${ownerNameOf(owner)}#${count}`,
			owner,
			isUser: false,
			label: opts?.label ?? null,
			hidden: opts?.hidden ?? false,
			resolver: null,
			branches: [],
			sourceNode,
			jsonSchema: opts?.jsonSchema ?? null
		})
		return id
	}

	function addBranch(
		ruleId: RuleId,
		spec: LoweredBranchSpec,
		index: number,
		sourceBranchIndex: number,
		prec: PrecAnnotation | null,
		branchTag: string | null
	): BranchId {
		const id = branches.length
		branches.push({
			id,
			rule: ruleId,
			index,
			sourceBranchIndex,
			items: spec.items,
			build: spec.build,
			prec,
			branchTag,
			followForbid: spec.followForbid
		})
		const rule = rules[ruleId]
		if (rule !== undefined) {
			rule.branches.push(id)
		}
		return id
	}

	function resolveTokKind(kind: string, owner: RuleId): KindId {
		const id = tokens.kindToId.get(kind)
		if (id === undefined) {
			problems.push({ _tag: "UnknownTokenKind", rule: ownerNameOf(owner), kind })
			hasFatalRefErrors = true
			return 0
		}
		return id
	}

	function requireJsonToken(
		constLit: string | null,
		fallbackNames: readonly string[],
		owner: RuleId
	): KindId {
		const id = findTokenByConstOrNames(tokens, constLit, fallbackNames)
		if (id < 0) {
			const missingName = fallbackNames[0] ?? constLit ?? "JsonToken"
			problems.push({ _tag: "UnknownTokenKind", rule: ownerNameOf(owner), kind: missingName })
			hasFatalRefErrors = true
			return 0
		}
		return id
	}

	function lowerJsonSchemaRule(schema: JsonSchemaNode, owner: RuleId): RuleId {
		let ownerMap = jsonSchemaMemo.get(owner)
		if (ownerMap === undefined) {
			ownerMap = new Map()
			jsonSchemaMemo.set(owner, ownerMap)
		}
		const cached = ownerMap.get(schema)
		if (cached !== undefined) return cached

		const ruleId = allocHiddenRule(owner, { tag: "Json", schema }, { jsonSchema: schema })
		ownerMap.set(schema, ruleId)
		const specs = lowerJsonBranches(schema, owner)
		for (let i = 0; i < specs.length; i++) {
			const spec = specs[i]
			if (spec !== undefined) {
				addBranch(ruleId, spec, i, i, null, null)
			}
		}
		return ruleId
	}

	function lowerJsonBranches(schema: JsonSchemaNode, owner: RuleId): LoweredBranchSpec[] {
		switch (schema.tag) {
			case "String": {
				const k = requireJsonToken(null, ["String", "Str", "JsonString", "STRING"], owner)
				return [
					{
						items: [{ tag: "Tok", kind: k, mapFn: parseJsonStringFn }],
						build: { tag: "Single" },
						followForbid: 0n
					}
				]
			}
			case "Number":
			case "Integer": {
				const k = requireJsonToken(
					null,
					["Number", "Num", "JsonNumber", "NUMBER", "Int", "Integer"],
					owner
				)
				return [
					{
						items: [{ tag: "Tok", kind: k, mapFn: parseJsonNumberFn }],
						build: { tag: "Single" },
						followForbid: 0n
					}
				]
			}
			case "Boolean": {
				const kTrue = requireJsonToken("true", ["True", "TRUE"], owner)
				const kFalse = requireJsonToken("false", ["False", "FALSE"], owner)
				return [
					{
						items: [{ tag: "Tok", kind: kTrue, mapFn: null }],
						build: { tag: "Const", value: true },
						followForbid: 0n
					},
					{
						items: [{ tag: "Tok", kind: kFalse, mapFn: null }],
						build: { tag: "Const", value: false },
						followForbid: 0n
					}
				]
			}
			case "Null": {
				const kNull = requireJsonToken("null", ["Null", "NULL"], owner)
				return [
					{
						items: [{ tag: "Tok", kind: kNull, mapFn: null }],
						build: { tag: "Const", value: null },
						followForbid: 0n
					}
				]
			}
			case "Literal": {
				if (typeof schema.value === "boolean") {
					const k = schema.value
						? requireJsonToken("true", ["True", "TRUE"], owner)
						: requireJsonToken("false", ["False", "FALSE"], owner)
					return [
						{
							items: [{ tag: "Tok", kind: k, mapFn: null }],
							build: { tag: "Const", value: schema.value },
							followForbid: 0n
						}
					]
				}
				if (typeof schema.value === "number") {
					const k = requireJsonToken(
						null,
						["Number", "Num", "JsonNumber", "NUMBER", "Int", "Integer"],
						owner
					)
					return [
						{
							items: [{ tag: "Tok", kind: k, mapFn: parseJsonNumberFn }],
							build: { tag: "Single" },
							followForbid: 0n
						}
					]
				}
				const dedicated = findConstToken(tokens, JSON.stringify(schema.value))
				if (dedicated !== null) {
					return [
						{
							items: [{ tag: "Tok", kind: dedicated.parseKindId, mapFn: null }],
							build: { tag: "Const", value: schema.value },
							followForbid: 0n
						}
					]
				}
				const k = requireJsonToken(null, ["String", "Str", "JsonString", "STRING"], owner)
				return [
					{
						items: [{ tag: "Tok", kind: k, mapFn: parseJsonStringFn }],
						build: { tag: "Single" },
						followForbid: 0n
					}
				]
			}
			case "Array": {
				const kLBracket = requireJsonToken("[", ["LBracket", "LBRACKET"], owner)
				const kRBracket = requireJsonToken("]", ["RBracket", "RBRACKET"], owner)
				const kComma = requireJsonToken(",", ["Comma", "COMMA"], owner)
				const itemRule = lowerJsonSchemaRule(schema.item, owner)
				const listRule = allocHiddenRule(owner, { tag: "Json", schema })
				addBranch(
					listRule,
					{
						items: [{ tag: "Ref", rule: itemRule, refOpts: null }],
						build: { tag: "ListOne" },
						followForbid: 0n
					},
					0,
					0,
					null,
					null
				)
				addBranch(
					listRule,
					{
						items: [
							{ tag: "Ref", rule: listRule, refOpts: null },
							{ tag: "Tok", kind: kComma, mapFn: null },
							{ tag: "Ref", rule: itemRule, refOpts: null }
						],
						build: { tag: "ListSnocSep" },
						followForbid: 0n
					},
					1,
					1,
					null,
					null
				)
				const itemsRule = allocHiddenRule(owner, { tag: "Json", schema })
				addBranch(
					itemsRule,
					{
						items: [{ tag: "Ref", rule: listRule, refOpts: null }],
						build: { tag: "ListFinalize" },
						followForbid: 0n
					},
					0,
					0,
					null,
					null
				)
				addBranch(
					itemsRule,
					{
						items: [],
						build: { tag: "Const", value: EMPTY_ARRAY },
						followForbid: 0n
					},
					1,
					1,
					null,
					null
				)
				return [
					{
						items: [
							{ tag: "Tok", kind: kLBracket, mapFn: null },
							{ tag: "Ref", rule: itemsRule, refOpts: null },
							{ tag: "Tok", kind: kRBracket, mapFn: null }
						],
						build: { tag: "Map", inner: { tag: "Tuple" }, fn: buildBetweenMiddleFn },
						followForbid: 0n
					}
				]
			}
			case "Object": {
				const kLBrace = requireJsonToken("{", ["LBrace", "LBRACE"], owner)
				const kRBrace = requireJsonToken("}", ["RBrace", "RBRACE"], owner)
				const kColon = requireJsonToken(":", ["Colon", "COLON"], owner)
				const kComma = requireJsonToken(",", ["Comma", "COMMA"], owner)
				const kString = requireJsonToken(null, ["String", "Str", "JsonString", "STRING"], owner)

				if (schema.fields.length === 0) {
					return [
						{
							items: [
								{ tag: "Tok", kind: kLBrace, mapFn: null },
								{ tag: "Tok", kind: kRBrace, mapFn: null }
							],
							build: {
								tag: "Map",
								inner: { tag: "Const", value: EMPTY_ARRAY },
								fn: buildJsonObjectFn
							},
							followForbid: 0n
						}
					]
				}

				const valSchema: JsonSchemaNode =
					schema.fields.length === 1 && schema.fields[0] !== undefined
						? schema.fields[0].schema
						: { tag: "Union", options: schema.fields.map((f) => f.schema) }
				const valRule = lowerJsonSchemaRule(valSchema, owner)

				const pairRule = allocHiddenRule(owner, { tag: "Json", schema })
				addBranch(
					pairRule,
					{
						items: [
							{ tag: "Tok", kind: kString, mapFn: parseJsonStringFn },
							{ tag: "Tok", kind: kColon, mapFn: null },
							{ tag: "Ref", rule: valRule, refOpts: null }
						],
						build: { tag: "Map", inner: { tag: "Tuple" }, fn: buildJsonPairFn },
						followForbid: 0n
					},
					0,
					0,
					null,
					null
				)

				const listRule = allocHiddenRule(owner, { tag: "Json", schema })
				addBranch(
					listRule,
					{
						items: [{ tag: "Ref", rule: pairRule, refOpts: null }],
						build: { tag: "ListOne" },
						followForbid: 0n
					},
					0,
					0,
					null,
					null
				)
				addBranch(
					listRule,
					{
						items: [
							{ tag: "Ref", rule: listRule, refOpts: null },
							{ tag: "Tok", kind: kComma, mapFn: null },
							{ tag: "Ref", rule: pairRule, refOpts: null }
						],
						build: { tag: "ListSnocSep" },
						followForbid: 0n
					},
					1,
					1,
					null,
					null
				)

				const pairsRule = allocHiddenRule(owner, { tag: "Json", schema })
				addBranch(
					pairsRule,
					{
						items: [{ tag: "Ref", rule: listRule, refOpts: null }],
						build: { tag: "Map", inner: { tag: "ListFinalize" }, fn: buildJsonObjectFn },
						followForbid: 0n
					},
					0,
					0,
					null,
					null
				)
				addBranch(
					pairsRule,
					{
						items: [],
						build: {
							tag: "Map",
							inner: { tag: "Const", value: EMPTY_ARRAY },
							fn: buildJsonObjectFn
						},
						followForbid: 0n
					},
					1,
					1,
					null,
					null
				)

				return [
					{
						items: [
							{ tag: "Tok", kind: kLBrace, mapFn: null },
							{ tag: "Ref", rule: pairsRule, refOpts: null },
							{ tag: "Tok", kind: kRBrace, mapFn: null }
						],
						build: { tag: "Map", inner: { tag: "Tuple" }, fn: buildBetweenMiddleFn },
						followForbid: 0n
					}
				]
			}
			case "Union": {
				// Merge options sharing the same JSON first-token category so union stays unambiguous & LL(1).
				const flatOptions: JsonSchemaNode[] = []
				const stack: JsonSchemaNode[] = schema.options.toReversed()
				while (stack.length > 0) {
					const cur = stack.pop()
					if (cur === undefined) continue
					if (cur.tag === "Union") {
						for (let i = cur.options.length - 1; i >= 0; i--) {
							const sub = cur.options[i]
							if (sub !== undefined) stack.push(sub)
						}
					} else {
						flatOptions.push(cur)
					}
				}

				let hasString = false
				let hasNumber = false
				let hasTrue = false
				let hasFalse = false
				let hasNull = false
				const arrayItems: JsonSchemaNode[] = []
				const objectFields: {
					readonly key: string
					readonly schema: JsonSchemaNode
					readonly optional: boolean
				}[] = []
				let hasObject = false
				const dedicatedStrings = new Map<KindId, string>()

				for (const opt of flatOptions) {
					switch (opt.tag) {
						case "String":
							hasString = true
							break
						case "Number":
						case "Integer":
							hasNumber = true
							break
						case "Boolean":
							hasTrue = true
							hasFalse = true
							break
						case "Null":
							hasNull = true
							break
						case "Literal":
							if (typeof opt.value === "string") {
								const dedicated = findConstToken(tokens, JSON.stringify(opt.value))
								if (dedicated !== null && !hasString) {
									dedicatedStrings.set(dedicated.parseKindId, opt.value)
								} else {
									hasString = true
								}
							} else if (typeof opt.value === "number") {
								hasNumber = true
							} else if (opt.value) {
								hasTrue = true
							} else {
								hasFalse = true
							}
							break
						case "Array":
							arrayItems.push(opt.item)
							break
						case "Object":
							hasObject = true
							for (const f of opt.fields) objectFields.push(f)
							break
						case "Union":
							break
						default:
							assertNever(opt)
					}
				}

				const out: LoweredBranchSpec[] = []
				if (hasString) {
					for (const b of lowerJsonBranches({ tag: "String" }, owner)) out.push(b)
				} else {
					for (const [kindId, val] of dedicatedStrings) {
						out.push({
							items: [{ tag: "Tok", kind: kindId, mapFn: null }],
							build: { tag: "Const", value: val },
							followForbid: 0n
						})
					}
				}
				if (hasNumber) {
					for (const b of lowerJsonBranches({ tag: "Number" }, owner)) out.push(b)
				}
				if (hasTrue) {
					const kTrue = requireJsonToken("true", ["True", "TRUE"], owner)
					out.push({
						items: [{ tag: "Tok", kind: kTrue, mapFn: null }],
						build: { tag: "Const", value: true },
						followForbid: 0n
					})
				}
				if (hasFalse) {
					const kFalse = requireJsonToken("false", ["False", "FALSE"], owner)
					out.push({
						items: [{ tag: "Tok", kind: kFalse, mapFn: null }],
						build: { tag: "Const", value: false },
						followForbid: 0n
					})
				}
				if (hasNull) {
					for (const b of lowerJsonBranches({ tag: "Null" }, owner)) out.push(b)
				}
				if (arrayItems.length > 0) {
					const mergedItem: JsonSchemaNode =
						arrayItems.length === 1 && arrayItems[0] !== undefined
							? arrayItems[0]
							: { tag: "Union", options: arrayItems }
					for (const b of lowerJsonBranches({ tag: "Array", item: mergedItem }, owner)) {
						out.push(b)
					}
				}
				if (hasObject) {
					for (const b of lowerJsonBranches({ tag: "Object", fields: objectFields }, owner)) {
						out.push(b)
					}
				}
				return out
			}
			default:
				return assertNever(schema)
		}
	}

	function lowerItem(node: PNode, owner: RuleId): RawItem {
		switch (node.tag) {
			case "Tok":
				return { tag: "Tok", kind: resolveTokKind(node.kind, owner), mapFn: null }
			case "Ref": {
				if (node.grammar !== def.id) {
					problems.push({ _tag: "ForeignRule", from: ownerNameOf(owner), name: node.rule })
					hasFatalRefErrors = true
					return { tag: "Ref", rule: 0, refOpts: node.refOpts }
				}
				const target = userRuleIds.get(node.rule)
				if (target === undefined) {
					problems.push({ _tag: "UndefinedRule", from: ownerNameOf(owner), name: node.rule })
					hasFatalRefErrors = true
					return { tag: "Ref", rule: 0, refOpts: node.refOpts }
				}
				return { tag: "Ref", rule: target, refOpts: node.refOpts }
			}
			default: {
				let ownerMap = hiddenMemo.get(owner)
				if (ownerMap === undefined) {
					ownerMap = new Map()
					hiddenMemo.set(owner, ownerMap)
				}
				const cached = ownerMap.get(node)
				if (cached !== undefined) {
					return { tag: "Ref", rule: cached, refOpts: null }
				}

				if (node.tag === "Label") {
					if (node.name.length === 0) {
						problems.push({ _tag: "EmptyLabel", rule: ownerNameOf(owner) })
					}
					const h = allocHiddenRule(owner, node, { label: node.name })
					ownerMap.set(node, h)
					const specs = lowerBranches(node.inner, owner)
					for (let i = 0; i < specs.length; i++) {
						const spec = specs[i]
						if (spec !== undefined) addBranch(h, spec, i, i, null, null)
					}
					return { tag: "Ref", rule: h, refOpts: null }
				}

				if (node.tag === "Hide") {
					const h = allocHiddenRule(owner, node, { hidden: true })
					ownerMap.set(node, h)
					const specs = lowerBranches(node.inner, owner)
					for (let i = 0; i < specs.length; i++) {
						const spec = specs[i]
						if (spec !== undefined) addBranch(h, spec, i, i, null, null)
					}
					return { tag: "Ref", rule: h, refOpts: null }
				}

				const h = allocHiddenRule(owner, node, {
					jsonSchema: node.tag === "Json" ? node.schema : null
				})
				ownerMap.set(node, h)
				const specs = lowerBranches(node, owner)
				for (let i = 0; i < specs.length; i++) {
					const spec = specs[i]
					if (spec !== undefined) addBranch(h, spec, i, i, null, null)
				}
				return { tag: "Ref", rule: h, refOpts: null }
			}
		}
	}

	function lowerBranches(node: PNode, owner: RuleId): LoweredBranchSpec[] {
		switch (node.tag) {
			case "Tok":
			case "Ref":
				return [{ items: [lowerItem(node, owner)], build: { tag: "Single" }, followForbid: 0n }]

			case "Succeed":
				return [{ items: [], build: { tag: "Const", value: node.value }, followForbid: 0n }]

			case "Seq": {
				const items: RawItem[] = []
				for (const part of node.parts) {
					items.push(lowerItem(part, owner))
				}
				return [{ items, build: { tag: "Tuple" }, followForbid: 0n }]
			}

			case "Alt": {
				const out: LoweredBranchSpec[] = []
				for (const opt of node.options) {
					for (const b of lowerBranches(opt, owner)) {
						out.push(b)
					}
				}
				return out
			}

			case "Map": {
				const innerSpecs = lowerBranches(node.inner, owner)
				return innerSpecs.map((spec) => ({
					items: spec.items,
					build: { tag: "Map", inner: spec.build, fn: node.fn },
					followForbid: spec.followForbid
				}))
			}

			case "Opt":
				return [
					{
						items: [lowerItem(node.inner, owner)],
						build: { tag: "Single" },
						followForbid: 0n
					},
					{
						items: [],
						build: { tag: "Const", value: null },
						followForbid: 0n
					}
				]

			case "Many": {
				const listRule = allocHiddenRule(owner, node)
				const item = lowerItem(node.inner, owner)
				addBranch(
					listRule,
					{ items: [item], build: { tag: "ListOne" }, followForbid: 0n },
					0,
					0,
					null,
					null
				)
				addBranch(
					listRule,
					{
						items: [{ tag: "Ref", rule: listRule, refOpts: null }, item],
						build: { tag: "ListSnoc" },
						followForbid: 0n
					},
					1,
					1,
					null,
					null
				)
				if (node.min === 1) {
					return [
						{
							items: [{ tag: "Ref", rule: listRule, refOpts: null }],
							build: { tag: "ListFinalize" },
							followForbid: 0n
						}
					]
				}
				return [
					{
						items: [{ tag: "Ref", rule: listRule, refOpts: null }],
						build: { tag: "ListFinalize" },
						followForbid: 0n
					},
					{
						items: [],
						build: { tag: "Const", value: EMPTY_ARRAY },
						followForbid: 0n
					}
				]
			}

			case "SepBy": {
				const listRule = allocHiddenRule(owner, node)
				const item = lowerItem(node.item, owner)
				const sep = lowerItem(node.sep, owner)
				addBranch(
					listRule,
					{ items: [item], build: { tag: "ListOne" }, followForbid: 0n },
					0,
					0,
					null,
					null
				)
				addBranch(
					listRule,
					{
						items: [{ tag: "Ref", rule: listRule, refOpts: null }, sep, item],
						build: { tag: "ListSnocSep" },
						followForbid: 0n
					},
					1,
					1,
					null,
					null
				)
				if (node.min === 1) {
					return [
						{
							items: [{ tag: "Ref", rule: listRule, refOpts: null }],
							build: { tag: "ListFinalize" },
							followForbid: 0n
						}
					]
				}
				return [
					{
						items: [{ tag: "Ref", rule: listRule, refOpts: null }],
						build: { tag: "ListFinalize" },
						followForbid: 0n
					},
					{
						items: [],
						build: { tag: "Const", value: EMPTY_ARRAY },
						followForbid: 0n
					}
				]
			}

			case "Label":
			case "Hide":
				// Keep Label/Hide rule boundary intact so `expected()` sees the label/hidden flag.
				return [
					{
						items: [lowerItem(node, owner)],
						build: { tag: "Single" },
						followForbid: 0n
					}
				]

			case "NotFollowedBy": {
				let mask = 0n
				for (const kind of node.kinds) {
					const kId = resolveTokKind(kind, owner)
					if (tokens.kindToId.has(kind)) {
						mask |= 1n << BigInt(kId)
					}
				}
				const innerSpecs = lowerBranches(node.inner, owner)
				return innerSpecs.map((spec) => ({
					items: spec.items,
					build: spec.build,
					followForbid: spec.followForbid | mask
				}))
			}

			case "Select": {
				const resolved = extractStaticTagBranches(node.tagNode, def, tokens, new Set())
				if (resolved !== null && resolved.length > 0) {
					let allKnown = true
					for (const entry of resolved) {
						if (!node.cases.has(entry.tagValue)) {
							allKnown = false
							break
						}
					}
					if (allKnown) {
						const out: LoweredBranchSpec[] = []
						for (const entry of resolved) {
							const caseNode = node.cases.get(entry.tagValue)
							if (caseNode === undefined) continue
							const tagBranches = lowerBranches(entry.parserNode, owner)
							const caseItem = lowerItem(caseNode, owner)
							for (const tb of tagBranches) {
								out.push({
									items: [...tb.items, caseItem],
									build: { tag: "SelectLast" },
									followForbid: tb.followForbid
								})
							}
						}
						return out
					}
				}
				// General fallback: lower tag item paired with each case branch
				const tagItem = lowerItem(node.tagNode, owner)
				const out: LoweredBranchSpec[] = []
				for (const [, caseNode] of node.cases) {
					const caseItem = lowerItem(caseNode, owner)
					out.push({
						items: [tagItem, caseItem],
						build: { tag: "SelectLast" },
						followForbid: 0n
					})
				}
				return out
			}

			case "Json":
				return lowerJsonBranches(node.schema, owner)

			default:
				return assertNever(node)
		}
	}

	// 2. Lower every user rule body
	for (const name of def.ruleOrder) {
		const ruleId = userRuleIds.get(name)
		const body = def.rules.get(name)
		if (ruleId === undefined || body === undefined) continue

		switch (body.tag) {
			case "Plain": {
				const specs = lowerBranches(body.node, ruleId)
				for (let i = 0; i < specs.length; i++) {
					const spec = specs[i]
					if (spec !== undefined) {
						addBranch(ruleId, spec, i, i, null, null)
					}
				}
				break
			}
			case "Branches": {
				let branchIdx = 0
				for (let srcIdx = 0; srcIdx < body.branches.length; srcIdx++) {
					const bn = body.branches[srcIdx]
					if (bn === undefined) continue
					const specs = lowerBranches(bn.node, ruleId)
					for (const spec of specs) {
						addBranch(ruleId, spec, branchIdx, srcIdx, bn.prec, bn.branchTag)
						branchIdx++
					}
				}
				break
			}
			default:
				assertNever(body)
		}
	}

	const rawRules: RawRule[] = rules.map((r) => ({
		id: r.id,
		name: r.name,
		owner: r.owner,
		isUser: r.isUser,
		label: r.label,
		hidden: r.hidden,
		resolver: r.resolver ?? null,
		branches: r.branches,
		sourceNode: r.sourceNode,
		jsonSchema: r.jsonSchema
	}))

	return {
		ir: {
			tokens,
			rules: rawRules,
			branches,
			userRuleIds,
			userRuleNames,
			sourceRules: def.rules,
			jsonRootSchemas
		},
		problems,
		hasFatalRefErrors
	}
}
