import { assertNever, type GrammarWarning } from "../errors.ts"
import type { ErasedDiagnoseHook } from "../grammar.ts"
import type { ErasedMapFn, ErasedResolver } from "../internal/erased.ts"
import type { TokenSetInternal } from "../lex/types.ts"
import type { BodyNode, JsonSchemaNode, PNode, PrecAnnotation, RefOptions } from "../parser.ts"
import type { Span } from "../span.ts"

export type RuleId = number
export type BranchId = number
export type SlotId = number
export type KindId = number
export type StateId = number
export type RuleStateId = number

export type ExecutionTier = "LL1_CLEAN" | "PRATT_CLEAN" | "GENERAL"
export type DeterministicCertificate = "LL1" | "LL1_PRATT" | "SLR1" | "LR1"
export type BranchShape = "closed" | "prefix" | "postfix" | "infix"

export interface CompileOptions {
	/** Most candidates a resolver may receive. Default 64. */
	readonly maxCandidates?: number
	/** Disable Tier 1 LL(1)/Pratt fast path (for testing/benchmarking). Default true. */
	readonly enableFastPath?: boolean
}

export type Item =
	| { readonly tag: "Tok"; readonly kind: KindId; readonly mapFn: ErasedMapFn | null }
	| { readonly tag: "Ref"; readonly rule: RuleId; readonly site: number }

export type SpliceEntry = number | { readonly constValue: unknown }

export type Build =
	| { readonly tag: "Single" }
	| { readonly tag: "Tuple" }
	| { readonly tag: "Const"; readonly value: unknown }
	| {
			readonly tag: "Splice"
			readonly template: readonly SpliceEntry[]
			readonly inner: Build
	  }
	| { readonly tag: "ListOne" }
	| { readonly tag: "ListSnoc" }
	| { readonly tag: "ListSnocSep" }
	| { readonly tag: "ListFinalize" }
	| { readonly tag: "Map"; readonly inner: Build; readonly fn: ErasedMapFn }
	| {
			readonly tag: "Inline"
			readonly outer: Build
			readonly slotIndex: number
			readonly inner: Build
			readonly innerArity: number
	  }
	| { readonly tag: "FactorTail"; readonly build: Build }
	| { readonly tag: "ApplyFactor" }
	| { readonly tag: "SelectLast" }

export interface RuleIR {
	readonly id: RuleId
	readonly name: string
	readonly owner: RuleId
	readonly isUser: boolean
	readonly label: string | null
	readonly hidden: boolean
	readonly resolver: ErasedResolver | null
	readonly branches: readonly BranchId[]
	readonly sourceNode: PNode | BodyNode
	readonly jsonSchema: JsonSchemaNode | null
}

export interface BranchIR {
	readonly id: BranchId
	readonly rule: RuleId
	/** Canonical declaration index within its rule. */
	readonly index: number
	readonly items: readonly Item[]
	readonly build: Build
	readonly prec: PrecAnnotation | null
	readonly branchTag: string | null
	/** Bitmask of forbidden next tokens from `notFollowedBy`, or 0n. */
	readonly followForbid: bigint
	readonly firstSlot: SlotId
}

export interface PrecStateData {
	readonly lMask: bigint
	readonly rMask: bigint
	readonly noPrefixMask: bigint
	readonly noPostfixMask: bigint
	readonly forbidTopMask: bigint
	readonly deepLeftTagMask: bigint
	readonly deepRightTagMask: bigint
}

export interface BranchPrecMeta {
	readonly shape: BranchShape
	readonly lGroupBit: bigint
	readonly rGroupBit: bigint
	readonly leftSite: number
	readonly rightSite: number
}

export interface RulePrecMeta {
	readonly isOperator: boolean
	readonly isCliqueMember: boolean
	readonly cliqueSize: number
	readonly hasAsymmetric: boolean
	readonly hasAmbiguousIncomparable: boolean
	readonly hasForbidTags: boolean
	readonly states: readonly PrecStateData[]
	readonly branchMeta: ReadonlyMap<BranchId, BranchPrecMeta>
}

export interface RepairTables {
	readonly insertCost: Int32Array
	readonly deleteCost: Int32Array
	readonly avoidInsert: Uint8Array
	/** Indexed by `rsId = ruleStateOffset[rule] + localState`. */
	readonly minRuleCost: Int32Array
	/** Indexed by `rsId`. */
	readonly minRuleBranch: Int32Array
	/** Indexed by `slotStateId = slotStateOffset[slot] + localState`. */
	readonly minSuffixCost: Int32Array
	/** Indexed by `(slotStateOffset[slot] + localState) * numKinds + kind`, saturated at 255. */
	readonly minDistToShift: Uint8Array
}

export interface Ll1ListSpec {
	readonly ruleState: RuleStateId
	readonly baseBranch: BranchId
	readonly stepBranch: BranchId
	/** Bitset (length `bitsetWords`) of tokens that continue the list loop. */
	readonly contFirst: Uint32Array
}

export interface PrattTable {
	readonly rule: RuleId
	readonly stateCount: number
	readonly numKinds: number
	/** `nudTable[state * numKinds + kind]` = BranchId or -1. */
	readonly nudTable: Int32Array
	/** `ledTable[state * numKinds + kind]` = BranchId or -1. */
	readonly ledTable: Int32Array
	readonly branchLeftSite: ReadonlyMap<BranchId, number>
	readonly branchRightSite: ReadonlyMap<BranchId, number>
	readonly branchShape: ReadonlyMap<BranchId, BranchShape>
	readonly branchLeftBit: ReadonlyMap<BranchId, bigint>
	readonly branchRightBit: ReadonlyMap<BranchId, bigint>
	readonly stateRMask: readonly bigint[]
	readonly stateNoPostfixMask: readonly bigint[]
}

export interface FastTables {
	readonly bitsetWords: number
	/** Packed bitsets of `FIRST(rsId)` over `0 .. numKinds - 1`, stride `bitsetWords`. */
	readonly firstRule: Uint32Array
	/** Packed bitsets of `FOLLOW(rsId)` over `0 .. numKinds` (bit `numKinds` = EOF), stride `bitsetWords`. */
	readonly followRule: Uint32Array
	/** Packed bitsets of `LAST(rsId)` over `0 .. numKinds - 1`, stride `bitsetWords`. */
	readonly lastRule: Uint32Array
	/** CSR offsets for `predictBranches(rsId, la)`: index `(rsId * (numKinds + 1) + la)`. */
	readonly predictOffset: Int32Array
	/** CSR branch IDs for `predictBranches`. */
	readonly predictData: Int32Array
	/** Execution tier per `rsId`. */
	readonly rsTier: readonly ExecutionTier[]
	/** Execution tier per user rule name. */
	readonly entryTier: ReadonlyMap<string, ExecutionTier>
	/** `ll1Table[rsId * (numKinds + 1) + la]` = BranchId or -1. */
	readonly ll1Table: Int32Array
	/** Deterministic left-recursive list rules (`Many`/`SepBy`) executed iteratively in Tier 1. */
	readonly ll1Lists: ReadonlyMap<RuleStateId, Ll1ListSpec>
	/** Deterministic operator rules executed by Tier 1 Pratt loop. */
	readonly prattTables: ReadonlyMap<RuleId, PrattTable>
	/** 1 if token kind can participate in a Schrödinger `overlap: true` co-acceptance. */
	readonly isSchrodingerKind: Uint8Array
}

export interface CompiledIR {
	readonly tokens: TokenSetInternal
	readonly numKinds: number
	readonly eofKind: number
	readonly rules: readonly RuleIR[]
	readonly branches: readonly BranchIR[]
	readonly userRuleIds: ReadonlyMap<string, RuleId>
	readonly userRuleNames: readonly string[]
	readonly sourceRules: ReadonlyMap<string, BodyNode>
	readonly jsonRootSchemas: ReadonlyMap<string, JsonSchemaNode>

	// Flat slot tables (indexed by SlotId)
	readonly slotCount: number
	readonly slotBranch: Int32Array
	readonly slotRule: Int32Array
	readonly slotDot: Int32Array
	/** `kind >= 0` for Tok, `-2 - rule` for Ref, `-1` for End. */
	readonly slotItem: Int32Array
	/** Transition site index `>= 0`, or `-1`. */
	readonly slotSite: Int32Array
	readonly slotMapFn: readonly (ErasedMapFn | null)[]
	readonly isEnd: Uint8Array

	// Finite-state tables (precedence + indexed forbid + specialized notFollowedBy)
	readonly ruleStateCount: Int32Array
	readonly ruleStateOffset: Int32Array
	readonly totalRuleStates: number
	readonly rsRule: Int32Array
	readonly rsLocalState: Int32Array
	readonly rsLabel: readonly string[]
	readonly slotStateOffset: Int32Array
	readonly totalSlotStates: number
	readonly transitions: readonly Int32Array[]
	readonly admitted: readonly (readonly BranchId[])[]
	readonly rulePrecMeta: ReadonlyMap<RuleId, RulePrecMeta>

	// Static analysis results
	readonly nullable: Uint8Array
	readonly leoAllowed: Uint8Array

	// Repair & fast-path tables
	readonly repair: RepairTables
	readonly fast: FastTables

	// Metadata & hooks
	readonly warnings: readonly GrammarWarning[]
	readonly maxCandidates: number
	readonly enableFastPath: boolean
	readonly diagnoseHooks: readonly ErasedDiagnoseHook[]
}

// ---- Intermediate raw IR structures used between lower -> optimize -> precedence -> follow-state ----

export type RawItem =
	| { readonly tag: "Tok"; readonly kind: KindId; readonly mapFn: ErasedMapFn | null }
	| { readonly tag: "Ref"; readonly rule: RuleId; readonly refOpts: RefOptions | null }

export interface RawBranch {
	readonly id: BranchId
	readonly rule: RuleId
	readonly index: number
	readonly sourceBranchIndex: number
	readonly items: readonly RawItem[]
	readonly build: Build
	readonly prec: PrecAnnotation | null
	readonly branchTag: string | null
	readonly followForbid: bigint
}

export interface RawRule {
	readonly id: RuleId
	readonly name: string
	readonly owner: RuleId
	readonly isUser: boolean
	readonly label: string | null
	readonly hidden: boolean
	readonly resolver: ErasedResolver | null
	readonly branches: readonly BranchId[]
	readonly sourceNode: PNode | BodyNode
	readonly jsonSchema: JsonSchemaNode | null
}

export interface RawIR {
	readonly tokens: TokenSetInternal
	readonly rules: readonly RawRule[]
	readonly branches: readonly RawBranch[]
	readonly userRuleIds: ReadonlyMap<string, RuleId>
	readonly userRuleNames: readonly string[]
	readonly sourceRules: ReadonlyMap<string, BodyNode>
	readonly jsonRootSchemas: ReadonlyMap<string, JsonSchemaNode>
}

// ---- Single-source-of-truth Build evaluator ----

class SnocNode {
	readonly head: unknown
	readonly tail: SnocNode | null

	constructor(head: unknown, tail: SnocNode | null) {
		this.head = head
		this.tail = tail
	}
}

class FactorTailCarrier {
	readonly build: Build
	readonly values: readonly unknown[]

	constructor(build: Build, values: readonly unknown[]) {
		this.build = build
		this.values = values
	}
}

export function evalBuild(build: Build, values: readonly unknown[], span: Span): unknown {
	switch (build.tag) {
		case "Single":
			return values[0]
		case "Tuple":
			return [...values]
		case "Const":
			return build.value
		case "Splice": {
			const expanded: unknown[] = Array.from({ length: build.template.length })
			for (let i = 0; i < build.template.length; i++) {
				const entry = build.template[i]
				if (entry === undefined) continue
				expanded[i] = typeof entry === "number" ? values[entry] : entry.constValue
			}
			return evalBuild(build.inner, expanded, span)
		}
		case "ListOne":
			return new SnocNode(values[0], null)
		case "ListSnoc": {
			const prev = values[0]
			return new SnocNode(values[1], prev instanceof SnocNode ? prev : null)
		}
		case "ListSnocSep": {
			const prev = values[0]
			return new SnocNode(values[2], prev instanceof SnocNode ? prev : null)
		}
		case "ListFinalize": {
			const list = values[0]
			if (!(list instanceof SnocNode)) return []
			let count = 0
			let cur: SnocNode | null = list
			while (cur !== null) {
				count++
				cur = cur.tail
			}
			const out: unknown[] = Array.from({ length: count })
			cur = list
			for (let i = count - 1; i >= 0 && cur !== null; i--) {
				out[i] = cur.head
				cur = cur.tail
			}
			return out
		}
		case "Map": {
			const innerVal = evalBuild(build.inner, values, span)
			return build.fn(innerVal, span)
		}
		case "Inline": {
			const innerSlice = values.slice(build.slotIndex, build.slotIndex + build.innerArity)
			const innerVal = evalBuild(build.inner, innerSlice, span)
			const outerValues: unknown[] = []
			for (let i = 0; i < build.slotIndex; i++) {
				outerValues.push(values[i])
			}
			outerValues.push(innerVal)
			for (let i = build.slotIndex + build.innerArity; i < values.length; i++) {
				outerValues.push(values[i])
			}
			return evalBuild(build.outer, outerValues, span)
		}
		case "FactorTail":
			return new FactorTailCarrier(build.build, [...values])
		case "ApplyFactor": {
			const carrier = values[1]
			if (!(carrier instanceof FactorTailCarrier)) {
				throw new Error("Internal error: ApplyFactor received invalid FactorTail carrier")
			}
			const fullValues: unknown[] = [values[0], ...carrier.values]
			return evalBuild(carrier.build, fullValues, span)
		}
		case "SelectLast":
			return values[values.length - 1]
		default:
			return assertNever(build)
	}
}

/** Returns true if evaluating `build` invokes any `Map` callback (which reads `span`). */
export function buildUsesSpan(build: Build): boolean {
	switch (build.tag) {
		case "Map":
			return true
		case "Splice":
			return buildUsesSpan(build.inner)
		case "Inline":
			return buildUsesSpan(build.outer) || buildUsesSpan(build.inner)
		case "FactorTail":
			return buildUsesSpan(build.build)
		case "Single":
		case "Tuple":
		case "Const":
		case "ListOne":
		case "ListSnoc":
		case "ListSnocSep":
		case "ListFinalize":
		case "ApplyFactor":
		case "SelectLast":
			return false
		default:
			return assertNever(build)
	}
}

// ---- Bitset helpers shared across analyze / certify / repair ----

export function bitsetHas(buf: Uint32Array, offset: number, bit: number): boolean {
	const word = buf[offset + (bit >>> 5)]
	return word !== undefined && (word & (1 << (bit & 31))) !== 0
}

export function bitsetAdd(buf: Uint32Array, offset: number, bit: number): boolean {
	const idx = offset + (bit >>> 5)
	const mask = 1 << (bit & 31)
	const prev = buf[idx] ?? 0
	if ((prev & mask) !== 0) return false
	buf[idx] = prev | mask
	return true
}

export function bitsetUnionInto(
	dst: Uint32Array,
	dstOffset: number,
	src: Uint32Array,
	srcOffset: number,
	words: number
): boolean {
	let changed = false
	for (let w = 0; w < words; w++) {
		const prev = dst[dstOffset + w] ?? 0
		const next = (prev | (src[srcOffset + w] ?? 0)) >>> 0
		if (next !== prev) {
			dst[dstOffset + w] = next
			changed = true
		}
	}
	return changed
}

export function bitsetIntersects(
	a: Uint32Array,
	aOffset: number,
	b: Uint32Array,
	bOffset: number,
	words: number
): boolean {
	for (let w = 0; w < words; w++) {
		if (((a[aOffset + w] ?? 0) & (b[bOffset + w] ?? 0)) !== 0) return true
	}
	return false
}
