import type { CompiledIR, BranchId, KindId, RuleId, SlotId } from "../compile/ir.ts"
import type { ParseError, Token } from "../errors.ts"
import { Int3Set } from "../internal/smi-set.ts"
import type { TokenLog } from "../token-log.ts"

export const MAX_NODE_ID = 0x7fffffff

export interface GssNode {
	readonly id: number
	readonly rule: RuleId
	readonly state: number
	readonly startPos: number
	/** Appended only during step `startPos` (column immutability invariant). */
	readonly edges: GssEdge[]
}

export interface GssEdge {
	readonly nextSlot: SlotId
	readonly left: Forest | null
	readonly parent: GssNode
	/** Assigned only at the end of the edge's creation step (`finalizeLeo`). */
	leo: LeoLink | null
}

export interface LeoLink {
	readonly target: GssNode
	/** Null in recognize mode (`buildForest === false`). */
	readonly chain: LeoFrame | null
	/** O(1) accumulated minimum suffix repair cost along the compressed chain. */
	readonly minSuffixCost: number
}

export interface LeoFrame {
	readonly branch: BranchId
	readonly left: Forest | null
	readonly gss: GssNode
	/** Outward toward `target`; the last frame completes `target`. */
	readonly next: LeoFrame | null
}

export type Forest = LeafNode | InterNode | NontermNode

export interface LeafNode {
	readonly tag: "Leaf"
	readonly id: number
	readonly pos: number
	readonly token: Token<string>
}

export interface Packed {
	readonly tag: "Packed"
	readonly branch: BranchId
	readonly left: Forest | null
	readonly right: Forest | null
}

export interface LeoPacked {
	readonly tag: "LeoPacked"
	readonly chain: LeoFrame
	readonly tail: NontermNode
}

export type NontermAlt = Packed | LeoPacked

/** Partial derivation: items `[0, dot)` of a branch started by `gss`. Interned by `(slot, gss)` per step. */
export interface InterNode {
	readonly tag: "Inter"
	readonly id: number
	readonly slot: SlotId
	readonly gss: GssNode
	readonly endPos: number
	branch0: BranchId
	left0: Forest | null
	right0: Forest | null
	extraAlts: Packed[] | null
}

/** Completed derivation of `gss.rule` over `[gss.startPos, endPos)`. Interned by `gss` per step. */
export interface NontermNode {
	readonly tag: "Nonterm"
	readonly id: number
	readonly gss: GssNode
	readonly endPos: number
	firstAlt: NontermAlt | null
	extraAlts: NontermAlt[] | null
}

export interface FrontierItem {
	readonly slot: SlotId
	readonly left: Forest | null
	readonly gss: GssNode
}

export interface Session {
	readonly ir: CompiledIR
	readonly entry: string
	readonly entryRule: RuleId
	readonly buildForest: boolean
	root: GssNode | null
	nextGssId: number
	nextNodeId: number
	capacityExceeded: boolean
	/** Transient per-step descriptor deduplication set; cleared at the start of every step. */
	readonly seen: Int3Set
}

export interface LiveStateImpl {
	readonly tag: "Live"
	readonly session: Session
	readonly pos: number
	/** Null in recognize mode so recognition never pins the input ArrayBuffer. */
	readonly tokens: TokenLog<Token<string>> | null
	readonly frontier: ReadonlyMap<KindId, readonly FrontierItem[]>
	readonly accept: NontermNode | null
}

export interface DeadStateImpl {
	readonly tag: "Dead"
	readonly session: Session
	readonly pos: number
	readonly failure: ParseError<string>
}

export type StateImpl = LiveStateImpl | DeadStateImpl

export function createSession(ir: CompiledIR, entry: string, buildForest: boolean): Session {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}
	return {
		ir,
		entry,
		entryRule,
		buildForest,
		root: null,
		nextGssId: 0,
		nextNodeId: 0,
		capacityExceeded: false,
		seen: new Int3Set(64)
	}
}

export function startPosOfForest(node: Forest): number {
	switch (node.tag) {
		case "Leaf":
			return node.pos
		case "Inter":
			return node.gss.startPos
		case "Nonterm":
			return node.gss.startPos
	}
}

export function endPosOfForest(node: Forest): number {
	switch (node.tag) {
		case "Leaf":
			return node.pos + 1
		case "Inter":
			return node.endPos
		case "Nonterm":
			return node.endPos
	}
}

export function getInterAltCount(node: InterNode): number {
	return 1 + (node.extraAlts !== null ? node.extraAlts.length : 0)
}

export function getNontermAltCount(node: NontermNode): number {
	if (node.firstAlt === null) return 0
	return 1 + (node.extraAlts !== null ? node.extraAlts.length : 0)
}

// ---- Internal state registry for `recover/` and diagnostics (zero public API leakage) ----

const internalStates = new WeakMap<object, StateImpl>()
const lazyStateResolvers = new WeakMap<object, () => StateImpl>()

export function registerInternalState(stateObj: object, impl: StateImpl): void {
	internalStates.set(stateObj, impl)
}

export function registerLazyInternalState(stateObj: object, resolver: () => StateImpl): void {
	lazyStateResolvers.set(stateObj, resolver)
}

export function getInternalState(stateObj: object): StateImpl | null {
	const direct = internalStates.get(stateObj)
	if (direct !== undefined) return direct
	const resolver = lazyStateResolvers.get(stateObj)
	if (resolver !== undefined) {
		const materialized = resolver()
		internalStates.set(stateObj, materialized)
		return materialized
	}
	return null
}
