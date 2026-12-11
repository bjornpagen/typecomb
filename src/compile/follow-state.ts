import type { GrammarProblem } from "../errors.ts"
import type { ErasedMapFn } from "../internal/erased.ts"
import type { TokenSetInternal } from "../lex/types.ts"
import type {
	BranchId,
	BranchIR,
	Item,
	RawBranch,
	RawIR,
	RuleId,
	RuleIR,
	RulePrecMeta
} from "./ir.ts"
import type { PrecedenceResult } from "./precedence.ts"

const MAX_STATES = 65_535
const MAX_SLOTS = 1 << 20

export interface SpecializedIR {
	readonly problems: readonly GrammarProblem[]
	readonly rules: readonly RuleIR[]
	readonly branches: readonly BranchIR[]
	readonly userRuleIds: ReadonlyMap<string, RuleId>
	readonly userRuleNames: readonly string[]
	readonly slotCount: number
	readonly slotBranch: Int32Array
	readonly slotRule: Int32Array
	readonly slotDot: Int32Array
	readonly slotItem: Int32Array
	readonly slotSite: Int32Array
	readonly slotMapFn: readonly (ErasedMapFn | null)[]
	readonly isEnd: Uint8Array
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
}

function packSlots(
	rules: readonly RuleIR[],
	branches: readonly BranchIR[],
	ruleStateCount: Int32Array
): {
	readonly slotCount: number
	readonly slotBranch: Int32Array
	readonly slotRule: Int32Array
	readonly slotDot: Int32Array
	readonly slotItem: Int32Array
	readonly slotSite: Int32Array
	readonly slotMapFn: readonly (ErasedMapFn | null)[]
	readonly isEnd: Uint8Array
	readonly slotStateOffset: Int32Array
	readonly totalSlotStates: number
	readonly packedBranches: readonly BranchIR[]
} {
	let slotCount = 0
	for (const b of branches) {
		slotCount += b.items.length + 1
	}

	const slotBranch = new Int32Array(slotCount)
	const slotRule = new Int32Array(slotCount)
	const slotDot = new Int32Array(slotCount)
	const slotItem = new Int32Array(slotCount)
	const slotSite = new Int32Array(slotCount).fill(-1)
	const slotMapFn: (ErasedMapFn | null)[] = Array.from({ length: slotCount }, () => null)
	const isEnd = new Uint8Array(slotCount)
	const slotStateOffset = new Int32Array(slotCount)
	const packedBranches: BranchIR[] = []

	let curSlot = 0
	let curSlotState = 0
	for (let bid = 0; bid < branches.length; bid++) {
		const b = branches[bid]
		if (b === undefined) continue
		const firstSlot = curSlot
		const stateCount = ruleStateCount[b.rule] ?? 1
		packedBranches.push({ ...b, firstSlot })
		for (let dot = 0; dot <= b.items.length; dot++) {
			slotBranch[curSlot] = bid
			slotRule[curSlot] = b.rule
			slotDot[curSlot] = dot
			slotStateOffset[curSlot] = curSlotState
			curSlotState += stateCount
			if (dot === b.items.length) {
				slotItem[curSlot] = -1
				slotSite[curSlot] = -1
				slotMapFn[curSlot] = null
				isEnd[curSlot] = 1
			} else {
				const item = b.items[dot]
				if (item === undefined) {
					slotItem[curSlot] = -1
					isEnd[curSlot] = 1
				} else if (item.tag === "Tok") {
					slotItem[curSlot] = item.kind
					slotSite[curSlot] = -1
					slotMapFn[curSlot] = item.mapFn
					isEnd[curSlot] = 0
				} else {
					slotItem[curSlot] = -2 - item.rule
					slotSite[curSlot] = item.site
					slotMapFn[curSlot] = null
					isEnd[curSlot] = 0
				}
			}
			curSlot++
		}
	}

	// Keep unused parameter reference clean
	void rules

	return {
		slotCount,
		slotBranch,
		slotRule,
		slotDot,
		slotItem,
		slotSite,
		slotMapFn,
		isEnd,
		slotStateOffset,
		totalSlotStates: curSlotState,
		packedBranches
	}
}

function formatMaskLabel(mask: bigint, tokens: TokenSetInternal): string {
	const names: string[] = []
	for (let k = 0; k < tokens.parseTokens.length; k++) {
		if ((mask & (1n << BigInt(k))) !== 0n) {
			names.push(tokens.parseTokens[k]?.name ?? String(k))
		}
	}
	return names.join("_")
}

interface FollowQuery {
	readonly key: string
	readonly origRule: RuleId
	readonly origPrecState: number
	readonly forbidFirst: bigint
	readonly endForbids: Set<bigint>
	readonly waiters: {
		readonly parentQ: FollowQuery
		readonly branchId: BranchId
		readonly dot: number
		readonly curForbid: bigint
	}[]
}

interface BranchStepGraph {
	readonly branch: RawBranch
	readonly visited: Set<string>
	/** Map from `${dot}:${cfHex}` -> array of outgoing transitions */
	readonly edges: Map<
		string,
		{
			readonly kind: "Tok" | "Unaffected" | "Spec"
			readonly nextDot: number
			readonly nextCf: bigint
			readonly childRule: RuleId
			readonly childPrec: number
			readonly childQ: FollowQuery | null
			readonly childEndForbid: bigint
		}[]
	>
	readonly terminalCfs: Set<bigint>
}

function stepKey(dot: number, cf: bigint): string {
	return `${dot}:${cf.toString(16)}`
}

export function specializeFollowStates(rawIR: RawIR, prec: PrecedenceResult): SpecializedIR {
	// Fast path: check whether any branch has followForbid !== 0n
	let hasNotFollowedBy = false
	for (const b of rawIR.branches) {
		if (b.followForbid !== 0n) {
			hasNotFollowedBy = true
			break
		}
	}

	if (!hasNotFollowedBy) {
		const rules: RuleIR[] = rawIR.rules.map((r) => ({
			id: r.id,
			name: r.name,
			owner: r.owner,
			isUser: r.isUser,
			label: r.label,
			hidden: r.hidden,
			resolver: r.resolver,
			branches: r.branches,
			sourceNode: r.sourceNode,
			jsonSchema: r.jsonSchema
		}))
		const branches: BranchIR[] = rawIR.branches.map((b) => {
			const sites = prec.itemSites[b.id]
			const items: Item[] = b.items.map((item, idx) =>
				item.tag === "Tok"
					? { tag: "Tok", kind: item.kind, mapFn: item.mapFn }
					: { tag: "Ref", rule: item.rule, site: sites?.[idx] ?? -1 }
			)
			return {
				id: b.id,
				rule: b.rule,
				index: b.index,
				items,
				build: b.build,
				prec: b.prec,
				branchTag: b.branchTag,
				followForbid: b.followForbid,
				firstSlot: 0
			}
		})
		const packed = packSlots(rules, branches, prec.ruleStateCount)
		return {
			problems: [],
			rules,
			branches: packed.packedBranches,
			userRuleIds: rawIR.userRuleIds,
			userRuleNames: rawIR.userRuleNames,
			slotCount: packed.slotCount,
			slotBranch: packed.slotBranch,
			slotRule: packed.slotRule,
			slotDot: packed.slotDot,
			slotItem: packed.slotItem,
			slotSite: packed.slotSite,
			slotMapFn: packed.slotMapFn,
			isEnd: packed.isEnd,
			ruleStateCount: prec.ruleStateCount,
			ruleStateOffset: prec.ruleStateOffset,
			totalRuleStates: prec.totalRuleStates,
			rsRule: prec.rsRule,
			rsLocalState: prec.rsLocalState,
			rsLabel: prec.rsLabel,
			slotStateOffset: packed.slotStateOffset,
			totalSlotStates: packed.totalSlotStates,
			transitions: prec.transitions,
			admitted: prec.admitted,
			rulePrecMeta: prec.rulePrecMeta
		}
	}

	// ---- Specialized path (§6.4): fold (rule, precState, forbidFirst, endForbid) into pure CFG ----
	const problems: GrammarProblem[] = []
	const origRuleCount = rawIR.rules.length

	// 1. Compute reachesFollowForbid[origRule] (backward reachability)
	const reachesFollow = new Uint8Array(origRuleCount)
	const revCallers: RuleId[][] = Array.from({ length: origRuleCount }, () => [])
	const reachQueue: RuleId[] = []
	for (const b of rawIR.branches) {
		if (b.followForbid !== 0n && reachesFollow[b.rule] === 0) {
			reachesFollow[b.rule] = 1
			reachQueue.push(b.rule)
		}
		for (const item of b.items) {
			if (item.tag === "Ref") {
				revCallers[item.rule]?.push(b.rule)
			}
		}
	}
	let rqHead = 0
	while (rqHead < reachQueue.length) {
		const r = reachQueue[rqHead++]
		if (r === undefined) continue
		for (const caller of revCallers[r] ?? []) {
			if (reachesFollow[caller] === 0) {
				reachesFollow[caller] = 1
				reachQueue.push(caller)
			}
		}
	}

	// 2. Over-approximated maybeNullable & possibleFirst per origRule (for sound forbidFirst normalization)
	const maybeNullable = new Uint8Array(origRuleCount)
	let nullChanged = true
	while (nullChanged) {
		nullChanged = false
		for (const b of rawIR.branches) {
			if (maybeNullable[b.rule] === 1) continue
			let allNull = true
			for (const item of b.items) {
				if (item.tag === "Tok" || maybeNullable[item.rule] === 0) {
					allNull = false
					break
				}
			}
			if (allNull) {
				maybeNullable[b.rule] = 1
				nullChanged = true
			}
		}
	}

	const possibleFirst: bigint[] = Array.from({ length: origRuleCount }, () => 0n)
	let firstChanged = true
	while (firstChanged) {
		firstChanged = false
		for (const b of rawIR.branches) {
			let mask = possibleFirst[b.rule] ?? 0n
			const before = mask
			for (const item of b.items) {
				if (item.tag === "Tok") {
					mask |= 1n << BigInt(item.kind)
					break
				}
				mask |= possibleFirst[item.rule] ?? 0n
				if (maybeNullable[item.rule] === 0) break
			}
			if (mask !== before) {
				possibleFirst[b.rule] = mask
				firstChanged = true
			}
		}
	}

	function effectiveForbidFirst(ruleId: RuleId, ff: bigint): bigint {
		if (ff === 0n) return 0n
		if (maybeNullable[ruleId] === 1) return ff
		return ff & (possibleFirst[ruleId] ?? 0n)
	}

	function childPrecStateOf(branchId: BranchId, itemIdx: number, callerPrecState: number): number {
		const site = prec.itemSites[branchId]?.[itemIdx] ?? -1
		if (site < 0) return 0
		return prec.transitions[site]?.[callerPrecState] ?? 0
	}

	// 3. Top-down query demand + bottom-up endForbid synthesis fixpoint
	const queries = new Map<string, FollowQuery>()
	const branchGraphs = new Map<string, Map<BranchId, BranchStepGraph>>()
	const workQueue: {
		readonly query: FollowQuery
		readonly branchId: BranchId
		readonly dot: number
		readonly cf: bigint
	}[] = []
	let stateOverflow = false
	let totalSpecStates = 0

	function getOrCreateBranchGraph(q: FollowQuery, branch: RawBranch): BranchStepGraph {
		let qMap = branchGraphs.get(q.key)
		if (qMap === undefined) {
			qMap = new Map()
			branchGraphs.set(q.key, qMap)
		}
		let g = qMap.get(branch.id)
		if (g === undefined) {
			g = {
				branch,
				visited: new Set(),
				edges: new Map(),
				terminalCfs: new Set()
			}
			qMap.set(branch.id, g)
		}
		return g
	}

	function pushStep(q: FollowQuery, branch: RawBranch, dot: number, cf: bigint): void {
		const g = getOrCreateBranchGraph(q, branch)
		const sk = stepKey(dot, cf)
		if (g.visited.has(sk)) return
		g.visited.add(sk)
		workQueue.push({ query: q, branchId: branch.id, dot, cf })
	}

	function demandQuery(origRule: RuleId, origPrecState: number, ff: bigint): FollowQuery {
		const key = `${origRule}:${origPrecState}:${ff.toString(16)}`
		const existing = queries.get(key)
		if (existing !== undefined) return existing
		const q: FollowQuery = {
			key,
			origRule,
			origPrecState,
			forbidFirst: ff,
			endForbids: new Set(),
			waiters: []
		}
		queries.set(key, q)
		if (queries.size > MAX_STATES) {
			stateOverflow = true
			return q
		}
		const origRsId = (prec.ruleStateOffset[origRule] ?? 0) + origPrecState
		const adm = prec.admitted[origRsId] ?? []
		for (const bid of adm) {
			const b = rawIR.branches[bid]
			if (b !== undefined) {
				pushStep(q, b, 0, ff)
			}
		}
		return q
	}

	function addEdge(
		g: BranchStepGraph,
		fromDot: number,
		fromCf: bigint,
		edge: {
			readonly kind: "Tok" | "Unaffected" | "Spec"
			readonly nextDot: number
			readonly nextCf: bigint
			readonly childRule: RuleId
			readonly childPrec: number
			readonly childQ: FollowQuery | null
			readonly childEndForbid: bigint
		}
	): void {
		const sk = stepKey(fromDot, fromCf)
		let list = g.edges.get(sk)
		if (list === undefined) {
			list = []
			g.edges.set(sk, list)
		}
		list.push(edge)
	}

	// Seed every affected user rule at (U, 0, 0n)
	for (const r of rawIR.rules) {
		if (r.isUser && reachesFollow[r.id] === 1) {
			demandQuery(r.id, 0, 0n)
		}
	}

	let wHead = 0
	while (wHead < workQueue.length && !stateOverflow) {
		const work = workQueue[wHead++]
		if (work === undefined) continue
		const { query: q, branchId, dot, cf } = work
		const b = rawIR.branches[branchId]
		if (b === undefined) continue
		const g = getOrCreateBranchGraph(q, b)

		if (dot === b.items.length) {
			g.terminalCfs.add(cf)
			const synthesized = cf | b.followForbid
			if (!q.endForbids.has(synthesized)) {
				q.endForbids.add(synthesized)
				totalSpecStates++
				if (totalSpecStates > MAX_STATES) {
					stateOverflow = true
					break
				}
				for (const waiter of q.waiters) {
					const parentBranch = rawIR.branches[waiter.branchId]
					if (parentBranch === undefined) continue
					const parentGraph = getOrCreateBranchGraph(waiter.parentQ, parentBranch)
					addEdge(parentGraph, waiter.dot, waiter.curForbid, {
						kind: "Spec",
						nextDot: waiter.dot + 1,
						nextCf: synthesized,
						childRule: q.origRule,
						childPrec: q.origPrecState,
						childQ: q,
						childEndForbid: synthesized
					})
					pushStep(waiter.parentQ, parentBranch, waiter.dot + 1, synthesized)
				}
			}
			continue
		}

		const item = b.items[dot]
		if (item === undefined) continue

		if (item.tag === "Tok") {
			if ((cf & (1n << BigInt(item.kind))) !== 0n) {
				// Pruned by follow restriction
				continue
			}
			addEdge(g, dot, cf, {
				kind: "Tok",
				nextDot: dot + 1,
				nextCf: 0n,
				childRule: -1,
				childPrec: 0,
				childQ: null,
				childEndForbid: 0n
			})
			pushStep(q, b, dot + 1, 0n)
		} else {
			const childPrec = childPrecStateOf(branchId, dot, q.origPrecState)
			const childEffFf = effectiveForbidFirst(item.rule, cf)
			if (reachesFollow[item.rule] === 0 && childEffFf === 0n) {
				addEdge(g, dot, cf, {
					kind: "Unaffected",
					nextDot: dot + 1,
					nextCf: 0n,
					childRule: item.rule,
					childPrec,
					childQ: null,
					childEndForbid: 0n
				})
				pushStep(q, b, dot + 1, 0n)
			} else {
				const childQ = demandQuery(item.rule, childPrec, childEffFf)
				childQ.waiters.push({ parentQ: q, branchId, dot, curForbid: cf })
				for (const e of childQ.endForbids) {
					addEdge(g, dot, cf, {
						kind: "Spec",
						nextDot: dot + 1,
						nextCf: e,
						childRule: item.rule,
						childPrec,
						childQ,
						childEndForbid: e
					})
					pushStep(q, b, dot + 1, e)
				}
			}
		}
	}

	if (stateOverflow) {
		problems.push({ _tag: "GrammarTooLarge", slots: 0, states: totalSpecStates })
		// Return minimal placeholder so caller reports GrammarTooLarge cleanly
		const fallbackRules: RuleIR[] = rawIR.rules.map((r) => ({
			id: r.id,
			name: r.name,
			owner: r.owner,
			isUser: r.isUser,
			label: r.label,
			hidden: r.hidden,
			resolver: r.resolver,
			branches: [],
			sourceNode: r.sourceNode,
			jsonSchema: r.jsonSchema
		}))
		const rc = new Int32Array(fallbackRules.length).fill(1)
		const ro = new Int32Array(fallbackRules.length)
		const rsr = new Int32Array(fallbackRules.length)
		const rsl = new Int32Array(fallbackRules.length)
		for (let i = 0; i < fallbackRules.length; i++) {
			ro[i] = i
			rsr[i] = i
		}
		return {
			problems,
			rules: fallbackRules,
			branches: [],
			userRuleIds: rawIR.userRuleIds,
			userRuleNames: rawIR.userRuleNames,
			slotCount: 0,
			slotBranch: new Int32Array(0),
			slotRule: new Int32Array(0),
			slotDot: new Int32Array(0),
			slotItem: new Int32Array(0),
			slotSite: new Int32Array(0),
			slotMapFn: [],
			isEnd: new Uint8Array(0),
			ruleStateCount: rc,
			ruleStateOffset: ro,
			totalRuleStates: fallbackRules.length,
			rsRule: rsr,
			rsLocalState: rsl,
			rsLabel: Array.from({ length: fallbackRules.length }, () => ""),
			slotStateOffset: new Int32Array(0),
			totalSlotStates: 0,
			transitions: [],
			admitted: Array.from({ length: fallbackRules.length }, () => []),
			rulePrecMeta: new Map()
		}
	}

	// 4. Materialize output rules (preserving user RuleIds 0 .. userCount - 1)
	const outRules: {
		id: RuleId
		name: string
		owner: RuleId
		isUser: boolean
		label: string | null
		hidden: boolean
		resolver: RuleIR["resolver"]
		branches: BranchId[]
		sourceNode: RuleIR["sourceNode"]
		jsonSchema: RuleIR["jsonSchema"]
		stateCount: number
		stateLabelPrefix: string
	}[] = []
	const outBranches: BranchIR[] = []
	const outTransitions: Int32Array[] = [...prec.transitions]
	const outTransDedup = new Map<string, number>()
	for (let i = 0; i < outTransitions.length; i++) {
		const t = outTransitions[i]
		if (t !== undefined) outTransDedup.set(t.join(","), i)
	}

	function internConstSite(targetState: number): number {
		if (targetState === 0) return -1
		const table = new Int32Array([targetState])
		const key = table.join(",")
		const existing = outTransDedup.get(key)
		if (existing !== undefined) return existing
		const site = outTransitions.length
		outTransitions.push(table)
		outTransDedup.set(key, site)
		return site
	}

	// Map original unaffected rules -> new RuleId
	const origToNewUnaffected = new Int32Array(origRuleCount).fill(-1)
	const outRulePrecMeta = new Map<RuleId, RulePrecMeta>()

	// 4a. Allocate user rules 0 .. userCount - 1 at exact original indices
	const userCount = rawIR.userRuleNames.length
	for (let uid = 0; uid < userCount; uid++) {
		const r = rawIR.rules[uid]
		if (r === undefined) continue
		const unaffected = reachesFollow[uid] === 0
		if (unaffected) origToNewUnaffected[uid] = uid
		outRules.push({
			id: uid,
			name: r.name,
			owner: uid,
			isUser: true,
			label: r.label,
			hidden: r.hidden,
			resolver: r.resolver,
			branches: [],
			sourceNode: r.sourceNode,
			jsonSchema: r.jsonSchema,
			stateCount: unaffected ? (prec.ruleStateCount[uid] ?? 1) : 1,
			stateLabelPrefix: ""
		})
	}

	// 4b. Allocate unaffected hidden rules
	for (let rid = userCount; rid < origRuleCount; rid++) {
		if (reachesFollow[rid] !== 0) continue
		const r = rawIR.rules[rid]
		if (r === undefined) continue
		const newId = outRules.length
		origToNewUnaffected[rid] = newId
		outRules.push({
			id: newId,
			name: r.name,
			owner: r.owner,
			isUser: false,
			label: r.label,
			hidden: r.hidden,
			resolver: r.resolver,
			branches: [],
			sourceNode: r.sourceNode,
			jsonSchema: r.jsonSchema,
			stateCount: prec.ruleStateCount[rid] ?? 1,
			stateLabelPrefix: ""
		})
	}

	// Copy branches of all unaffected rules (preserving their exact PrecStates and RulePrecMeta)
	const origBranchToNewBranch = new Map<BranchId, BranchId>()
	for (let rid = 0; rid < origRuleCount; rid++) {
		const newRid = origToNewUnaffected[rid]
		if (newRid === undefined || newRid < 0) continue
		const origRule = rawIR.rules[rid]
		const targetRule = outRules[newRid]
		if (origRule === undefined || targetRule === undefined) continue

		for (const oldBid of origRule.branches) {
			const b = rawIR.branches[oldBid]
			if (b === undefined) continue
			const sites = prec.itemSites[oldBid]
			const newItems: Item[] = b.items.map((item, idx) => {
				if (item.tag === "Tok") return { tag: "Tok", kind: item.kind, mapFn: item.mapFn }
				const mappedRule = origToNewUnaffected[item.rule]
				return {
					tag: "Ref",
					rule: mappedRule !== undefined && mappedRule >= 0 ? mappedRule : item.rule,
					site: sites?.[idx] ?? -1
				}
			})
			const newBid = outBranches.length
			origBranchToNewBranch.set(oldBid, newBid)
			outBranches.push({
				id: newBid,
				rule: newRid,
				index: b.index,
				items: newItems,
				build: b.build,
				prec: b.prec,
				branchTag: b.branchTag,
				followForbid: 0n,
				firstSlot: 0
			})
			targetRule.branches.push(newBid)
		}

		const oldPrecMeta = prec.rulePrecMeta.get(rid)
		if (oldPrecMeta !== undefined) {
			const newBranchMeta = new Map<
				BranchId,
				ReturnType<typeof oldPrecMeta.branchMeta.get> & object
			>()
			for (const [oldBid, meta] of oldPrecMeta.branchMeta) {
				const mappedBid = origBranchToNewBranch.get(oldBid)
				if (mappedBid !== undefined) {
					newBranchMeta.set(mappedBid, meta)
				}
			}
			outRulePrecMeta.set(newRid, {
				...oldPrecMeta,
				branchMeta: newBranchMeta
			})
		}
	}

	// 4c. Allocate specialized rules for every productive `(Q, endForbid)`
	const specRuleIds = new Map<string, RuleId>()
	function specKey(q: FollowQuery, ef: bigint): string {
		return `${q.key}=>${ef.toString(16)}`
	}

	function formatSpecLabel(q: FollowQuery, ef: bigint): string {
		const parts: string[] = []
		if (q.origPrecState > 0) parts.push(`s${q.origPrecState}`)
		if (q.forbidFirst !== 0n) parts.push(`ff=${formatMaskLabel(q.forbidFirst, rawIR.tokens)}`)
		if (ef !== 0n) parts.push(`ef=${formatMaskLabel(ef, rawIR.tokens)}`)
		return parts.join("_")
	}

	for (const q of queries.values()) {
		const origRule = rawIR.rules[q.origRule]
		if (origRule === undefined) continue
		const sortedEnds = [...q.endForbids].toSorted((a, b) => (a < b ? -1 : a > b ? 1 : 0))
		// If this is an affected user rule entry query (U, 0, 0n) with strictly 1 endForbid, reuse U directly!
		const reuseEntrySlot =
			origRule.isUser && q.origPrecState === 0 && q.forbidFirst === 0n && sortedEnds.length === 1
		for (const ef of sortedEnds) {
			const sk = specKey(q, ef)
			if (reuseEntrySlot) {
				specRuleIds.set(sk, origRule.id)
				const entryRule = outRules[origRule.id]
				if (entryRule !== undefined) {
					entryRule.stateLabelPrefix = formatSpecLabel(q, ef)
				}
			} else {
				const newId = outRules.length
				specRuleIds.set(sk, newId)
				outRules.push({
					id: newId,
					name: origRule.name,
					owner: origRule.owner,
					isUser: origRule.isUser,
					label: origRule.label,
					hidden: origRule.hidden,
					resolver: origRule.resolver,
					branches: [],
					sourceNode: origRule.sourceNode,
					jsonSchema: origRule.jsonSchema,
					stateCount: 1,
					stateLabelPrefix: formatSpecLabel(q, ef)
				})
			}
		}
	}

	// Memoized transparent union helper rules to prevent 2^k branch blowup across sequences
	const unionRuleMemo = new Map<string, RuleId>()
	let unionCounter = 0

	function getUnionRule(childQ: FollowQuery, aliveEs: readonly bigint[], owner: RuleId): RuleId {
		const sorted = [...aliveEs].toSorted((a, b) => (a < b ? -1 : a > b ? 1 : 0))
		const key = `${owner}|${childQ.key}|${sorted.map((e) => e.toString(16)).join(",")}`
		const existing = unionRuleMemo.get(key)
		if (existing !== undefined) return existing

		const origChild = rawIR.rules[childQ.origRule]
		const ownerName = rawIR.rules[owner]?.name ?? "rule"
		const newId = outRules.length
		unionRuleMemo.set(key, newId)
		const uBranches: BranchId[] = []
		outRules.push({
			id: newId,
			name: `${ownerName}#fu${unionCounter++}`,
			owner,
			isUser: false,
			label: null,
			hidden: false,
			resolver: null,
			branches: uBranches,
			sourceNode: origChild?.sourceNode ?? { tag: "Succeed", value: undefined },
			jsonSchema: null,
			stateCount: 1,
			stateLabelPrefix: ""
		})

		for (let i = 0; i < sorted.length; i++) {
			const ef = sorted[i]
			if (ef === undefined) continue
			const targetId = specRuleIds.get(specKey(childQ, ef))
			if (targetId === undefined) continue
			const bid = outBranches.length
			outBranches.push({
				id: bid,
				rule: newId,
				index: i,
				items: [{ tag: "Ref", rule: targetId, site: -1 }],
				build: { tag: "Single" },
				prec: null,
				branchTag: null,
				followForbid: 0n,
				firstSlot: 0
			})
			uBranches.push(bid)
		}
		return newId
	}

	// 4d. Materialize specialized branches for each `(Q, targetEndForbid)`
	function materializeSpecBranches(q: FollowQuery, targetEf: bigint, targetRuleId: RuleId): void {
		const targetRule = outRules[targetRuleId]
		if (targetRule === undefined) return
		const qMap = branchGraphs.get(q.key)
		if (qMap === undefined) return
		const origRsId = (prec.ruleStateOffset[q.origRule] ?? 0) + q.origPrecState
		const adm = prec.admitted[origRsId] ?? []

		for (const origBid of adm) {
			const g = qMap.get(origBid)
			if (g === undefined) continue
			const b = g.branch
			const len = b.items.length

			// Backward alive reachability for this targetEf
			const alive = new Set<string>()
			for (const cf of g.terminalCfs) {
				if ((cf | b.followForbid) === targetEf) {
					alive.add(stepKey(len, cf))
				}
			}
			for (let dot = len - 1; dot >= 0; dot--) {
				for (const [fromSk, edgeList] of g.edges) {
					if (!fromSk.startsWith(`${dot}:`)) continue
					for (const edge of edgeList) {
						if (alive.has(stepKey(edge.nextDot, edge.nextCf))) {
							alive.add(fromSk)
							break
						}
					}
				}
			}

			if (!alive.has(stepKey(0, q.forbidFirst))) continue

			// Emit specialized item sequences iteratively (explicit stack, no recursion)
			const emittedSequences: Item[][] = []
			const stack: { readonly dot: number; readonly cf: bigint; readonly acc: Item[] }[] = [
				{ dot: 0, cf: q.forbidFirst, acc: [] }
			]
			while (stack.length > 0) {
				const frame = stack.pop()
				if (frame === undefined) continue
				if (frame.dot === len) {
					emittedSequences.push(frame.acc)
					continue
				}
				const edgeList = g.edges.get(stepKey(frame.dot, frame.cf))
				if (edgeList === undefined) continue
				const aliveEdges = edgeList.filter((e) => alive.has(stepKey(e.nextDot, e.nextCf)))
				if (aliveEdges.length === 0) continue

				const rawItem = b.items[frame.dot]
				if (rawItem === undefined) continue

				if (rawItem.tag === "Tok") {
					stack.push({
						dot: frame.dot + 1,
						cf: 0n,
						acc: [...frame.acc, { tag: "Tok", kind: rawItem.kind, mapFn: rawItem.mapFn }]
					})
					continue
				}

				const firstEdge = aliveEdges[0]
				if (firstEdge === undefined) continue

				if (firstEdge.kind === "Unaffected") {
					const mappedRule = origToNewUnaffected[firstEdge.childRule]
					const site = internConstSite(firstEdge.childPrec)
					stack.push({
						dot: frame.dot + 1,
						cf: 0n,
						acc: [
							...frame.acc,
							{
								tag: "Ref",
								rule:
									mappedRule !== undefined && mappedRule >= 0 ? mappedRule : firstEdge.childRule,
								site
							}
						]
					})
					continue
				}

				// Specialized Ref: check whether multiple alive endForbids merge cleanly via a union rule
				const childQ = firstEdge.childQ
				if (childQ === null) continue

				// Deduplicate alive endForbids in sorted order
				const uniqueEnds = [...new Set(aliveEdges.map((e) => e.childEndForbid))].toSorted((a, c) =>
					a < c ? -1 : a > c ? 1 : 0
				)

				if (uniqueEnds.length === 1) {
					const soleEf = uniqueEnds[0]
					if (soleEf === undefined) continue
					const specRid = specRuleIds.get(specKey(childQ, soleEf))
					if (specRid === undefined) continue
					stack.push({
						dot: frame.dot + 1,
						cf: soleEf,
						acc: [...frame.acc, { tag: "Ref", rule: specRid, site: -1 }]
					})
					continue
				}

				const nextItem = b.items[frame.dot + 1]
				const allMergeAtEnd = frame.dot === len - 1
				const allResetAtNextTok = nextItem !== undefined && nextItem.tag === "Tok"

				if (allMergeAtEnd) {
					const unionRid = getUnionRule(childQ, uniqueEnds, targetRule.owner)
					emittedSequences.push([...frame.acc, { tag: "Ref", rule: unionRid, site: -1 }])
				} else if (allResetAtNextTok) {
					const unionRid = getUnionRule(childQ, uniqueEnds, targetRule.owner)
					stack.push({
						dot: frame.dot + 2,
						cf: 0n,
						acc: [
							...frame.acc,
							{ tag: "Ref", rule: unionRid, site: -1 },
							{ tag: "Tok", kind: nextItem.kind, mapFn: nextItem.mapFn }
						]
					})
				} else {
					// Fork in reverse so stack pops in canonical ascending order
					for (let i = uniqueEnds.length - 1; i >= 0; i--) {
						const ef = uniqueEnds[i]
						if (ef === undefined) continue
						const specRid = specRuleIds.get(specKey(childQ, ef))
						if (specRid === undefined) continue
						stack.push({
							dot: frame.dot + 1,
							cf: ef,
							acc: [...frame.acc, { tag: "Ref", rule: specRid, site: -1 }]
						})
					}
				}
			}

			for (const items of emittedSequences) {
				const newBid = outBranches.length
				outBranches.push({
					id: newBid,
					rule: targetRuleId,
					index: b.index,
					items,
					build: b.build,
					prec: null,
					branchTag: b.branchTag,
					followForbid: 0n,
					firstSlot: 0
				})
				targetRule.branches.push(newBid)
			}
		}
	}

	for (const q of queries.values()) {
		const sortedEnds = [...q.endForbids].toSorted((a, b) => (a < b ? -1 : a > b ? 1 : 0))
		for (const ef of sortedEnds) {
			const specRid = specRuleIds.get(specKey(q, ef))
			if (specRid !== undefined) {
				materializeSpecBranches(q, ef, specRid)
			}
		}
	}

	// 4e. For affected user rules with >= 2 productive endForbids, populate entry rule U with union of branches
	for (let uid = 0; uid < userCount; uid++) {
		if (reachesFollow[uid] === 0) continue
		const entryQ = queries.get(`${uid}:0:0`)
		if (entryQ === undefined || entryQ.endForbids.size <= 1) continue
		const entryRule = outRules[uid]
		if (entryRule === undefined) continue
		const sortedEnds = [...entryQ.endForbids].toSorted((a, b) => (a < b ? -1 : a > b ? 1 : 0))
		const entryBranchCopies: BranchIR[] = []
		for (const ef of sortedEnds) {
			const specRid = specRuleIds.get(specKey(entryQ, ef))
			if (specRid === undefined) continue
			const specRule = outRules[specRid]
			if (specRule === undefined) continue
			for (const bid of specRule.branches) {
				const sb = outBranches[bid]
				if (sb !== undefined) entryBranchCopies.push(sb)
			}
		}
		// Keep canonical branch declaration index order
		entryBranchCopies.sort((a, b) => a.index - b.index)
		for (const sb of entryBranchCopies) {
			const newBid = outBranches.length
			outBranches.push({
				id: newBid,
				rule: uid,
				index: sb.index,
				items: sb.items,
				build: sb.build,
				prec: sb.prec,
				branchTag: sb.branchTag,
				followForbid: 0n,
				firstSlot: 0
			})
			entryRule.branches.push(newBid)
		}
	}

	// 5. Pack final ruleState indexing, admitted tables, and flat slots
	const finalRules: RuleIR[] = outRules.map((r) => ({
		id: r.id,
		name: r.name,
		owner: r.owner,
		isUser: r.isUser,
		label: r.label,
		hidden: r.hidden,
		resolver: r.resolver,
		branches: r.branches,
		sourceNode: r.sourceNode,
		jsonSchema: r.jsonSchema
	}))

	const ruleStateCount = new Int32Array(finalRules.length)
	const ruleStateOffset = new Int32Array(finalRules.length)
	let totalRuleStates = 0
	for (let r = 0; r < finalRules.length; r++) {
		const count = outRules[r]?.stateCount ?? 1
		ruleStateCount[r] = count
		ruleStateOffset[r] = totalRuleStates
		totalRuleStates += count
	}

	const rsRule = new Int32Array(totalRuleStates)
	const rsLocalState = new Int32Array(totalRuleStates)
	const rsLabel: string[] = Array.from({ length: totalRuleStates }, () => "")
	const admitted: (readonly BranchId[])[] = Array.from({ length: totalRuleStates }, () => [])

	for (let r = 0; r < finalRules.length; r++) {
		const rule = outRules[r]
		if (rule === undefined) continue
		const offset = ruleStateOffset[r] ?? 0
		const count = ruleStateCount[r] ?? 1
		// Check if this rule came from an unaffected original rule with precedence states
		let origUnaffectedId = -1
		for (let orig = 0; orig < origRuleCount; orig++) {
			if (origToNewUnaffected[orig] === r) {
				origUnaffectedId = orig
				break
			}
		}
		for (let s = 0; s < count; s++) {
			const rsId = offset + s
			rsRule[rsId] = r
			rsLocalState[rsId] = s
			if (origUnaffectedId >= 0 && count > 1) {
				const origRsId = (prec.ruleStateOffset[origUnaffectedId] ?? 0) + s
				rsLabel[rsId] = prec.rsLabel[origRsId] ?? ""
				const origAdm = prec.admitted[origRsId] ?? []
				const mappedAdm: BranchId[] = []
				for (const oldBid of origAdm) {
					const mapped = origBranchToNewBranch.get(oldBid)
					if (mapped !== undefined) mappedAdm.push(mapped)
				}
				admitted[rsId] = mappedAdm
			} else {
				rsLabel[rsId] = rule.stateLabelPrefix
				admitted[rsId] = rule.branches
			}
		}
	}

	const packed = packSlots(finalRules, outBranches, ruleStateCount)
	if (packed.slotCount >= MAX_SLOTS || totalRuleStates > MAX_STATES) {
		problems.push({
			_tag: "GrammarTooLarge",
			slots: packed.slotCount,
			states: totalRuleStates
		})
	}

	return {
		problems,
		rules: finalRules,
		branches: packed.packedBranches,
		userRuleIds: rawIR.userRuleIds,
		userRuleNames: rawIR.userRuleNames,
		slotCount: packed.slotCount,
		slotBranch: packed.slotBranch,
		slotRule: packed.slotRule,
		slotDot: packed.slotDot,
		slotItem: packed.slotItem,
		slotSite: packed.slotSite,
		slotMapFn: packed.slotMapFn,
		isEnd: packed.isEnd,
		ruleStateCount,
		ruleStateOffset,
		totalRuleStates,
		rsRule,
		rsLocalState,
		rsLabel,
		slotStateOffset: packed.slotStateOffset,
		totalSlotStates: packed.totalSlotStates,
		transitions: outTransitions,
		admitted,
		rulePrecMeta: outRulePrecMeta
	}
}
