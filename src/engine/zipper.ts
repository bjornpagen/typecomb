import {
	bitsetHas,
	type BranchId,
	type CompiledIR,
	evalBuild,
	type Item,
	type KindId,
	type RuleStateId,
	type SlotId
} from "../compile/ir.ts"
import {
	assertNever,
	type ErrorContext,
	type Expectation,
	type ParseError,
	type Token
} from "../errors.ts"
import type { ParseState } from "../grammar.ts"
import { recoverKind, recoverToken, recoverValue } from "../internal/erased.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import type { ParseResult } from "../results.ts"
import { spanOf } from "../span.ts"
import { TokenLog } from "../token-log.ts"
import { formatSortedExpectations } from "./expected.ts"
import { feedGllImpl, startGllImpl } from "./step.ts"
import { registerLazyInternalState, type StateImpl } from "./structures.ts"

/** Immutable persistent AST derivation node constructed during Zippy `feed()` (zero callbacks until `finish()`). */
type ZipVal =
	| { readonly tag: "Tok"; readonly token: Token<string>; readonly slot: SlotId }
	| {
			readonly tag: "Branch"
			readonly branch: BranchId
			readonly startPos: number
			readonly endPos: number
			readonly children: readonly ZipVal[]
	  }

type ZipFrame =
	| {
			readonly tag: "EntryWait"
			readonly rsId: RuleStateId
			readonly startPos: number
			readonly allNullableToRoot: boolean
	  }
	| {
			readonly tag: "Branch"
			readonly slot: SlotId
			readonly state: number
			readonly startPos: number
			readonly vals: readonly ZipVal[]
			readonly parent: ZipFrame | null
			readonly allNullableToRoot: boolean
	  }
	| {
			readonly tag: "ListBase"
			readonly rsId: RuleStateId
			readonly slot: SlotId
			readonly state: number
			readonly startPos: number
			readonly vals: readonly ZipVal[]
			readonly parent: ZipFrame | null
			readonly allNullableToRoot: boolean
	  }
	| {
			readonly tag: "ListWait"
			readonly rsId: RuleStateId
			readonly state: number
			readonly startPos: number
			readonly acc: ZipVal
			readonly parent: ZipFrame | null
			readonly allNullableToRoot: boolean
	  }
	| {
			readonly tag: "ListStep"
			readonly rsId: RuleStateId
			readonly slot: SlotId
			readonly state: number
			readonly startPos: number
			readonly vals: readonly ZipVal[]
			readonly parent: ZipFrame | null
			readonly allNullableToRoot: boolean
	  }

function isSuffixNullable(ir: CompiledIR, slot: SlotId, localState: number): boolean {
	let s = slot
	while (ir.isEnd[s] !== 1) {
		const itemVal = ir.slotItem[s] ?? -1
		if (itemVal >= 0) return false
		const childRule = -2 - itemVal
		const site = ir.slotSite[s] ?? -1
		const childState = site < 0 ? 0 : (ir.transitions[site]?.[localState] ?? 0)
		const childRs = (ir.ruleStateOffset[childRule] ?? 0) + childState
		if (ir.nullable[childRs] !== 1) return false
		s += 1
	}
	return true
}

function parentAllNullable(parent: ZipFrame | null): boolean {
	return parent === null ? true : parent.allNullableToRoot
}

function ruleIdOfFrame(ir: CompiledIR, frame: ZipFrame): number {
	switch (frame.tag) {
		case "EntryWait":
		case "ListWait":
			return ir.rsRule[frame.rsId] ?? 0
		case "Branch":
		case "ListBase":
		case "ListStep":
			return ir.slotRule[frame.slot] ?? 0
		default:
			return assertNever(frame)
	}
}

function evalZipVal(
	ir: CompiledIR,
	root: ZipVal,
	tokens: TokenLog<Token<string>>,
	endOffset: number
): unknown {
	type EvalTask =
		| { readonly tag: "Visit"; readonly node: ZipVal }
		| {
				readonly tag: "Apply"
				readonly branch: BranchId
				readonly arity: number
				readonly startPos: number
				readonly endPos: number
		  }

	const tasks: EvalTask[] = [{ tag: "Visit", node: root }]
	const valStack: unknown[] = []

	while (tasks.length > 0) {
		const t = tasks.pop()
		if (t === undefined) break
		if (t.tag === "Visit") {
			const n = t.node
			if (n.tag === "Tok") {
				const mapFn = ir.slotMapFn[n.slot] ?? null
				valStack.push(mapFn !== null ? mapFn(n.token, n.token.span) : n.token)
			} else {
				const ch = n.children
				tasks.push({
					tag: "Apply",
					branch: n.branch,
					arity: ch.length,
					startPos: n.startPos,
					endPos: n.endPos
				})
				for (let i = ch.length - 1; i >= 0; i -= 1) {
					const c = ch[i]
					if (c !== undefined) tasks.push({ tag: "Visit", node: c })
				}
			}
		} else {
			const values = t.arity > 0 ? valStack.splice(valStack.length - t.arity, t.arity) : []
			const span = spanOf(tokens, t.startPos, t.endPos, endOffset)
			valStack.push(evalBuild(ir.branches[t.branch]?.build ?? { tag: "Single" }, values, span))
		}
	}

	return valStack[0]
}

function computeZipperExpected<K extends string>(
	ir: CompiledIR,
	top: ZipFrame | null,
	pos: number
): readonly Expectation<K>[] {
	const visibleLabels = new Set<string>()
	const visibleKinds = new Set<KindId>()
	const hiddenLabels = new Set<string>()
	const hiddenKinds = new Set<KindId>()
	let hasEnd = false

	function emitKind(lbl: string | null, hid: boolean, kindId: KindId): void {
		if (lbl !== null) {
			if (hid) hiddenLabels.add(lbl)
			else visibleLabels.add(lbl)
		} else {
			if (hid) hiddenKinds.add(kindId)
			else visibleKinds.add(kindId)
		}
	}

	function expandRuleState(
		rsId: RuleStateId,
		inheritedLabel: string | null,
		inheritedHidden: boolean
	): void {
		const visited = new Set<string>()
		const queue: {
			readonly rs: RuleStateId
			readonly lbl: string | null
			readonly hid: boolean
		}[] = []

		function enqueue(rs: RuleStateId, lbl: string | null, hid: boolean): void {
			const key = `${rs}:${hid ? "1" : "0"}:${lbl ?? ""}`
			if (visited.has(key)) return
			visited.add(key)
			queue.push({ rs, lbl, hid })
		}

		enqueue(rsId, inheritedLabel, inheritedHidden)

		let qHead = 0
		while (qHead < queue.length) {
			const entry = queue[qHead++]
			if (entry === undefined) continue
			const rid = ir.rsRule[entry.rs] ?? 0
			const localState = ir.rsLocalState[entry.rs] ?? 0
			const rule = ir.rules[rid]
			const nextLbl = entry.lbl !== null ? entry.lbl : (rule?.label ?? null)
			const nextHid = entry.hid || (rule?.hidden ?? false)

			const adm = ir.admitted[entry.rs] ?? []
			for (let bi = 0; bi < adm.length; bi += 1) {
				const bid = adm[bi]
				if (bid === undefined) continue
				const branch = ir.branches[bid]
				if (branch === undefined) continue
				for (let i = 0; i < branch.items.length; i += 1) {
					const item: Item | undefined = branch.items[i]
					if (item === undefined) continue
					if (item.tag === "Tok") {
						emitKind(nextLbl, nextHid, item.kind)
						break
					}
					const childState: number =
						item.site < 0 ? 0 : (ir.transitions[item.site]?.[localState] ?? 0)
					const childRs: RuleStateId = (ir.ruleStateOffset[item.rule] ?? 0) + childState
					enqueue(childRs, nextLbl, nextHid)
					if (ir.nullable[childRs] !== 1) break
				}
			}
		}
	}

	if (top === null) {
		return [{ _tag: "End" }]
	}

	// 1. Collect contiguous prefix of frames at `startPos === pos` (bounded by |rules|)
	const atPosFrames: ZipFrame[] = []
	let scan: ZipFrame | null = top
	while (scan !== null && scan.startPos === pos) {
		atPosFrames.push(scan)
		scan = scan.tag === "EntryWait" ? null : scan.parent
	}

	// Inherit hidden flag if immediate parent below `startPos === pos` is a hidden rule
	const belowHidden = scan !== null ? (ir.rules[ruleIdOfFrame(ir, scan)]?.hidden ?? false) : false

	// Compute effective (label, hidden) outside-in across `atPosFrames`
	const atPosLabel: (string | null)[] = Array.from({ length: atPosFrames.length }, () => null)
	const atPosHidden: boolean[] = Array.from({ length: atPosFrames.length }, () => false)
	let curLbl: string | null = null
	let curHid = belowHidden
	for (let i = atPosFrames.length - 1; i >= 0; i -= 1) {
		const f = atPosFrames[i]
		if (f === undefined) continue
		const r = ir.rules[ruleIdOfFrame(ir, f)]
		curLbl = curLbl !== null ? curLbl : (r?.label ?? null)
		curHid = curHid || (r?.hidden ?? false)
		atPosLabel[i] = curLbl
		atPosHidden[i] = curHid
	}

	// 2. Walk from top downward while remaining suffixes are nullable
	let cur: ZipFrame | null = top
	let depthIdx = 0
	while (cur !== null) {
		const isAtPos = depthIdx < atPosFrames.length
		const frameRule = ir.rules[ruleIdOfFrame(ir, cur)]
		const lbl = isAtPos ? (atPosLabel[depthIdx] ?? null) : null
		const hid = isAtPos ? (atPosHidden[depthIdx] ?? false) : (frameRule?.hidden ?? false)
		depthIdx += 1

		if (cur.tag === "EntryWait") {
			expandRuleState(cur.rsId, null, false)
			if (ir.nullable[cur.rsId] === 1) hasEnd = true
			cur = null
			break
		}

		if (cur.tag === "ListWait") {
			const spec = ir.fast.ll1Lists.get(cur.rsId)
			const listState = cur.state
			if (spec !== undefined) {
				const stepBranch = ir.branches[spec.stepBranch]
				if (stepBranch !== undefined) {
					for (let i = 1; i < stepBranch.items.length; i += 1) {
						const item: Item | undefined = stepBranch.items[i]
						if (item === undefined) continue
						if (item.tag === "Tok") {
							emitKind(lbl, hid, item.kind)
							break
						}
						const childState: number =
							item.site < 0 ? 0 : (ir.transitions[item.site]?.[listState] ?? 0)
						const childRs: RuleStateId = (ir.ruleStateOffset[item.rule] ?? 0) + childState
						expandRuleState(childRs, lbl, hid)
						if (ir.nullable[childRs] !== 1) break
					}
				}
			}
			cur = cur.parent
			continue
		}

		// Branch / ListBase / ListStep
		let s = cur.slot
		const frameState = cur.state
		let allNull = true
		while (ir.isEnd[s] !== 1) {
			const itemVal = ir.slotItem[s] ?? -1
			if (itemVal >= 0) {
				emitKind(lbl, hid, itemVal)
				allNull = false
				break
			}
			const childRule = -2 - itemVal
			const site = ir.slotSite[s] ?? -1
			const childState: number = site < 0 ? 0 : (ir.transitions[site]?.[frameState] ?? 0)
			const childRs: RuleStateId = (ir.ruleStateOffset[childRule] ?? 0) + childState
			expandRuleState(childRs, lbl, hid)
			if (ir.nullable[childRs] !== 1) {
				allNull = false
				break
			}
			s += 1
		}

		if (!allNull) break
		cur = cur.parent
	}

	if (cur === null && top.allNullableToRoot) {
		hasEnd = true
	}

	return formatSortedExpectations<K>(
		ir,
		visibleLabels,
		visibleKinds,
		hasEnd,
		hiddenLabels,
		hiddenKinds
	)
}

function extractZipperContext(
	ir: CompiledIR,
	top: ZipFrame | null,
	pos: number,
	tokens: TokenLog<Token<string>>
): readonly ErrorContext[] {
	if (pos <= 0 || top === null) return []
	const collected: {
		readonly rule: string
		readonly label: string | null
		readonly startPos: number
		readonly startOffset: number
		readonly ruleOrder: number
	}[] = []
	const seen = new Set<string>()
	let cur: ZipFrame | null = top
	let cutoffStartPos = -1

	while (cur !== null) {
		if (collected.length >= 8 && cur.startPos < cutoffStartPos) {
			break
		}
		if (cur.startPos < pos) {
			const rule = ir.rules[ruleIdOfFrame(ir, cur)]
			if (rule !== undefined && (rule.isUser || rule.label !== null)) {
				const key = `${rule.name}\0${cur.startPos}`
				if (!seen.has(key) && cur.startPos < tokens.length) {
					seen.add(key)
					collected.push({
						rule: rule.name,
						label: rule.label,
						startPos: cur.startPos,
						startOffset: tokens.get(cur.startPos).span.start,
						ruleOrder: rule.owner
					})
					if (collected.length === 8) {
						cutoffStartPos = cur.startPos
					}
				}
			}
		}
		cur = cur.tag === "EntryWait" ? null : cur.parent
	}

	collected.sort(
		(a, b) =>
			b.startPos - a.startPos ||
			a.ruleOrder - b.ruleOrder ||
			(a.rule < b.rule ? -1 : a.rule > b.rule ? 1 : 0)
	)

	const limit = collected.length < 8 ? collected.length : 8
	const out: ErrorContext[] = []
	for (let i = 0; i < limit; i += 1) {
		const c = collected[i]
		if (c !== undefined) {
			out.push({ rule: c.rule, label: c.label, startOffset: c.startOffset })
		}
	}
	return out
}

function deliverValToParent(
	parent: ZipFrame | null,
	val: ZipVal
): { readonly frame: ZipFrame | null; readonly completed: ZipVal | null } {
	if (parent === null) {
		return { frame: null, completed: val }
	}
	switch (parent.tag) {
		case "Branch":
			return {
				frame: {
					tag: "Branch",
					slot: parent.slot,
					state: parent.state,
					startPos: parent.startPos,
					vals: [...parent.vals, val],
					parent: parent.parent,
					allNullableToRoot: parent.allNullableToRoot
				},
				completed: null
			}
		case "ListBase":
			return {
				frame: {
					tag: "ListBase",
					rsId: parent.rsId,
					slot: parent.slot,
					state: parent.state,
					startPos: parent.startPos,
					vals: [...parent.vals, val],
					parent: parent.parent,
					allNullableToRoot: parent.allNullableToRoot
				},
				completed: null
			}
		case "ListStep":
			return {
				frame: {
					tag: "ListStep",
					rsId: parent.rsId,
					slot: parent.slot,
					state: parent.state,
					startPos: parent.startPos,
					vals: [...parent.vals, val],
					parent: parent.parent,
					allNullableToRoot: parent.allNullableToRoot
				},
				completed: null
			}
		case "EntryWait":
		case "ListWait":
			return { frame: null, completed: val }
		default:
			return assertNever(parent)
	}
}

function advanceFrameSlotForCall(ir: CompiledIR, frame: ZipFrame): ZipFrame {
	switch (frame.tag) {
		case "Branch": {
			const nextSlot = frame.slot + 1
			return {
				tag: "Branch",
				slot: nextSlot,
				state: frame.state,
				startPos: frame.startPos,
				vals: frame.vals,
				parent: frame.parent,
				allNullableToRoot:
					isSuffixNullable(ir, nextSlot, frame.state) && parentAllNullable(frame.parent)
			}
		}
		case "ListBase": {
			const nextSlot = frame.slot + 1
			return {
				tag: "ListBase",
				rsId: frame.rsId,
				slot: nextSlot,
				state: frame.state,
				startPos: frame.startPos,
				vals: frame.vals,
				parent: frame.parent,
				allNullableToRoot:
					isSuffixNullable(ir, nextSlot, frame.state) && parentAllNullable(frame.parent)
			}
		}
		case "ListStep": {
			const nextSlot = frame.slot + 1
			return {
				tag: "ListStep",
				rsId: frame.rsId,
				slot: nextSlot,
				state: frame.state,
				startPos: frame.startPos,
				vals: frame.vals,
				parent: frame.parent,
				allNullableToRoot:
					isSuffixNullable(ir, nextSlot, frame.state) && parentAllNullable(frame.parent)
			}
		}
		case "EntryWait":
		case "ListWait":
			return frame
		default:
			return assertNever(frame)
	}
}

function narrowZipError<K extends string>(error: ParseError<string>): ParseError<K> {
	switch (error._tag) {
		case "InvalidCharacters":
		case "CapacityExceeded":
			return error
		case "UnexpectedToken":
			return {
				_tag: "UnexpectedToken",
				token: recoverToken<K>(error.token),
				tokenIndex: error.tokenIndex,
				expected: error.expected.map((e) =>
					e._tag === "Token"
						? e.display !== undefined
							? { _tag: "Token", kind: recoverKind<K>(e.kind), display: e.display }
							: { _tag: "Token", kind: recoverKind<K>(e.kind) }
						: e
				),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
		case "UnexpectedEnd":
			return {
				_tag: "UnexpectedEnd",
				offset: error.offset,
				expected: error.expected.map((e) =>
					e._tag === "Token"
						? e.display !== undefined
							? { _tag: "Token", kind: recoverKind<K>(e.kind), display: e.display }
							: { _tag: "Token", kind: recoverKind<K>(e.kind) }
						: e
				),
				context: error.context,
				...(error.hint !== undefined ? { hint: error.hint } : {})
			}
	}
}

function runZipDiagnose<K extends string>(
	ir: CompiledIR,
	error: ParseError<string>,
	tokens: readonly Token<string>[],
	stateObj: ParseState<string, unknown>
): ParseError<K> {
	if (
		ir.diagnoseHooks.length > 0 &&
		(error._tag === "UnexpectedToken" || error._tag === "UnexpectedEnd")
	) {
		for (let i = 0; i < ir.diagnoseHooks.length; i += 1) {
			const hook = ir.diagnoseHooks[i]
			if (hook === undefined) continue
			const hint = hook(error, tokens, stateObj)
			if (hint !== null) {
				return narrowZipError<K>({ ...error, hint })
			}
		}
	}
	return narrowZipError<K>(error)
}

function replayToGllState(
	ir: CompiledIR,
	entry: string,
	tokens: TokenLog<Token<string>>
): StateImpl {
	let st = startGllImpl(ir, entry, true)
	for (let i = 0; i < tokens.length; i += 1) {
		st = feedGllImpl(st, tokens.get(i))
	}
	return st
}

function makeDeadZipperState<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	pos: number,
	failure: ParseError<K>,
	tokens: TokenLog<Token<string>>
): ParseState<K, T> {
	const stateObj: ParseState<K, T> = {
		get position(): number {
			return pos
		},
		get canFinish(): boolean {
			return false
		},
		get alive(): boolean {
			return false
		},
		expected(): readonly Expectation<K>[] {
			return []
		},
		feed(): ParseState<K, T> {
			return makeDeadZipperState<K, T>(ir, entry, pos + 1, failure, tokens)
		},
		finish(): ParseResult<K, T> {
			return { _tag: "Rejected", error: failure }
		}
	}
	registerLazyInternalState(stateObj, () => replayToGllState(ir, entry, tokens))
	return stateObj
}

function makeLiveZipperState<K extends string, T>(
	ir: CompiledIR,
	entry: string,
	top: ZipFrame | null,
	completed: ZipVal | null,
	pos: number,
	tokens: TokenLog<Token<string>>
): ParseState<K, T> {
	const laCount = ir.numKinds + 1
	const canFinishVal = top === null || top.allNullableToRoot

	function stepWithLookahead(
		la: number,
		token: Token<K> | null
	):
		| {
				readonly ok: true
				readonly nextTop: ZipFrame | null
				readonly nextCompleted: ZipVal | null
		  }
		| { readonly ok: false } {
		let cur = top
		let curCompleted = completed
		const counters = TESTING_CONFIG.counters

		while (true) {
			if (counters !== null) counters.descriptors += 1
			if (cur === null) {
				return token === null
					? { ok: true, nextTop: null, nextCompleted: curCompleted }
					: { ok: false }
			}

			if (cur.tag === "EntryWait") {
				const listSpec = ir.fast.ll1Lists.get(cur.rsId)
				if (listSpec !== undefined) {
					const b = ir.branches[listSpec.baseBranch]
					if (b === undefined) return { ok: false }
					cur = {
						tag: "ListBase",
						rsId: cur.rsId,
						slot: b.firstSlot,
						state: 0,
						startPos: pos,
						vals: [],
						parent: null,
						allNullableToRoot: isSuffixNullable(ir, b.firstSlot, 0)
					}
					continue
				}
				const bid = ir.fast.ll1Table[cur.rsId * laCount + la] ?? -1
				if (bid < 0) return { ok: false }
				const b = ir.branches[bid]
				if (b === undefined) return { ok: false }
				cur = {
					tag: "Branch",
					slot: b.firstSlot,
					state: 0,
					startPos: pos,
					vals: [],
					parent: null,
					allNullableToRoot: isSuffixNullable(ir, b.firstSlot, 0)
				}
				continue
			}

			if (cur.tag === "ListWait") {
				const listSpec = ir.fast.ll1Lists.get(cur.rsId)
				if (listSpec !== undefined && la < ir.numKinds && bitsetHas(listSpec.contFirst, 0, la)) {
					const stepBranch = ir.branches[listSpec.stepBranch]
					if (stepBranch === undefined) return { ok: false }
					const nextSlot = stepBranch.firstSlot + 1
					cur = {
						tag: "ListStep",
						rsId: cur.rsId,
						slot: nextSlot,
						state: cur.state,
						startPos: cur.startPos,
						vals: [cur.acc],
						parent: cur.parent,
						allNullableToRoot:
							isSuffixNullable(ir, nextSlot, cur.state) && parentAllNullable(cur.parent)
					}
					continue
				}
				const del = deliverValToParent(cur.parent, cur.acc)
				cur = del.frame
				if (del.completed !== null) curCompleted = del.completed
				continue
			}

			// Branch / ListBase / ListStep
			if (ir.isEnd[cur.slot] === 1) {
				const branchId = ir.slotBranch[cur.slot] ?? 0
				const nodeVal: ZipVal = {
					tag: "Branch",
					branch: branchId,
					startPos: cur.startPos,
					endPos: pos,
					children: cur.vals
				}
				if (cur.tag === "ListBase" || cur.tag === "ListStep") {
					cur = {
						tag: "ListWait",
						rsId: cur.rsId,
						state: cur.state,
						startPos: cur.startPos,
						acc: nodeVal,
						parent: cur.parent,
						allNullableToRoot: parentAllNullable(cur.parent)
					}
				} else {
					const del = deliverValToParent(cur.parent, nodeVal)
					cur = del.frame
					if (del.completed !== null) curCompleted = del.completed
				}
				continue
			}

			const itemVal = ir.slotItem[cur.slot] ?? -1
			if (itemVal >= 0) {
				if (token === null || itemVal !== la) return { ok: false }
				const newPos = pos + 1
				const tokNode: ZipVal = { tag: "Tok", token, slot: cur.slot }
				const nextSlot = cur.slot + 1

				if (cur.tag === "Branch") {
					cur = {
						tag: "Branch",
						slot: nextSlot,
						state: cur.state,
						startPos: cur.startPos,
						vals: [...cur.vals, tokNode],
						parent: cur.parent,
						allNullableToRoot:
							isSuffixNullable(ir, nextSlot, cur.state) && parentAllNullable(cur.parent)
					}
				} else if (cur.tag === "ListBase") {
					cur = {
						tag: "ListBase",
						rsId: cur.rsId,
						slot: nextSlot,
						state: cur.state,
						startPos: cur.startPos,
						vals: [...cur.vals, tokNode],
						parent: cur.parent,
						allNullableToRoot:
							isSuffixNullable(ir, nextSlot, cur.state) && parentAllNullable(cur.parent)
					}
				} else {
					cur = {
						tag: "ListStep",
						rsId: cur.rsId,
						slot: nextSlot,
						state: cur.state,
						startPos: cur.startPos,
						vals: [...cur.vals, tokNode],
						parent: cur.parent,
						allNullableToRoot:
							isSuffixNullable(ir, nextSlot, cur.state) && parentAllNullable(cur.parent)
					}
				}

				// Post-shift settle: complete finished non-ListWait End frames
				while (
					cur !== null &&
					cur.tag !== "EntryWait" &&
					cur.tag !== "ListWait" &&
					ir.isEnd[cur.slot] === 1
				) {
					const bid = ir.slotBranch[cur.slot] ?? 0
					const builtNode: ZipVal = {
						tag: "Branch",
						branch: bid,
						startPos: cur.startPos,
						endPos: newPos,
						children: cur.vals
					}
					if (cur.tag === "ListBase" || cur.tag === "ListStep") {
						cur = {
							tag: "ListWait",
							rsId: cur.rsId,
							state: cur.state,
							startPos: cur.startPos,
							acc: builtNode,
							parent: cur.parent,
							allNullableToRoot: parentAllNullable(cur.parent)
						}
						break
					}
					const del = deliverValToParent(cur.parent, builtNode)
					cur = del.frame
					if (del.completed !== null) curCompleted = del.completed
				}

				return { ok: true, nextTop: cur, nextCompleted: curCompleted }
			}

			// Ref item
			const childRule = -2 - itemVal
			const site = ir.slotSite[cur.slot] ?? -1
			const childState = site < 0 ? 0 : (ir.transitions[site]?.[cur.state] ?? 0)
			const childRs = (ir.ruleStateOffset[childRule] ?? 0) + childState

			const parentWaiting = advanceFrameSlotForCall(ir, cur)
			const listSpec = ir.fast.ll1Lists.get(childRs)
			if (listSpec !== undefined) {
				const b = ir.branches[listSpec.baseBranch]
				if (b === undefined) return { ok: false }
				cur = {
					tag: "ListBase",
					rsId: childRs,
					slot: b.firstSlot,
					state: childState,
					startPos: pos,
					vals: [],
					parent: parentWaiting,
					allNullableToRoot:
						isSuffixNullable(ir, b.firstSlot, childState) && parentWaiting.allNullableToRoot
				}
				continue
			}

			const bid = ir.fast.ll1Table[childRs * laCount + la] ?? -1
			if (bid < 0) return { ok: false }
			const b = ir.branches[bid]
			if (b === undefined) return { ok: false }
			cur = {
				tag: "Branch",
				slot: b.firstSlot,
				state: childState,
				startPos: pos,
				vals: [],
				parent: parentWaiting,
				allNullableToRoot:
					isSuffixNullable(ir, b.firstSlot, childState) && parentWaiting.allNullableToRoot
			}
		}
	}

	const stateObj: ParseState<K, T> = {
		get position(): number {
			return pos
		},
		get canFinish(): boolean {
			return canFinishVal
		},
		get alive(): boolean {
			return true
		},
		expected(): readonly Expectation<K>[] {
			return computeZipperExpected<K>(ir, top, pos)
		},
		feed(token: Token<K>): ParseState<K, T> {
			const la = ir.tokens.kindToId.get(token.kind)
			if (la !== undefined) {
				const stepped = stepWithLookahead(la, token)
				if (stepped.ok) {
					return makeLiveZipperState<K, T>(
						ir,
						entry,
						stepped.nextTop,
						stepped.nextCompleted,
						pos + 1,
						tokens.append(token)
					)
				}
			}

			const rawExpected = computeZipperExpected<string>(ir, top, pos)
			const context = extractZipperContext(ir, top, pos, tokens)
			const baseError: ParseError<string> = {
				_tag: "UnexpectedToken",
				token,
				tokenIndex: pos,
				expected: rawExpected,
				context
			}
			const finalErr =
				ir.diagnoseHooks.length > 0
					? runZipDiagnose<K>(ir, baseError, [...tokens.toArray(), token], makeStringFacade())
					: narrowZipError<K>(baseError)
			return makeDeadZipperState<K, T>(ir, entry, pos + 1, finalErr, tokens)
		},
		finish(endOffset: number): ParseResult<K, T> {
			if (!canFinishVal) {
				const rawExpected = computeZipperExpected<string>(ir, top, pos)
				const context = extractZipperContext(ir, top, pos, tokens)
				const baseError: ParseError<string> = {
					_tag: "UnexpectedEnd",
					offset: endOffset,
					expected: rawExpected,
					context
				}
				const finalErr =
					ir.diagnoseHooks.length > 0
						? runZipDiagnose<K>(ir, baseError, tokens.toArray(), makeStringFacade())
						: narrowZipError<K>(baseError)
				return { _tag: "Rejected", error: finalErr }
			}

			const done = stepWithLookahead(ir.eofKind, null)
			if (!done.ok || done.nextCompleted === null) {
				const rawExpected = computeZipperExpected<string>(ir, top, pos)
				const context = extractZipperContext(ir, top, pos, tokens)
				return {
					_tag: "Rejected",
					error: narrowZipError<K>({
						_tag: "UnexpectedEnd",
						offset: endOffset,
						expected: rawExpected,
						context
					})
				}
			}

			const val = evalZipVal(ir, done.nextCompleted, tokens, endOffset)
			return {
				_tag: "Parsed",
				value: recoverValue<T>(val),
				span: spanOf(tokens, 0, pos, endOffset)
			}
		}
	}

	function makeStringFacade(): ParseState<string, unknown> {
		return {
			get position(): number {
				return stateObj.position
			},
			get canFinish(): boolean {
				return stateObj.canFinish
			},
			get alive(): boolean {
				return stateObj.alive
			},
			expected(): readonly Expectation<string>[] {
				return stateObj.expected()
			},
			feed(tok: Token<string>): ParseState<string, unknown> {
				return makeLiveZipperState<string, unknown>(ir, entry, top, completed, pos, tokens).feed(
					tok
				)
			},
			finish(endOff: number): ParseResult<string, unknown> {
				return stateObj.finish(endOff)
			}
		}
	}

	registerLazyInternalState(stateObj, () => replayToGllState(ir, entry, tokens))
	return stateObj
}

/**
 * Creates a Tier 1 persistent Zippy LL(1) streaming `ParseState` (§7.1).
 * Precondition: `ir.fast.entryTier.get(entry) === "LL1_CLEAN"`.
 */
export function createZipperState<K extends string, T>(
	ir: CompiledIR,
	entry: string
): ParseState<K, T> {
	const entryRule = ir.userRuleIds.get(entry)
	if (entryRule === undefined) {
		throw new Error(`Unknown entry rule "${entry}"`)
	}
	const entryRs = ir.ruleStateOffset[entryRule] ?? 0
	const initFrame: ZipFrame = {
		tag: "EntryWait",
		rsId: entryRs,
		startPos: 0,
		allNullableToRoot: ir.nullable[entryRs] === 1
	}
	return makeLiveZipperState<K, T>(ir, entry, initFrame, null, 0, TokenLog.ofEmpty<Token<string>>())
}
