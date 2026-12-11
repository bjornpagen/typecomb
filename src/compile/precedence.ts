import { assertNever, type GrammarProblem } from "../errors.ts"
import type { GrammarDef, PrecDagSpec } from "../grammar.ts"
import type { RefOptions } from "../parser.ts"
import type {
	BranchId,
	BranchPrecMeta,
	BranchShape,
	PrecStateData,
	RawBranch,
	RawIR,
	RawItem,
	RuleId,
	RulePrecMeta
} from "./ir.ts"

const MAX_STATES = 65_535

export interface PrecedenceResult {
	readonly problems: readonly GrammarProblem[]
	readonly ruleStateCount: Int32Array
	readonly ruleStateOffset: Int32Array
	readonly totalRuleStates: number
	readonly rsRule: Int32Array
	readonly rsLocalState: Int32Array
	readonly rsLabel: readonly string[]
	/** Per-branch item site index (`-1` for Tok or stateless Ref). */
	readonly itemSites: readonly (readonly number[])[]
	readonly transitions: readonly Int32Array[]
	readonly admitted: readonly (readonly BranchId[])[]
	readonly rulePrecMeta: ReadonlyMap<RuleId, RulePrecMeta>
}

interface ResolvedGroup {
	readonly index: number
	readonly name: string
	readonly assoc: "left" | "right" | "nonAssoc"
	readonly bit: bigint
	readonly looserMask: bigint
	readonly incompMask: bigint
}

interface ResolvedBranchPrec {
	readonly shape: BranchShape
	readonly isUnitTransfer: boolean
	readonly lGroup: ResolvedGroup | null
	readonly rGroup: ResolvedGroup | null
	readonly assocL: "left" | "right" | "nonAssoc"
	readonly assocR: "left" | "right" | "nonAssoc"
	readonly topBits: bigint // bitmask in forbidTopMask (branchTag + group name(s))
	readonly tagBit: bigint // bitmask for branchTag only (used in deepLeftTagMask / deepRightTagMask)
}

interface StateGroupInfo {
	readonly id: number
	readonly memberRules: readonly RuleId[]
	readonly memberSet: ReadonlySet<RuleId>
	readonly isOperator: boolean
	readonly hasAsymmetric: boolean
	readonly hasAmbiguousIncomparable: boolean
	readonly hasForbidTags: boolean
	readonly groupByName: ReadonlyMap<string, ResolvedGroup>
	readonly tagBitByName: ReadonlyMap<string, bigint> // branchTag -> bit (for deepLeft/RightTagMask)
	readonly topBitByName: ReadonlyMap<string, bigint> // branchTag or groupName -> bit (for forbidTopMask)
	readonly branchPrec: ReadonlyMap<BranchId, ResolvedBranchPrec>
	readonly states: PrecStateData[]
	readonly stateIndexByKey: Map<string, number>
}

const ZERO_STATE: PrecStateData = {
	lMask: 0n,
	rMask: 0n,
	noPrefixMask: 0n,
	noPostfixMask: 0n,
	forbidTopMask: 0n,
	deepLeftTagMask: 0n,
	deepRightTagMask: 0n
}

function precStateKey(s: PrecStateData): string {
	return `${s.lMask.toString(16)}:${s.rMask.toString(16)}:${s.noPrefixMask.toString(16)}:${s.noPostfixMask.toString(16)}:${s.forbidTopMask.toString(16)}:${s.deepLeftTagMask.toString(16)}:${s.deepRightTagMask.toString(16)}`
}

function dagSpecsEqual(a: PrecDagSpec, b: PrecDagSpec): boolean {
	if ((a.incomparable ?? "reject") !== (b.incomparable ?? "reject")) return false
	const keysA = Object.keys(a.groups)
	const keysB = Object.keys(b.groups)
	if (keysA.length !== keysB.length) return false
	for (const k of keysA) {
		const ga = a.groups[k]
		const gb = b.groups[k]
		if (ga === undefined || gb === undefined) return false
		if ((ga.assoc ?? "nonAssoc") !== (gb.assoc ?? "nonAssoc")) return false
		const ta = ga.tighterThan ?? []
		const tb = gb.tighterThan ?? []
		if (ta.length !== tb.length) return false
		for (let i = 0; i < ta.length; i++) {
			if (ta[i] !== tb[i]) return false
		}
	}
	return true
}

function findDagCycles(
	groupNames: readonly string[],
	edges: ReadonlyMap<string, readonly string[]>
): readonly (readonly string[])[] {
	const nameToIdx = new Map<string, number>()
	for (let i = 0; i < groupNames.length; i++) {
		const g = groupNames[i]
		if (g !== undefined) nameToIdx.set(g, i)
	}
	const n = groupNames.length
	const adj: number[][] = Array.from({ length: n }, () => [])
	for (let i = 0; i < n; i++) {
		const g = groupNames[i]
		if (g === undefined) continue
		const targets = edges.get(g) ?? []
		for (const t of targets) {
			const ti = nameToIdx.get(t)
			if (ti !== undefined) adj[i]?.push(ti)
		}
	}

	// Iterative Tarjan SCC
	const index = new Int32Array(n).fill(-1)
	const lowlink = new Int32Array(n)
	const onStack = new Uint8Array(n)
	const stack: number[] = []
	let nextIdx = 0
	const cycles: (readonly string[])[] = []

	for (let start = 0; start < n; start++) {
		if (index[start] !== -1) continue
		const callNode: number[] = [start]
		const callEdge: number[] = [0]
		index[start] = nextIdx
		lowlink[start] = nextIdx
		nextIdx++
		stack.push(start)
		onStack[start] = 1

		while (callNode.length > 0) {
			const top = callNode.length - 1
			const v = callNode[top]
			const ei = callEdge[top]
			if (v === undefined || ei === undefined) break
			const neighbors = adj[v]
			if (neighbors !== undefined && ei < neighbors.length) {
				callEdge[top] = ei + 1
				const w = neighbors[ei]
				if (w === undefined) continue
				if (index[w] === -1) {
					index[w] = nextIdx
					lowlink[w] = nextIdx
					nextIdx++
					stack.push(w)
					onStack[w] = 1
					callNode.push(w)
					callEdge.push(0)
				} else if (onStack[w] === 1) {
					const lv = lowlink[v] ?? 0
					const iw = index[w] ?? 0
					if (iw < lv) lowlink[v] = iw
				}
			} else {
				callNode.pop()
				callEdge.pop()
				if (callNode.length > 0) {
					const parent = callNode[callNode.length - 1]
					if (parent !== undefined) {
						const lp = lowlink[parent] ?? 0
						const lv = lowlink[v] ?? 0
						if (lv < lp) lowlink[parent] = lv
					}
				}
				if (lowlink[v] === index[v]) {
					const scc: number[] = []
					while (stack.length > 0) {
						const w = stack.pop()
						if (w === undefined) break
						onStack[w] = 0
						scc.push(w)
						if (w === v) break
					}
					if (scc.length > 1) {
						scc.reverse()
						const cycleNames: string[] = []
						for (const idx of scc) {
							const nm = groupNames[idx]
							if (nm !== undefined) cycleNames.push(nm)
						}
						if (cycleNames[0] !== undefined) cycleNames.push(cycleNames[0])
						cycles.push(cycleNames)
					} else if (scc.length === 1) {
						const sole = scc[0]
						if (sole !== undefined && (adj[sole]?.includes(sole) ?? false)) {
							const nm = groupNames[sole]
							if (nm !== undefined) cycles.push([nm, nm])
						}
					}
				}
			}
		}
	}

	return cycles
}

function isBranchAdmitted(state: PrecStateData, bp: ResolvedBranchPrec): boolean {
	if ((state.forbidTopMask & bp.topBits) !== 0n) return false
	if (bp.tagBit !== 0n) {
		if ((state.deepLeftTagMask & bp.tagBit) !== 0n) return false
		if ((state.deepRightTagMask & bp.tagBit) !== 0n) return false
	}
	if (bp.shape === "closed") return true
	if ((bp.shape === "infix" || bp.shape === "postfix") && bp.lGroup !== null) {
		if ((state.lMask & bp.lGroup.bit) !== 0n) return false
	}
	if ((bp.shape === "infix" || bp.shape === "prefix") && bp.rGroup !== null) {
		if ((state.rMask & bp.rGroup.bit) !== 0n) return false
	}
	if (bp.shape === "prefix" && bp.rGroup !== null) {
		if ((state.noPrefixMask & bp.rGroup.bit) !== 0n) return false
	}
	if (bp.shape === "postfix" && bp.lGroup !== null) {
		if ((state.noPostfixMask & bp.lGroup.bit) !== 0n) return false
	}
	return true
}

function computeRefOptMasks(
	targetGroup: StateGroupInfo,
	refOpts: RefOptions | null
): {
	readonly shallowTop: bigint
	readonly deepLeftGroup: bigint
	readonly deepRightGroup: bigint
	readonly deepLeftTag: bigint
	readonly deepRightTag: bigint
} {
	if (refOpts === null || refOpts.forbid === undefined || refOpts.forbid.length === 0) {
		return {
			shallowTop: 0n,
			deepLeftGroup: 0n,
			deepRightGroup: 0n,
			deepLeftTag: 0n,
			deepRightTag: 0n
		}
	}
	const mode = refOpts.forbidMode ?? "shallow"
	let shallowTop = 0n
	let deepLeftGroup = 0n
	let deepRightGroup = 0n
	let deepLeftTag = 0n
	let deepRightTag = 0n

	for (const name of refOpts.forbid) {
		if (mode === "shallow") {
			const topBit = targetGroup.topBitByName.get(name)
			if (topBit !== undefined) shallowTop |= topBit
		} else if (mode === "deepLeft") {
			const grp = targetGroup.groupByName.get(name)
			if (grp !== undefined) deepLeftGroup |= grp.bit
			const tagBit = targetGroup.tagBitByName.get(name)
			if (tagBit !== undefined) deepLeftTag |= tagBit
		} else if (mode === "deepRight") {
			const grp = targetGroup.groupByName.get(name)
			if (grp !== undefined) deepRightGroup |= grp.bit
			const tagBit = targetGroup.tagBitByName.get(name)
			if (tagBit !== undefined) deepRightTag |= tagBit
		} else {
			assertNever(mode)
		}
	}

	return { shallowTop, deepLeftGroup, deepRightGroup, deepLeftTag, deepRightTag }
}

function emptyPrecedenceResult(ir: RawIR, problems: readonly GrammarProblem[]): PrecedenceResult {
	const numRules = ir.rules.length
	const ruleStateCount = new Int32Array(numRules).fill(1)
	const ruleStateOffset = new Int32Array(numRules)
	const rsRule = new Int32Array(numRules)
	const rsLocalState = new Int32Array(numRules)
	const rsLabel: string[] = Array.from({ length: numRules }, () => "")
	const admitted: (readonly BranchId[])[] = []
	for (let r = 0; r < numRules; r++) {
		ruleStateOffset[r] = r
		rsRule[r] = r
		rsLocalState[r] = 0
		admitted.push(ir.rules[r]?.branches ?? [])
	}
	const itemSites = ir.branches.map((b) => b.items.map(() => -1))
	return {
		problems,
		ruleStateCount,
		ruleStateOffset,
		totalRuleStates: numRules,
		rsRule,
		rsLocalState,
		rsLabel,
		itemSites,
		transitions: [],
		admitted,
		rulePrecMeta: new Map()
	}
}

export function compilePrecedence(ir: RawIR, def: GrammarDef): PrecedenceResult {
	const problems: GrammarProblem[] = []

	// 1. Validate explicit cliques and assign each rule to at most one clique
	const ruleToCliqueIdx = new Map<RuleId, number>()
	const cliques: RuleId[][] = []

	for (const cliqueNames of def.cliques) {
		if (cliqueNames.length === 0) {
			problems.push({
				_tag: "InvalidClique",
				rules: cliqueNames,
				reason: "clique must contain at least one rule"
			})
			continue
		}
		const seenInClique = new Set<string>()
		const memberIds: RuleId[] = []
		let valid = true
		for (const name of cliqueNames) {
			if (seenInClique.has(name)) {
				problems.push({
					_tag: "InvalidClique",
					rules: cliqueNames,
					reason: `duplicate rule "${name}"`
				})
				valid = false
				continue
			}
			seenInClique.add(name)
			const rid = ir.userRuleIds.get(name)
			if (rid === undefined) {
				problems.push({
					_tag: "InvalidClique",
					rules: cliqueNames,
					reason: `undefined rule "${name}"`
				})
				valid = false
				continue
			}
			if (ruleToCliqueIdx.has(rid)) {
				problems.push({
					_tag: "InvalidClique",
					rules: cliqueNames,
					reason: `rule "${name}" belongs to multiple cliques`
				})
				valid = false
				continue
			}
			memberIds.push(rid)
		}
		if (valid && memberIds.length > 0) {
			// Verify precedence DAG specs agree if multiple clique members specify one
			let sharedDag: PrecDagSpec | null = null
			let dagMismatch = false
			for (const name of cliqueNames) {
				const spec = def.precedence.get(name)
				if (spec !== undefined) {
					if (sharedDag === null) {
						sharedDag = spec
					} else if (!dagSpecsEqual(sharedDag, spec)) {
						dagMismatch = true
					}
				}
			}
			if (dagMismatch) {
				problems.push({
					_tag: "InvalidClique",
					rules: cliqueNames,
					reason: "clique rules declare conflicting precedence DAG specifications"
				})
			} else {
				const cIdx = cliques.length
				cliques.push(memberIds)
				for (const rid of memberIds) {
					ruleToCliqueIdx.set(rid, cIdx)
				}
			}
		}
	}

	// Find which rules are targeted by any refOpts.forbid or carry branchTags or prec annotations
	const forbidTargetedRules = new Set<RuleId>()
	for (const b of ir.branches) {
		for (const item of b.items) {
			if (
				item.tag === "Ref" &&
				item.refOpts !== null &&
				item.refOpts.forbid !== undefined &&
				item.refOpts.forbid.length > 0
			) {
				forbidTargetedRules.add(item.rule)
			}
		}
	}

	// Add singleton cliques for operator rules and forbid-targeted rules not in an explicit clique
	for (const r of ir.rules) {
		if (ruleToCliqueIdx.has(r.id)) continue
		let hasPrecOrTag = def.precedence.has(r.name) || forbidTargetedRules.has(r.id)
		if (!hasPrecOrTag) {
			for (const bid of r.branches) {
				const b = ir.branches[bid]
				if (b !== undefined && (b.prec !== null || b.branchTag !== null)) {
					hasPrecOrTag = true
					break
				}
			}
		}
		if (hasPrecOrTag) {
			const cIdx = cliques.length
			cliques.push([r.id])
			ruleToCliqueIdx.set(r.id, cIdx)
		}
	}

	// 2. Validate each clique / state-group and resolve groups, tags, and branch shapes
	const stateGroups: StateGroupInfo[] = []
	const ruleToStateGroup = new Map<RuleId, StateGroupInfo>()
	let hasPrecErrors = problems.length > 0

	for (let cIdx = 0; cIdx < cliques.length; cIdx++) {
		const memberRules = cliques[cIdx]
		if (memberRules === undefined) continue
		const memberSet = new Set<RuleId>(memberRules)
		const firstRule = ir.rules[memberRules[0] ?? 0]
		const primaryRuleName = firstRule?.name ?? "<unknown>"

		// Collect DAG spec if any rule in clique has one
		let dagSpec: PrecDagSpec | null = null
		let dagOwnerName = primaryRuleName
		for (const rid of memberRules) {
			const r = ir.rules[rid]
			if (r === undefined) continue
			const spec = def.precedence.get(r.name)
			if (spec !== undefined) {
				dagSpec = spec
				dagOwnerName = r.name
				break
			}
		}

		// Inspect all branches in clique
		let hasAnyPrec = dagSpec !== null
		let hasNumeric = false
		let hasGroup = false
		let hasAsymmetric = false
		let hasForbidTags = false
		const numericLevels = new Set<number>()
		const numericAssocByLevel = new Map<number, "left" | "right" | "nonAssoc">()
		const mixedAssocReported = new Set<number>()
		const branchTags = new Set<string>()
		const branchShapes = new Map<
			BranchId,
			{ readonly shape: BranchShape; readonly isUnitTransfer: boolean }
		>()

		for (const rid of memberRules) {
			const r = ir.rules[rid]
			if (r === undefined) continue
			for (const bid of r.branches) {
				const b = ir.branches[bid]
				if (b === undefined) continue
				if (b.branchTag !== null) {
					branchTags.add(b.branchTag)
					hasForbidTags = true
				}
				const len = b.items.length
				const first = b.items[0]
				const last = b.items[len - 1]
				const isUnitTransfer =
					len === 1 &&
					first !== undefined &&
					first.tag === "Ref" &&
					memberSet.has(first.rule) &&
					b.prec === null
				const hasLeft =
					len >= 2 && first !== undefined && first.tag === "Ref" && memberSet.has(first.rule)
				const hasRight =
					len >= 2 && last !== undefined && last.tag === "Ref" && memberSet.has(last.rule)
				const shape: BranchShape =
					hasLeft && hasRight ? "infix" : hasRight ? "prefix" : hasLeft ? "postfix" : "closed"
				branchShapes.set(bid, { shape, isUnitTransfer })

				if (b.prec !== null) {
					hasAnyPrec = true
					if (shape === "closed") {
						problems.push({
							_tag: "PrecOnClosedBranch",
							rule: r.name,
							branch: b.sourceBranchIndex
						})
						hasPrecErrors = true
					}
					switch (b.prec.tag) {
						case "Numeric": {
							hasNumeric = true
							if (!Number.isFinite(b.prec.level)) {
								problems.push({
									_tag: "PrecLevelNotFinite",
									rule: r.name,
									branch: b.sourceBranchIndex
								})
								hasPrecErrors = true
							} else {
								numericLevels.add(b.prec.level)
								const prevAssoc = numericAssocByLevel.get(b.prec.level)
								if (prevAssoc === undefined) {
									numericAssocByLevel.set(b.prec.level, b.prec.assoc)
								} else if (prevAssoc !== b.prec.assoc && !mixedAssocReported.has(b.prec.level)) {
									mixedAssocReported.add(b.prec.level)
									problems.push({
										_tag: "PrecMixedAssoc",
										rule: r.name,
										level: b.prec.level
									})
									hasPrecErrors = true
								}
							}
							if (shape === "prefix" && b.prec.assoc === "left") {
								problems.push({
									_tag: "PrecAssocShape",
									rule: r.name,
									branch: b.sourceBranchIndex,
									assoc: "left",
									shape: "prefix"
								})
								hasPrecErrors = true
							} else if (shape === "postfix" && b.prec.assoc === "right") {
								problems.push({
									_tag: "PrecAssocShape",
									rule: r.name,
									branch: b.sourceBranchIndex,
									assoc: "right",
									shape: "postfix"
								})
								hasPrecErrors = true
							}
							break
						}
						case "Group":
							hasGroup = true
							break
						case "Asymmetric": {
							hasAsymmetric = true
							if (typeof b.prec.left === "number") {
								hasNumeric = true
								if (!Number.isFinite(b.prec.left)) {
									problems.push({
										_tag: "PrecLevelNotFinite",
										rule: r.name,
										branch: b.sourceBranchIndex
									})
									hasPrecErrors = true
								} else {
									numericLevels.add(b.prec.left)
								}
							} else {
								hasGroup = true
							}
							if (typeof b.prec.right === "number") {
								hasNumeric = true
								if (!Number.isFinite(b.prec.right)) {
									problems.push({
										_tag: "PrecLevelNotFinite",
										rule: r.name,
										branch: b.sourceBranchIndex
									})
									hasPrecErrors = true
								} else {
									numericLevels.add(b.prec.right)
								}
							} else {
								hasGroup = true
							}
							break
						}
						default:
							assertNever(b.prec)
					}
				}
			}
		}

		// Check UnannotatedOperatorBranch in operator cliques
		if (hasAnyPrec) {
			for (const rid of memberRules) {
				const r = ir.rules[rid]
				if (r === undefined) continue
				for (const bid of r.branches) {
					const b = ir.branches[bid]
					if (b === undefined) continue
					const info = branchShapes.get(bid)
					if (info !== undefined && info.shape !== "closed" && b.prec === null) {
						problems.push({
							_tag: "UnannotatedOperatorBranch",
							rule: r.name,
							branch: b.sourceBranchIndex
						})
						hasPrecErrors = true
					}
				}
			}
		}

		// Check PrecMixedNumericAndDag
		if (hasNumeric && (dagSpec !== null || hasGroup)) {
			problems.push({ _tag: "PrecMixedNumericAndDag", rule: dagOwnerName })
			hasPrecErrors = true
		}

		// Build resolved groups (either from DAG spec or from sorted numeric levels)
		const groupByName = new Map<string, ResolvedGroup>()
		let hasAmbiguousIncomparable = false

		if (dagSpec !== null) {
			const groupNames = Object.keys(dagSpec.groups)
			const groupSet = new Set(groupNames)
			const edges = new Map<string, readonly string[]>()
			for (const gName of groupNames) {
				const gSpec = dagSpec.groups[gName]
				const tighter = gSpec?.tighterThan ?? []
				const validTargets: string[] = []
				for (const t of tighter) {
					if (!groupSet.has(t)) {
						problems.push({ _tag: "PrecUnknownGroup", rule: dagOwnerName, group: t })
						hasPrecErrors = true
					} else {
						validTargets.push(t)
					}
				}
				edges.set(gName, validTargets)
			}

			const cycles = findDagCycles(groupNames, edges)
			for (const cycle of cycles) {
				problems.push({ _tag: "PrecDagCycle", rule: dagOwnerName, cycle })
				hasPrecErrors = true
			}

			// Compute transitive closure (only meaningful when acyclic)
			const n = groupNames.length
			const nameToBit = new Map<string, bigint>()
			for (let i = 0; i < n; i++) {
				const nm = groupNames[i]
				if (nm !== undefined) nameToBit.set(nm, 1n << BigInt(i))
			}

			const reachableLooser = new Map<string, bigint>()
			if (cycles.length === 0) {
				for (const gName of groupNames) {
					let mask = 0n
					const visited = new Set<string>()
					const queue: string[] = [...(edges.get(gName) ?? [])]
					let qh = 0
					while (qh < queue.length) {
						const cur = queue[qh++]
						if (cur === undefined || visited.has(cur)) continue
						visited.add(cur)
						const b = nameToBit.get(cur)
						if (b !== undefined) mask |= b
						for (const nxt of edges.get(cur) ?? []) {
							if (!visited.has(nxt)) queue.push(nxt)
						}
					}
					reachableLooser.set(gName, mask)
				}
			}

			const incomparableMode = dagSpec.incomparable ?? "reject"
			for (let i = 0; i < n; i++) {
				const gName = groupNames[i]
				if (gName === undefined) continue
				const gSpec = dagSpec.groups[gName]
				const assoc = gSpec?.assoc ?? "nonAssoc"
				const bit = 1n << BigInt(i)
				const looserMask = reachableLooser.get(gName) ?? 0n
				let incompMask = 0n
				for (let j = 0; j < n; j++) {
					if (j === i) continue
					const otherName = groupNames[j]
					if (otherName === undefined) continue
					const otherBit = 1n << BigInt(j)
					const otherLooser = reachableLooser.get(otherName) ?? 0n
					const iTighterThanJ = (looserMask & otherBit) !== 0n
					const jTighterThanI = (otherLooser & bit) !== 0n
					if (!iTighterThanJ && !jTighterThanI) {
						if (incomparableMode === "reject") {
							incompMask |= otherBit
						} else {
							hasAmbiguousIncomparable = true
						}
					}
				}
				groupByName.set(gName, {
					index: i,
					name: gName,
					assoc,
					bit,
					looserMask,
					incompMask
				})
			}

			// Validate branch group references & PrecAssocShape for DAG branches
			for (const rid of memberRules) {
				const r = ir.rules[rid]
				if (r === undefined) continue
				for (const bid of r.branches) {
					const b = ir.branches[bid]
					if (b === undefined || b.prec === null) continue
					const shape = branchShapes.get(bid)?.shape ?? "closed"
					if (b.prec.tag === "Group") {
						const grp = groupByName.get(b.prec.group)
						if (grp === undefined) {
							problems.push({ _tag: "PrecUnknownGroup", rule: r.name, group: b.prec.group })
							hasPrecErrors = true
						} else {
							if (shape === "prefix" && grp.assoc === "left") {
								problems.push({
									_tag: "PrecAssocShape",
									rule: r.name,
									branch: b.sourceBranchIndex,
									assoc: "left",
									shape: "prefix"
								})
								hasPrecErrors = true
							} else if (shape === "postfix" && grp.assoc === "right") {
								problems.push({
									_tag: "PrecAssocShape",
									rule: r.name,
									branch: b.sourceBranchIndex,
									assoc: "right",
									shape: "postfix"
								})
								hasPrecErrors = true
							}
						}
					} else if (b.prec.tag === "Asymmetric") {
						if (typeof b.prec.left === "string" && !groupByName.has(b.prec.left)) {
							problems.push({ _tag: "PrecUnknownGroup", rule: r.name, group: b.prec.left })
							hasPrecErrors = true
						}
						if (typeof b.prec.right === "string" && !groupByName.has(b.prec.right)) {
							problems.push({ _tag: "PrecUnknownGroup", rule: r.name, group: b.prec.right })
							hasPrecErrors = true
						}
					}
				}
			}
		} else if (hasGroup) {
			// Named group used without any Precedence DAG specification
			for (const rid of memberRules) {
				const r = ir.rules[rid]
				if (r === undefined) continue
				for (const bid of r.branches) {
					const b = ir.branches[bid]
					if (b === undefined || b.prec === null) continue
					if (b.prec.tag === "Group") {
						problems.push({ _tag: "PrecUnknownGroup", rule: r.name, group: b.prec.group })
						hasPrecErrors = true
					} else if (b.prec.tag === "Asymmetric") {
						if (typeof b.prec.left === "string") {
							problems.push({ _tag: "PrecUnknownGroup", rule: r.name, group: b.prec.left })
							hasPrecErrors = true
						}
						if (typeof b.prec.right === "string") {
							problems.push({ _tag: "PrecUnknownGroup", rule: r.name, group: b.prec.right })
							hasPrecErrors = true
						}
					}
				}
			}
		} else if (hasNumeric) {
			const sortedLevels = [...numericLevels].toSorted((a, b) => a - b)
			for (let i = 0; i < sortedLevels.length; i++) {
				const lvl = sortedLevels[i]
				if (lvl === undefined) continue
				const key = String(lvl)
				const bit = 1n << BigInt(i)
				const looserMask = bit - 1n
				const assoc = numericAssocByLevel.get(lvl) ?? "nonAssoc"
				groupByName.set(key, {
					index: i,
					name: key,
					assoc,
					bit,
					looserMask,
					incompMask: 0n
				})
			}
		}

		// Assign bit indices for forbidTopMask (both DAG group names and branchTags) and tagBit (branchTags)
		const topBitByName = new Map<string, bigint>()
		let nextTopBit = 0n
		if (dagSpec !== null) {
			for (const gName of groupByName.keys()) {
				topBitByName.set(gName, 1n << nextTopBit)
				nextTopBit++
			}
		}
		const tagBitByName = new Map<string, bigint>()
		let nextTagBit = 0n
		for (const tag of branchTags) {
			tagBitByName.set(tag, 1n << nextTagBit)
			nextTagBit++
			if (!topBitByName.has(tag)) {
				topBitByName.set(tag, 1n << nextTopBit)
				nextTopBit++
			}
		}

		// Resolve per-branch precedence descriptors
		const branchPrec = new Map<BranchId, ResolvedBranchPrec>()
		for (const rid of memberRules) {
			const r = ir.rules[rid]
			if (r === undefined) continue
			for (const bid of r.branches) {
				const b = ir.branches[bid]
				if (b === undefined) continue
				const info = branchShapes.get(bid) ?? { shape: "closed" as const, isUnitTransfer: false }
				let lGroup: ResolvedGroup | null = null
				let rGroup: ResolvedGroup | null = null
				let assocL: "left" | "right" | "nonAssoc" = "nonAssoc"
				let assocR: "left" | "right" | "nonAssoc" = "nonAssoc"
				let topBits = 0n
				const tagBit = b.branchTag !== null ? (tagBitByName.get(b.branchTag) ?? 0n) : 0n
				if (b.branchTag !== null) {
					topBits |= topBitByName.get(b.branchTag) ?? 0n
				}

				if (b.prec !== null) {
					switch (b.prec.tag) {
						case "Numeric": {
							const grp = groupByName.get(String(b.prec.level)) ?? null
							lGroup = grp
							rGroup = grp
							assocL = b.prec.assoc
							assocR = b.prec.assoc
							break
						}
						case "Group": {
							const grp = groupByName.get(b.prec.group) ?? null
							lGroup = grp
							rGroup = grp
							assocL = grp?.assoc ?? "nonAssoc"
							assocR = grp?.assoc ?? "nonAssoc"
							topBits |= topBitByName.get(b.prec.group) ?? 0n
							break
						}
						case "Asymmetric": {
							const lKey = typeof b.prec.left === "number" ? String(b.prec.left) : b.prec.left
							const rKey = typeof b.prec.right === "number" ? String(b.prec.right) : b.prec.right
							lGroup = groupByName.get(lKey) ?? null
							rGroup = groupByName.get(rKey) ?? null
							assocL = lGroup?.assoc ?? "nonAssoc"
							assocR = rGroup?.assoc ?? "nonAssoc"
							if (typeof b.prec.left === "string") {
								topBits |= topBitByName.get(b.prec.left) ?? 0n
							}
							if (typeof b.prec.right === "string") {
								topBits |= topBitByName.get(b.prec.right) ?? 0n
							}
							break
						}
						default:
							assertNever(b.prec)
					}
				}

				branchPrec.set(bid, {
					shape: info.shape,
					isUnitTransfer: info.isUnitTransfer,
					lGroup,
					rGroup,
					assocL,
					assocR,
					topBits,
					tagBit
				})
			}
		}

		const zeroKey = precStateKey(ZERO_STATE)
		const stateIndexByKey = new Map<string, number>()
		stateIndexByKey.set(zeroKey, 0)

		const groupInfo: StateGroupInfo = {
			id: cIdx,
			memberRules,
			memberSet,
			isOperator: hasAnyPrec,
			hasAsymmetric,
			hasAmbiguousIncomparable,
			hasForbidTags,
			groupByName,
			tagBitByName,
			topBitByName,
			branchPrec,
			states: [ZERO_STATE],
			stateIndexByKey
		}
		stateGroups.push(groupInfo)
		for (const rid of memberRules) {
			ruleToStateGroup.set(rid, groupInfo)
		}
	}

	// 3. Validate all `refOpts.forbid` tags across the entire grammar
	for (const r of ir.rules) {
		const ownerName = ir.rules[r.owner]?.name ?? r.name
		for (const bid of r.branches) {
			const b = ir.branches[bid]
			if (b === undefined) continue
			for (const item of b.items) {
				if (item.tag !== "Ref" || item.refOpts === null || item.refOpts.forbid === undefined) {
					continue
				}
				const targetRule = ir.rules[item.rule]
				const targetName = targetRule?.name ?? "<unknown>"
				const targetGroup = ruleToStateGroup.get(item.rule)
				for (const tag of item.refOpts.forbid) {
					const known =
						targetGroup !== undefined &&
						(targetGroup.topBitByName.has(tag) || targetGroup.tagBitByName.has(tag))
					if (!known) {
						problems.push({
							_tag: "UnknownForbidTag",
							from: ownerName,
							target: targetName,
							tag
						})
						hasPrecErrors = true
					}
				}
			}
		}
	}

	if (hasPrecErrors) {
		return emptyPrecedenceResult(ir, problems)
	}

	// 4. Build reachable PrecState automaton via BFS worklist
	let totalAllocatedStates = ir.rules.length // each rule starts with state 0
	let overflowed = false

	function internState(group: StateGroupInfo, data: PrecStateData): number {
		const key = precStateKey(data)
		const existing = group.stateIndexByKey.get(key)
		if (existing !== undefined) return existing
		if (totalAllocatedStates + group.memberRules.length > MAX_STATES) {
			overflowed = true
			return 0
		}
		const idx = group.states.length
		group.states.push(data)
		group.stateIndexByKey.set(key, idx)
		totalAllocatedStates += group.memberRules.length
		return idx
	}

	function computeNextState(
		callerRule: RuleId,
		callerState: PrecStateData,
		branch: RawBranch,
		itemIdx: number,
		targetRule: RuleId,
		refOpts: RefOptions | null
	): PrecStateData {
		const targetGroup = ruleToStateGroup.get(targetRule)
		if (targetGroup === undefined) return ZERO_STATE

		const refMasks = computeRefOptMasks(targetGroup, refOpts)
		const callerGroup = ruleToStateGroup.get(callerRule)
		const sameGroup = callerGroup !== undefined && callerGroup.id === targetGroup.id

		if (!sameGroup) {
			return {
				lMask: refMasks.deepLeftGroup,
				rMask: refMasks.deepRightGroup,
				noPrefixMask: 0n,
				noPostfixMask: 0n,
				forbidTopMask: refMasks.shallowTop,
				deepLeftTagMask: refMasks.deepLeftTag,
				deepRightTagMask: refMasks.deepRightTag
			}
		}

		const bp = callerGroup.branchPrec.get(branch.id)
		if (bp === undefined) return ZERO_STATE

		// Unit clique transfer (e.g. Expr -> LetExpr) propagates all bounds unchanged.
		if (bp.isUnitTransfer) {
			return {
				lMask: callerState.lMask | refMasks.deepLeftGroup,
				rMask: callerState.rMask | refMasks.deepRightGroup,
				noPrefixMask: callerState.noPrefixMask,
				noPostfixMask: callerState.noPostfixMask,
				forbidTopMask: callerState.forbidTopMask | refMasks.shallowTop,
				deepLeftTagMask: callerState.deepLeftTagMask | refMasks.deepLeftTag,
				deepRightTagMask: callerState.deepRightTagMask | refMasks.deepRightTag
			}
		}

		const isLeftCorner = itemIdx === 0 && (bp.shape === "infix" || bp.shape === "postfix")
		const isRightCorner =
			itemIdx === branch.items.length - 1 && (bp.shape === "infix" || bp.shape === "prefix")

		if (isLeftCorner && bp.lGroup !== null) {
			const pL = bp.lGroup
			const rMask =
				pL.looserMask |
				pL.incompMask |
				(bp.assocL !== "left" ? pL.bit : 0n) |
				refMasks.deepRightGroup
			const noPostfixMask = bp.shape === "postfix" && bp.assocL === "nonAssoc" ? pL.bit : 0n
			return {
				lMask: callerState.lMask | refMasks.deepLeftGroup,
				rMask,
				noPrefixMask: 0n,
				noPostfixMask,
				forbidTopMask: refMasks.shallowTop,
				deepLeftTagMask: callerState.deepLeftTagMask | refMasks.deepLeftTag,
				deepRightTagMask: refMasks.deepRightTag
			}
		}

		if (isRightCorner && bp.rGroup !== null) {
			const pR = bp.rGroup
			const lMask =
				pR.looserMask |
				pR.incompMask |
				(bp.assocR !== "right" ? pR.bit : 0n) |
				refMasks.deepLeftGroup
			const noPrefixMask = bp.shape === "prefix" && bp.assocR === "nonAssoc" ? pR.bit : 0n
			return {
				lMask,
				rMask: callerState.rMask | refMasks.deepRightGroup,
				noPrefixMask,
				noPostfixMask: 0n,
				forbidTopMask: refMasks.shallowTop,
				deepLeftTagMask: refMasks.deepLeftTag,
				deepRightTagMask: callerState.deepRightTagMask | refMasks.deepRightTag
			}
		}

		// Non-operator same-rule deepLeft / deepRight tag propagation along open spine (e.g. dangling-else)
		const len = branch.items.length
		const propagateLeftTag =
			!callerGroup.isOperator && len >= 2 && itemIdx === 0 ? callerState.deepLeftTagMask : 0n
		const propagateRightTag =
			!callerGroup.isOperator && len >= 2 && itemIdx === len - 1 ? callerState.deepRightTagMask : 0n

		return {
			lMask: refMasks.deepLeftGroup,
			rMask: refMasks.deepRightGroup,
			noPrefixMask: 0n,
			noPostfixMask: 0n,
			forbidTopMask: refMasks.shallowTop,
			deepLeftTagMask: propagateLeftTag | refMasks.deepLeftTag,
			deepRightTagMask: propagateRightTag | refMasks.deepRightTag
		}
	}

	// Seed external forbid states into target state groups
	for (const r of ir.rules) {
		const callerGroup = ruleToStateGroup.get(r.id)
		for (const bid of r.branches) {
			const b = ir.branches[bid]
			if (b === undefined) continue
			for (let i = 0; i < b.items.length; i++) {
				const item = b.items[i]
				if (item === undefined || item.tag !== "Ref") continue
				const targetGroup = ruleToStateGroup.get(item.rule)
				if (targetGroup === undefined) continue
				if (callerGroup === undefined || callerGroup.id !== targetGroup.id) {
					const next = computeNextState(r.id, ZERO_STATE, b, i, item.rule, item.refOpts)
					internState(targetGroup, next)
				}
			}
		}
	}

	// Expand reachable states inside every state group to a fixpoint
	for (const group of stateGroups) {
		let sIdx = 0
		while (sIdx < group.states.length && !overflowed) {
			const curState = group.states[sIdx]
			sIdx++
			if (curState === undefined) continue
			for (const rid of group.memberRules) {
				const r = ir.rules[rid]
				if (r === undefined) continue
				for (const bid of r.branches) {
					const b = ir.branches[bid]
					if (b === undefined) continue
					const bp = group.branchPrec.get(bid)
					if (bp !== undefined && !isBranchAdmitted(curState, bp)) continue
					for (let i = 0; i < b.items.length; i++) {
						const item = b.items[i]
						if (item === undefined || item.tag !== "Ref") continue
						const targetGroup = ruleToStateGroup.get(item.rule)
						if (targetGroup === undefined) continue
						const next = computeNextState(rid, curState, b, i, item.rule, item.refOpts)
						internState(targetGroup, next)
						if (overflowed) break
					}
					if (overflowed) break
				}
				if (overflowed) break
			}
		}
	}

	if (overflowed) {
		problems.push({ _tag: "GrammarTooLarge", slots: 0, states: totalAllocatedStates })
		return emptyPrecedenceResult(ir, problems)
	}

	// 5. Pack dense ruleState indexing, admitted tables, and deduplicated transition sites
	const numRules = ir.rules.length
	const ruleStateCount = new Int32Array(numRules)
	const ruleStateOffset = new Int32Array(numRules)
	let totalRuleStates = 0
	for (let r = 0; r < numRules; r++) {
		const grp = ruleToStateGroup.get(r)
		const count = grp !== undefined ? grp.states.length : 1
		ruleStateCount[r] = count
		ruleStateOffset[r] = totalRuleStates
		totalRuleStates += count
	}

	const rsRule = new Int32Array(totalRuleStates)
	const rsLocalState = new Int32Array(totalRuleStates)
	const rsLabel: string[] = Array.from({ length: totalRuleStates }, () => "")
	const admitted: (readonly BranchId[])[] = Array.from({ length: totalRuleStates }, () => [])

	for (let r = 0; r < numRules; r++) {
		const rule = ir.rules[r]
		if (rule === undefined) continue
		const grp = ruleToStateGroup.get(r)
		const offset = ruleStateOffset[r] ?? 0
		const count = ruleStateCount[r] ?? 1
		for (let s = 0; s < count; s++) {
			const rsId = offset + s
			rsRule[rsId] = r
			rsLocalState[rsId] = s
			rsLabel[rsId] = s === 0 ? "" : `s${s}`
			if (grp === undefined) {
				admitted[rsId] = rule.branches
			} else {
				const st = grp.states[s] ?? ZERO_STATE
				const adm: BranchId[] = []
				for (const bid of rule.branches) {
					const bp = grp.branchPrec.get(bid)
					if (bp === undefined || isBranchAdmitted(st, bp)) {
						adm.push(bid)
					}
				}
				admitted[rsId] = adm
			}
		}
	}

	const transitions: Int32Array[] = []
	const transDedup = new Map<string, number>()

	function internTransitionTable(table: Int32Array): number {
		let allZero = true
		for (let i = 0; i < table.length; i++) {
			if (table[i] !== 0) {
				allZero = false
				break
			}
		}
		if (allZero) return -1
		const key = table.join(",")
		const existing = transDedup.get(key)
		if (existing !== undefined) return existing
		const site = transitions.length
		transitions.push(table)
		transDedup.set(key, site)
		return site
	}

	const itemSites: (readonly number[])[] = Array.from({ length: ir.branches.length }, () => [])
	for (let bid = 0; bid < ir.branches.length; bid++) {
		const b = ir.branches[bid]
		if (b === undefined) {
			itemSites[bid] = []
			continue
		}
		const callerGroup = ruleToStateGroup.get(b.rule)
		const callerCount = ruleStateCount[b.rule] ?? 1
		const sites: number[] = Array.from({ length: b.items.length }, () => -1)

		for (let i = 0; i < b.items.length; i++) {
			const item = b.items[i]
			if (item === undefined || item.tag !== "Ref") continue
			const targetGroup = ruleToStateGroup.get(item.rule)
			if (targetGroup === undefined || targetGroup.states.length <= 1) {
				sites[i] = -1
				continue
			}
			const table = new Int32Array(callerCount)
			for (let s = 0; s < callerCount; s++) {
				const callerState = callerGroup?.states[s] ?? ZERO_STATE
				const bp = callerGroup?.branchPrec.get(bid)
				if (bp !== undefined && !isBranchAdmitted(callerState, bp)) {
					table[s] = 0
					continue
				}
				const next = computeNextState(b.rule, callerState, b, i, item.rule, item.refOpts)
				const targetIdx = targetGroup.stateIndexByKey.get(precStateKey(next)) ?? 0
				table[s] = targetIdx
			}
			sites[i] = internTransitionTable(table)
		}
		itemSites[bid] = sites
	}

	// Build RulePrecMeta for Pratt certification and toLark()
	// Also prune dead unit clique-transfer branches (e.g. Expr -> LetExpr in a state where LetExpr
	// has 0 productive derivations due to inherited precedence bounds while (LetExpr, 0) IS productive).
	const hasMultiRuleClique = stateGroups.some((g) => g.memberRules.length > 1)
	if (hasMultiRuleClique) {
		const computeProductive = (curAdmitted: readonly (readonly BranchId[])[]): Uint8Array => {
			const prod = new Uint8Array(totalRuleStates)
			let changed = true
			while (changed) {
				changed = false
				for (let rsId = 0; rsId < totalRuleStates; rsId++) {
					if (prod[rsId] === 1) continue
					const localState = rsLocalState[rsId] ?? 0
					for (const bid of curAdmitted[rsId] ?? []) {
						const b: RawBranch | undefined = ir.branches[bid]
						if (b === undefined) continue
						const sites = itemSites[bid]
						let ok = true
						for (let i = 0; i < b.items.length; i++) {
							const item: RawItem | undefined = b.items[i]
							if (item === undefined || item.tag === "Tok") continue
							const site = sites?.[i] ?? -1
							const childLocal = site < 0 ? 0 : (transitions[site]?.[localState] ?? 0)
							const childRs = (ruleStateOffset[item.rule] ?? 0) + childLocal
							if (prod[childRs] === 0) {
								ok = false
								break
							}
						}
						if (ok) {
							prod[rsId] = 1
							changed = true
							break
						}
					}
				}
			}
			return prod
		}

		let pruned = true
		while (pruned) {
			pruned = false
			const prod = computeProductive(admitted)
			for (let rsId = 0; rsId < totalRuleStates; rsId++) {
				const rid = rsRule[rsId] ?? 0
				const localState = rsLocalState[rsId] ?? 0
				if (localState === 0) continue
				const grp = ruleToStateGroup.get(rid)
				if (grp === undefined || grp.memberRules.length <= 1) continue
				const curAdm = admitted[rsId] ?? []
				const filtered: BranchId[] = []
				let changedHere = false
				for (const bid of curAdm) {
					const bp = grp.branchPrec.get(bid)
					const b = ir.branches[bid]
					const item0 = b?.items[0]
					if (
						bp !== undefined &&
						bp.isUnitTransfer &&
						item0 !== undefined &&
						item0.tag === "Ref" &&
						item0.refOpts === null
					) {
						const site = itemSites[bid]?.[0] ?? -1
						const childLocal = site < 0 ? 0 : (transitions[site]?.[localState] ?? 0)
						const childRs = (ruleStateOffset[item0.rule] ?? 0) + childLocal
						const childRs0 = ruleStateOffset[item0.rule] ?? 0
						if (childLocal > 0 && prod[childRs] === 0 && prod[childRs0] === 1) {
							changedHere = true
							continue
						}
					}
					filtered.push(bid)
				}
				if (changedHere) {
					admitted[rsId] = filtered
					pruned = true
				}
			}
		}
	}

	const rulePrecMeta = new Map<RuleId, RulePrecMeta>()
	for (const group of stateGroups) {
		for (const rid of group.memberRules) {
			const r = ir.rules[rid]
			if (r === undefined) continue
			const bMetaMap = new Map<BranchId, BranchPrecMeta>()
			for (const bid of r.branches) {
				const b = ir.branches[bid]
				const bp = group.branchPrec.get(bid)
				const sites = itemSites[bid]
				if (b === undefined || bp === undefined) continue
				const leftSite = bp.shape === "infix" || bp.shape === "postfix" ? (sites?.[0] ?? -1) : -1
				const rightSite =
					bp.shape === "infix" || bp.shape === "prefix" ? (sites?.[b.items.length - 1] ?? -1) : -1
				bMetaMap.set(bid, {
					shape: bp.shape,
					lGroupBit: bp.lGroup?.bit ?? 0n,
					rGroupBit: bp.rGroup?.bit ?? 0n,
					leftSite,
					rightSite
				})
			}
			rulePrecMeta.set(rid, {
				isOperator: group.isOperator,
				isCliqueMember: group.memberRules.length > 1,
				cliqueSize: group.memberRules.length,
				hasAsymmetric: group.hasAsymmetric,
				hasAmbiguousIncomparable: group.hasAmbiguousIncomparable,
				hasForbidTags: group.hasForbidTags,
				states: group.states,
				branchMeta: bMetaMap
			})
		}
	}

	return {
		problems,
		ruleStateCount,
		ruleStateOffset,
		totalRuleStates,
		rsRule,
		rsLocalState,
		rsLabel,
		itemSites,
		transitions,
		admitted,
		rulePrecMeta
	}
}
