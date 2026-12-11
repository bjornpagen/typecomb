import type { CompiledIR, KindId } from "../compile/ir.ts"
import type { ErrorContext, Expectation, Token } from "../errors.ts"
import { recoverKind } from "../internal/erased.ts"
import type { TokenLog } from "../token-log.ts"
import type { FrontierItem, GssNode, LiveStateImpl, NontermNode } from "./structures.ts"

const RAW_VISIBLE = "\0raw:v"
const RAW_HIDDEN = "\0raw:h"

function encodeOutLabel(label: string | null, hidden: boolean): string {
	if (label === null) return hidden ? RAW_HIDDEN : RAW_VISIBLE
	return hidden ? `h:${label}` : `v:${label}`
}

function isHiddenEntry(encoded: string): boolean {
	return encoded === RAW_HIDDEN || encoded.startsWith("h:")
}

function decodeLabel(encoded: string): string | null {
	if (encoded === RAW_VISIBLE || encoded === RAW_HIDDEN) return null
	return encoded.slice(2)
}

export function buildLabelOrder(ir: CompiledIR): ReadonlyMap<string, number> {
	const order = new Map<string, number>()
	for (let r = 0; r < ir.rules.length; r += 1) {
		const rule = ir.rules[r]
		if (rule !== undefined && rule.label !== null && !order.has(rule.label)) {
			order.set(rule.label, r)
		}
	}
	return order
}

export function buildTokenExpectation<K extends string>(
	ir: CompiledIR,
	kindId: KindId
): Expectation<K> {
	const meta = ir.tokens.parseTokens[kindId]
	if (meta === undefined) {
		return { _tag: "Token", kind: recoverKind<K>("") }
	}
	const kind = recoverKind<K>(meta.name)
	return meta.display !== undefined
		? { _tag: "Token", kind, display: meta.display }
		: { _tag: "Token", kind }
}

export function formatSortedExpectations<K extends string>(
	ir: CompiledIR,
	visibleLabels: ReadonlySet<string>,
	visibleKinds: ReadonlySet<KindId>,
	hasEnd: boolean,
	hiddenLabels: ReadonlySet<string>,
	hiddenKinds: ReadonlySet<KindId>
): readonly Expectation<K>[] {
	const hasAnyVisible = visibleLabels.size > 0 || visibleKinds.size > 0 || hasEnd
	const labels = hasAnyVisible ? visibleLabels : hiddenLabels
	const kinds = hasAnyVisible ? visibleKinds : hiddenKinds

	const out: Expectation<K>[] = []

	if (labels.size > 0) {
		const order = buildLabelOrder(ir)
		const sortedLabels = [...labels].toSorted((a, b) => {
			const oa = order.get(a) ?? 0x7fffffff
			const ob = order.get(b) ?? 0x7fffffff
			return oa - ob || (a < b ? -1 : a > b ? 1 : 0)
		})
		for (const lbl of sortedLabels) {
			out.push({ _tag: "Label", label: lbl })
		}
	}

	if (kinds.size > 0) {
		const sortedKinds = [...kinds].toSorted((a, b) => a - b)
		for (const kindId of sortedKinds) {
			out.push(buildTokenExpectation<K>(ir, kindId))
		}
	}

	if (hasEnd) {
		out.push({ _tag: "End" })
	}

	return out
}

/**
 * Returns all raw token kind IDs expected by a frontier (including hidden tokens),
 * sorted in declaration order. Used by `recover/` (§10.2, §11.3).
 */
export function expectedKinds(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>
): readonly KindId[] {
	const kinds: KindId[] = []
	for (const [kindId, items] of frontier) {
		if (items.length > 0) {
			kinds.push(kindId)
		}
	}
	kinds.sort((a, b) => a - b)
	return kinds
}

/**
 * Cycle-safe iterative reverse-propagation `expected()` algorithm (§10.1–§10.2).
 * Handles direct and mutual left-recursion cycles in O(|E_j| * |labels_j|) with zero recursion
 * and zero raw-token leakage past labels.
 */
export function computeExpected<K extends string>(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>,
	accept: NontermNode | null,
	root: GssNode | null,
	pos: number,
	ir: CompiledIR
): readonly Expectation<K>[] {
	// 1. Collect the `startPos === pos` GSS subgraph reachable from frontier items
	const subNodes = new Map<number, GssNode>()
	const revEdges = new Map<number, GssNode[]>()
	const exitNodes = new Set<number>()
	const exitHiddenMap = new Map<number, boolean>()
	const bfsQueue: GssNode[] = []

	for (const items of frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			const g = it.gss
			if (g.startPos === pos && !subNodes.has(g.id)) {
				subNodes.set(g.id, g)
				bfsQueue.push(g)
			}
		}
	}

	let bfsHead = 0
	while (bfsHead < bfsQueue.length) {
		const g = bfsQueue[bfsHead++]
		if (g === undefined) continue

		let isExit = g === root || g.edges.length === 0
		let exitViaVisibleParent = isExit
		let exitViaHiddenParent = false

		for (let i = 0; i < g.edges.length; i += 1) {
			const e = g.edges[i]
			if (e === undefined) continue
			const p = e.parent
			if (p.startPos < pos) {
				isExit = true
				const pRule = ir.rules[p.rule]
				if (pRule !== undefined && pRule.hidden) {
					exitViaHiddenParent = true
				} else {
					exitViaVisibleParent = true
				}
			} else {
				let rev = revEdges.get(p.id)
				if (rev === undefined) {
					rev = []
					revEdges.set(p.id, rev)
				}
				rev.push(g)
				if (!subNodes.has(p.id)) {
					subNodes.set(p.id, p)
					bfsQueue.push(p)
				}
			}
		}

		if (isExit) {
			exitNodes.add(g.id)
			// Only hidden on exit if all exit paths went through a hidden parent (no visible exit path)
			exitHiddenMap.set(g.id, !exitViaVisibleParent && exitViaHiddenParent)
		}
	}

	// 2. Seed exit nodes and iteratively reverse-propagate `(label, hidden)` pairs to fixpoint
	const outLabels = new Map<number, Set<string>>()
	const propQueue: GssNode[] = []
	const inPropQueue = new Set<number>()

	for (const gId of exitNodes) {
		const g = subNodes.get(gId)
		if (g === undefined) continue
		const rule = ir.rules[g.rule]
		const lbl = rule?.label ?? null
		const hidden = (rule?.hidden ?? false) || (exitHiddenMap.get(gId) ?? false)
		const set = new Set<string>()
		set.add(encodeOutLabel(lbl, hidden))
		outLabels.set(gId, set)
		propQueue.push(g)
		inPropQueue.add(gId)
	}

	let propHead = 0
	while (propHead < propQueue.length) {
		const parent = propQueue[propHead++]
		if (parent === undefined) continue
		inPropQueue.delete(parent.id)

		const parentSet = outLabels.get(parent.id)
		if (parentSet === undefined) continue
		const children = revEdges.get(parent.id)
		if (children === undefined) continue

		for (let i = 0; i < children.length; i += 1) {
			const child = children[i]
			if (child === undefined) continue
			const childRule = ir.rules[child.rule]
			const childLbl = childRule?.label ?? null
			const childSelfHidden = childRule?.hidden ?? false

			let childSet = outLabels.get(child.id)
			if (childSet === undefined) {
				childSet = new Set<string>()
				outLabels.set(child.id, childSet)
			}

			let changed = false
			for (const entry of parentSet) {
				const pHidden = isHiddenEntry(entry)
				const pLabel = decodeLabel(entry)
				const nextLabel = pLabel !== null ? pLabel : childLbl
				const nextHidden = pHidden || childSelfHidden
				const encoded = encodeOutLabel(nextLabel, nextHidden)
				if (!childSet.has(encoded)) {
					childSet.add(encoded)
					changed = true
				}
			}

			if (changed && !inPropQueue.has(child.id)) {
				inPropQueue.add(child.id)
				propQueue.push(child)
			}
		}
	}

	// 3. Emit expectations from frontier items and `accept`
	const visibleLabels = new Set<string>()
	const visibleKinds = new Set<KindId>()
	const hiddenLabels = new Set<string>()
	const hiddenKinds = new Set<KindId>()

	for (const [kindId, items] of frontier) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			const g = it.gss
			const rule = ir.rules[g.rule]
			if (g.startPos < pos) {
				if (rule !== undefined && rule.hidden) {
					hiddenKinds.add(kindId)
				} else {
					visibleKinds.add(kindId)
				}
			} else {
				const labels = outLabels.get(g.id)
				if (labels === undefined) continue
				for (const entry of labels) {
					const isHid = isHiddenEntry(entry)
					const lbl = decodeLabel(entry)
					if (lbl !== null) {
						if (isHid) {
							hiddenLabels.add(lbl)
						} else {
							visibleLabels.add(lbl)
						}
					} else {
						if (isHid) {
							hiddenKinds.add(kindId)
						} else {
							visibleKinds.add(kindId)
						}
					}
				}
			}
		}
	}

	return formatSortedExpectations<K>(
		ir,
		visibleLabels,
		visibleKinds,
		accept !== null,
		hiddenLabels,
		hiddenKinds
	)
}

export function computeExpectedForState<K extends string>(
	state: LiveStateImpl
): readonly Expectation<K>[] {
	return computeExpected<K>(
		state.frontier,
		state.accept,
		state.session.root,
		state.pos,
		state.session.ir
	)
}

// ---- §10.3 Zero-happy-path-cost enclosing ErrorContext[] ----

const MAX_ERROR_CONTEXTS = 8

class MaxStartPosHeap {
	private readonly nodes: GssNode[] = []

	get size(): number {
		return this.nodes.length
	}

	push(node: GssNode): void {
		let idx = this.nodes.length
		this.nodes.push(node)
		while (idx > 0) {
			const parentIdx = (idx - 1) >>> 1
			const parent = this.nodes[parentIdx]
			if (parent === undefined) break
			if (
				node.startPos > parent.startPos ||
				(node.startPos === parent.startPos && node.id < parent.id)
			) {
				this.nodes[idx] = parent
				this.nodes[parentIdx] = node
				idx = parentIdx
			} else {
				break
			}
		}
	}

	pop(): GssNode | null {
		const len = this.nodes.length
		if (len === 0) return null
		const top = this.nodes[0] ?? null
		const last = this.nodes.pop()
		const newLen = len - 1
		if (newLen > 0 && last !== undefined) {
			this.nodes[0] = last
			let idx = 0
			while (true) {
				const left = (idx << 1) + 1
				const right = left + 1
				let best = idx
				let bestNode = this.nodes[idx]
				if (bestNode === undefined) break
				if (left < newLen) {
					const ln = this.nodes[left]
					if (
						ln !== undefined &&
						(ln.startPos > bestNode.startPos ||
							(ln.startPos === bestNode.startPos && ln.id < bestNode.id))
					) {
						best = left
						bestNode = ln
					}
				}
				if (right < newLen) {
					const rn = this.nodes[right]
					if (
						rn !== undefined &&
						(rn.startPos > bestNode.startPos ||
							(rn.startPos === bestNode.startPos && rn.id < bestNode.id))
					) {
						best = right
						bestNode = rn
					}
				}
				if (best === idx) break
				const cur = this.nodes[idx]
				if (cur !== undefined) {
					this.nodes[best] = cur
				}
				this.nodes[idx] = bestNode
				idx = best
			}
		}
		return top
	}
}

export type TokenStartOffsetSource = TokenLog<Token<string>> | readonly Token<string>[] | null

function readTokenStartOffset(source: TokenStartOffsetSource, tokenIdx: number): number | null {
	if (source === null || tokenIdx < 0 || tokenIdx >= source.length) return null
	if (Array.isArray(source)) {
		const tok = source[tokenIdx]
		return tok !== undefined ? tok.span.start : null
	}
	// Narrow via `get` method check for TokenLog
	if ("get" in source) {
		return source.get(tokenIdx).span.start
	}
	return null
}

/**
 * Extracts up to 8 enclosing open constructs (`a.startPos < pos`) sorted by `startPos` descending,
 * deduplicated by `(rule, startPos)` (§10.3).
 * Because every GSS edge satisfies `parent.startPos <= child.startPos`, max-`startPos` best-first
 * search finds the exact top-8 frames in O(1) even on 50,000-deep stacks.
 */
export function extractErrorContext(
	frontier: ReadonlyMap<KindId, readonly FrontierItem[]>,
	pos: number,
	tokens: TokenStartOffsetSource,
	ir: CompiledIR
): readonly ErrorContext[] {
	if (pos <= 0 || tokens === null) return []

	const visited = new Set<number>()
	const heap = new MaxStartPosHeap()

	for (const items of frontier.values()) {
		for (let i = 0; i < items.length; i += 1) {
			const it = items[i]
			if (it === undefined) continue
			if (!visited.has(it.gss.id)) {
				visited.add(it.gss.id)
				heap.push(it.gss)
			}
		}
	}

	const collected: {
		readonly rule: string
		readonly label: string | null
		readonly startPos: number
		readonly startOffset: number
		readonly ruleOrder: number
	}[] = []
	const seenKey = new Set<string>()
	let cutoffStartPos = -1

	while (heap.size > 0) {
		const g = heap.pop()
		if (g === null) break

		if (collected.length >= MAX_ERROR_CONTEXTS && g.startPos < cutoffStartPos) {
			break
		}

		if (g.startPos < pos) {
			const rule = ir.rules[g.rule]
			if (rule !== undefined && (rule.isUser || rule.label !== null)) {
				const key = `${rule.name}\0${g.startPos}`
				if (!seenKey.has(key)) {
					const startOffset = readTokenStartOffset(tokens, g.startPos)
					if (startOffset !== null) {
						seenKey.add(key)
						collected.push({
							rule: rule.name,
							label: rule.label,
							startPos: g.startPos,
							startOffset,
							ruleOrder: rule.owner
						})
						if (collected.length === MAX_ERROR_CONTEXTS) {
							cutoffStartPos = g.startPos
						}
					}
				}
			}
		}

		for (let i = 0; i < g.edges.length; i += 1) {
			const e = g.edges[i]
			if (e === undefined) continue
			const p = e.parent
			if (!visited.has(p.id)) {
				visited.add(p.id)
				heap.push(p)
			}
		}
	}

	collected.sort(
		(a, b) =>
			b.startPos - a.startPos ||
			a.ruleOrder - b.ruleOrder ||
			(a.rule < b.rule ? -1 : a.rule > b.rule ? 1 : 0)
	)

	const limit = collected.length < MAX_ERROR_CONTEXTS ? collected.length : MAX_ERROR_CONTEXTS
	const out: ErrorContext[] = []
	for (let i = 0; i < limit; i += 1) {
		const c = collected[i]
		if (c !== undefined) {
			out.push({ rule: c.rule, label: c.label, startOffset: c.startOffset })
		}
	}
	return out
}
