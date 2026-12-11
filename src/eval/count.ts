import type { CompiledIR } from "../compile/ir.ts"
import type { Forest, InterNode, NontermNode } from "../engine/structures.ts"
import {
	createVirtualIdCounter,
	getCanonicalNontermAlts,
	getSortedInterAlts,
	unrollLeoChainOutsideIn,
	type VirtualIdCounter
} from "./ambiguity.ts"

function satAdd(a: number, b: number, cap: number): number {
	const s = a + b
	return s >= cap ? cap : s
}

function satMul(a: number, b: number, cap: number): number {
	if (a === 0 || b === 0) return 0
	const p = a * b
	return p >= cap ? cap : p
}

interface CountFrame {
	readonly node: InterNode | NontermNode
	readonly children: readonly (InterNode | NontermNode)[]
	readonly altsInfo: readonly (
		| { readonly kind: "Packed"; readonly left: Forest | null; readonly right: Forest | null }
		| { readonly kind: "Leo"; readonly parts: readonly (Forest | null)[] }
	)[]
	childIdx: number
}

function countForestInternal(
	startNode: Forest | null,
	rootBoundaryId: number,
	stopAtUserRules: boolean,
	ir: CompiledIR,
	cap: number,
	virtualCounter: VirtualIdCounter,
	memo: Map<number, number>
): number {
	if (startNode === null || startNode.tag === "Leaf") return 1
	if (
		stopAtUserRules &&
		startNode.tag === "Nonterm" &&
		startNode.id !== rootBoundaryId &&
		(ir.rules[startNode.gss.rule]?.isUser ?? false)
	) {
		return 1
	}
	const cachedStart = memo.get(startNode.id)
	if (cachedStart !== undefined) return cachedStart

	const stack: CountFrame[] = []

	function readLeafOrBoundaryCount(n: Forest | null): number | null {
		if (n === null || n.tag === "Leaf") return 1
		if (
			stopAtUserRules &&
			n.tag === "Nonterm" &&
			n.id !== rootBoundaryId &&
			(ir.rules[n.gss.rule]?.isUser ?? false)
		) {
			return 1
		}
		const c = memo.get(n.id)
		return c !== undefined ? c : null
	}

	function pushNode(n: InterNode | NontermNode): void {
		const children: (InterNode | NontermNode)[] = []
		const altsInfo: CountFrame["altsInfo"][number][] = []

		if (n.tag === "Inter") {
			const alts = getSortedInterAlts(n, ir)
			for (let i = 0; i < alts.length; i += 1) {
				const alt = alts[i]
				if (alt === undefined) continue
				altsInfo.push({ kind: "Packed", left: alt.left, right: alt.right })
				if (alt.left !== null && readLeafOrBoundaryCount(alt.left) === null) {
					if (alt.left.tag !== "Leaf") children.push(alt.left)
				}
				if (alt.right !== null && readLeafOrBoundaryCount(alt.right) === null) {
					if (alt.right.tag !== "Leaf") children.push(alt.right)
				}
			}
		} else {
			const { alts } = getCanonicalNontermAlts(n, ir, virtualCounter)
			for (let i = 0; i < alts.length; i += 1) {
				const alt = alts[i]
				if (alt === undefined) continue
				if (alt.tag === "Packed") {
					altsInfo.push({ kind: "Packed", left: alt.left, right: alt.right })
					if (alt.left !== null && readLeafOrBoundaryCount(alt.left) === null) {
						if (alt.left.tag !== "Leaf") children.push(alt.left)
					}
					if (alt.right !== null && readLeafOrBoundaryCount(alt.right) === null) {
						if (alt.right.tag !== "Leaf") children.push(alt.right)
					}
				} else {
					const frames = unrollLeoChainOutsideIn(alt.chain)
					const parts: (Forest | null)[] = []
					let stoppedAtUser = false
					for (let k = 0; k < frames.length; k += 1) {
						const f = frames[k]
						if (f === undefined) continue
						if (stopAtUserRules && k > 0 && (ir.rules[f.gss.rule]?.isUser ?? false)) {
							stoppedAtUser = true
							break
						}
						if (f.left !== null) {
							parts.push(f.left)
							if (readLeafOrBoundaryCount(f.left) === null && f.left.tag !== "Leaf") {
								children.push(f.left)
							}
						}
					}
					if (!stoppedAtUser) {
						if (!stopAtUserRules || !(ir.rules[alt.tail.gss.rule]?.isUser ?? false)) {
							parts.push(alt.tail)
							if (readLeafOrBoundaryCount(alt.tail) === null) {
								children.push(alt.tail)
							}
						}
					}
					altsInfo.push({ kind: "Leo", parts })
				}
			}
		}

		stack.push({ node: n, children, altsInfo, childIdx: 0 })
	}

	pushNode(startNode)

	while (stack.length > 0) {
		const top = stack[stack.length - 1]
		if (top === undefined) break

		if (top.childIdx < top.children.length) {
			const child = top.children[top.childIdx++]
			if (child !== undefined && !memo.has(child.id)) {
				pushNode(child)
			}
			continue
		}

		stack.pop()
		let sum = 0
		for (let i = 0; i < top.altsInfo.length; i += 1) {
			const info = top.altsInfo[i]
			if (info === undefined) continue
			let prod = 1
			if (info.kind === "Packed") {
				const lc = readLeafOrBoundaryCount(info.left) ?? 1
				const rc = readLeafOrBoundaryCount(info.right) ?? 1
				prod = satMul(lc, rc, cap)
			} else {
				for (let p = 0; p < info.parts.length; p += 1) {
					const part = info.parts[p] ?? null
					const pc = readLeafOrBoundaryCount(part) ?? 1
					prod = satMul(prod, pc, cap)
					if (prod >= cap) break
				}
			}
			sum = satAdd(sum, prod, cap)
			if (sum >= cap) break
		}
		memo.set(top.node.id, sum)
	}

	return memo.get(startNode.id) ?? 1
}

/**
 * Counts a user-rule `NontermNode`'s candidates over its transparent region (§9.2),
 * saturating at `maxCandidates + 1` in polynomial time using an explicit iterative stack.
 */
export function countCandidates(
	root: NontermNode,
	ir: CompiledIR,
	maxCandidates: number,
	virtualCounter: VirtualIdCounter = createVirtualIdCounter()
): number {
	const cap = maxCandidates + 1
	const memo = new Map<number, number>()
	return countForestInternal(root, root.id, true, ir, cap, virtualCounter, memo)
}

/**
 * Counts candidates of a transparent subtree (`InterNode` or hidden `NontermNode`) belonging to an
 * enclosing user rule, stopping at any child user-rule boundary.
 */
export function countTransparentSubtree(
	node: Forest | null,
	ir: CompiledIR,
	maxCandidates: number,
	virtualCounter: VirtualIdCounter,
	memo?: Map<number, number>
): number {
	if (node === null || node.tag === "Leaf") return 1
	const cap = maxCandidates + 1
	const useMemo = memo ?? new Map<number, number>()
	return countForestInternal(node, -999999998, true, ir, cap, virtualCounter, useMemo)
}

/**
 * Counts total derivations of `root` across the ENTIRE SPPF (not stopping at user-rule boundaries),
 * saturating at `cap` (default 1,000,000). Used by `T-ORACLE-COUNT` and `AmbiguityWitness`.
 */
export function countTotalDerivations(root: NontermNode, ir: CompiledIR, cap = 1_000_000): number {
	const virtualCounter = createVirtualIdCounter()
	const memo = new Map<number, number>()
	return countForestInternal(root, root.id, false, ir, cap, virtualCounter, memo)
}
