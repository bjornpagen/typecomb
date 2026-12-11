import type { CompiledIR } from "../compile/ir.ts"
import { TESTING_CONFIG } from "../internal/testing.ts"
import type { GssEdge, GssNode, LeoFrame } from "./structures.ts"

/**
 * Finalizes Leo right-recursion links on all GSS edges created during the current step (§8.1).
 * Iterating `newEdges` in creation order is guaranteed topological because the grammar is acyclic
 * (§5.2.5) and a GSS node's sole edge `eg` is pushed immediately after `gssFor(g)` before any
 * descriptor of `g` runs.
 * Never compresses past `root` because `root` carries an implicit acceptance continuation.
 */
export function finalizeLeo(
	newEdges: readonly GssEdge[],
	ir: CompiledIR,
	buildForest: boolean,
	root: GssNode | null = null
): void {
	if (!TESTING_CONFIG.enableLeo) return

	const isEnd = ir.isEnd
	const slotBranch = ir.slotBranch
	const leoAllowed = ir.leoAllowed
	const minSuffixCost = ir.repair.minSuffixCost
	const slotStateOffset = ir.slotStateOffset

	for (let i = 0; i < newEdges.length; i += 1) {
		const e = newEdges[i]
		if (e === undefined) continue
		if (isEnd[e.nextSlot] !== 1) continue

		const g = e.parent
		if (g === root) continue
		if (g.edges.length !== 1) continue
		const eg = g.edges[0]
		if (eg === undefined) continue
		if (isEnd[eg.nextSlot] !== 1) continue
		if (leoAllowed[g.rule] !== 1) continue

		const frameBranch = slotBranch[e.nextSlot] ?? 0
		const egSuffix = minSuffixCost[(slotStateOffset[eg.nextSlot] ?? 0) + eg.parent.state] ?? 0

		if (eg.leo !== null) {
			const chain: LeoFrame | null = buildForest
				? { branch: frameBranch, left: e.left, gss: g, next: eg.leo.chain }
				: null
			e.leo = {
				target: eg.leo.target,
				chain,
				minSuffixCost: egSuffix + eg.leo.minSuffixCost
			}
		} else {
			const p = eg.parent
			if (leoAllowed[p.rule] !== 1) continue
			const outer: LeoFrame | null = buildForest
				? { branch: slotBranch[eg.nextSlot] ?? 0, left: eg.left, gss: p, next: null }
				: null
			const chain: LeoFrame | null = buildForest
				? { branch: frameBranch, left: e.left, gss: g, next: outer }
				: null
			e.leo = {
				target: p,
				chain,
				minSuffixCost: egSuffix
			}
		}
	}
}
