// Persistent 32-way append-only vector with a tail: O(1) amortized append, O(log_32 n) get.
// Branches share structure without mutating previous versions (G5).

const BITS = 5
const WIDTH = 1 << BITS // 32
const MASK = WIDTH - 1

type TrieNode<T> =
	| { readonly kind: "leaf"; readonly items: readonly T[] }
	| { readonly kind: "branch"; readonly children: readonly TrieNode<T>[] }

const EMPTY_ROOT: TrieNode<never> = { kind: "branch", children: [] }

export class TokenLog<T> {
	static readonly empty: TokenLog<never> = new TokenLog<never>(0, BITS, EMPTY_ROOT, [])

	readonly length: number
	private readonly shift: number
	private readonly root: TrieNode<T>
	private readonly tail: readonly T[]

	private constructor(length: number, shift: number, root: TrieNode<T>, tail: readonly T[]) {
		this.length = length
		this.shift = shift
		this.root = root
		this.tail = tail
	}

	static ofEmpty<T>(): TokenLog<T> {
		return new TokenLog<T>(0, BITS, { kind: "branch", children: [] }, [])
	}

	private tailOffset(): number {
		if (this.length < WIDTH) return 0
		return ((this.length - 1) >>> BITS) << BITS
	}

	get(index: number): T {
		if (index < 0 || index >= this.length) {
			throw new RangeError(`TokenLog index ${index} out of bounds [0, ${this.length})`)
		}
		const tOff = this.tailOffset()
		if (index >= tOff) {
			const val = this.tail[index - tOff]
			if (val === undefined) throw new RangeError("Corrupt TokenLog tail")
			return val
		}
		let node: TrieNode<T> = this.root
		for (let level = this.shift; level > 0; level -= BITS) {
			if (node.kind !== "branch") throw new RangeError("Corrupt TokenLog branch")
			const next = node.children[(index >>> level) & MASK]
			if (next === undefined) throw new RangeError("Corrupt TokenLog child")
			node = next
		}
		if (node.kind !== "leaf") throw new RangeError("Corrupt TokenLog leaf")
		const val = node.items[index & MASK]
		if (val === undefined) throw new RangeError("Corrupt TokenLog item")
		return val
	}

	append(item: T): TokenLog<T> {
		if (this.tail.length < WIDTH) {
			const newTail = [...this.tail, item]
			return new TokenLog<T>(this.length + 1, this.shift, this.root, newTail)
		}
		const tailLeaf: TrieNode<T> = { kind: "leaf", items: this.tail }
		let newRoot: TrieNode<T>
		let newShift = this.shift
		if (this.length >>> BITS > 1 << this.shift) {
			newRoot = {
				kind: "branch",
				children: [this.root, newPath(this.shift, tailLeaf)]
			}
			newShift += BITS
		} else {
			newRoot = pushTail(this.shift, this.length - 1, this.root, tailLeaf)
		}
		return new TokenLog<T>(this.length + 1, newShift, newRoot, [item])
	}

	toArray(): T[] {
		const out: T[] = []
		for (let i = 0; i < this.length; i += 1) {
			out.push(this.get(i))
		}
		return out
	}
}

function newPath<T>(level: number, leaf: TrieNode<T>): TrieNode<T> {
	let node = leaf
	for (let l = 0; l < level; l += BITS) {
		node = { kind: "branch", children: [node] }
	}
	return node
}

function pushTail<T>(
	level: number,
	index: number,
	parent: TrieNode<T>,
	tailLeaf: TrieNode<T>
): TrieNode<T> {
	// Iterative path copy along the right spine (depth <= 7 for 2^32 items)
	const path: { readonly children: readonly TrieNode<T>[]; readonly subIdx: number }[] = []
	let cur: TrieNode<T> = parent
	for (let l = level; l > BITS; l -= BITS) {
		const subIdx = (index >>> l) & MASK
		const children = cur.kind === "branch" ? cur.children : []
		path.push({ children, subIdx })
		const child = children[subIdx]
		if (child === undefined) {
			let built: TrieNode<T> = newPath(l - BITS, tailLeaf)
			for (let p = path.length - 1; p >= 0; p -= 1) {
				const frame = path[p]
				if (frame === undefined) break
				const nextChildren = frame.children.slice()
				nextChildren[frame.subIdx] = built
				built = { kind: "branch", children: nextChildren }
			}
			return built
		}
		cur = child
	}
	const leafIdx = (index >>> BITS) & MASK
	const leafChildren = cur.kind === "branch" ? cur.children.slice() : []
	leafChildren[leafIdx] = tailLeaf
	let built: TrieNode<T> = { kind: "branch", children: leafChildren }
	for (let p = path.length - 1; p >= 0; p -= 1) {
		const frame = path[p]
		if (frame === undefined) break
		const nextChildren = frame.children.slice()
		nextChildren[frame.subIdx] = built
		built = { kind: "branch", children: nextChildren }
	}
	return built
}
