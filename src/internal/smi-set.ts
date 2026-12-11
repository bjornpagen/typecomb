// Zero-HeapNumber flat open-addressed Int32Array hash tables for hot-path deduplication.
// Uses generation stamps so clearing per step is O(1) with zero GC allocations.

/** Flat 2-int key set (e.g. Reps failure memo `(state, byteOffset)`). */
export class Int2Set {
	private mask: number
	private size = 0
	private gen = 1
	private k0: Int32Array
	private k1: Int32Array
	private stamp: Int32Array

	constructor(initialCapacity = 64) {
		let cap = 16
		while (cap < initialCapacity) cap <<= 1
		this.mask = cap - 1
		this.k0 = new Int32Array(cap)
		this.k1 = new Int32Array(cap)
		this.stamp = new Int32Array(cap)
	}

	clear(): void {
		this.size = 0
		this.gen += 1
		if (this.gen === 0x7fffffff) {
			this.stamp.fill(0)
			this.gen = 1
		}
	}

	has(a: number, b: number): boolean {
		const mask = this.mask
		const gen = this.gen
		const k0 = this.k0
		const k1 = this.k1
		const stamp = this.stamp
		let idx = hash2(a, b) & mask
		while (true) {
			if (stamp[idx] !== gen) return false
			if (k0[idx] === a && k1[idx] === b) return true
			idx = (idx + 1) & mask
		}
	}

	/** Returns true if inserted (was not present), false if already present. */
	add(a: number, b: number): boolean {
		if ((this.size + 1) * 10 >= (this.mask + 1) * 7) {
			this.grow()
		}
		const mask = this.mask
		const gen = this.gen
		const k0 = this.k0
		const k1 = this.k1
		const stamp = this.stamp
		let idx = hash2(a, b) & mask
		while (true) {
			if (stamp[idx] !== gen) {
				stamp[idx] = gen
				k0[idx] = a
				k1[idx] = b
				this.size += 1
				return true
			}
			if (k0[idx] === a && k1[idx] === b) return false
			idx = (idx + 1) & mask
		}
	}

	private grow(): void {
		const oldCap = this.mask + 1
		const newCap = oldCap << 1
		const oldK0 = this.k0
		const oldK1 = this.k1
		const oldStamp = this.stamp
		const oldGen = this.gen
		this.mask = newCap - 1
		this.k0 = new Int32Array(newCap)
		this.k1 = new Int32Array(newCap)
		this.stamp = new Int32Array(newCap)
		this.gen = 1
		this.size = 0
		for (let i = 0; i < oldCap; i += 1) {
			if (oldStamp[i] === oldGen) {
				this.add(oldK0[i] ?? 0, oldK1[i] ?? 0)
			}
		}
	}
}

/** Flat 3-int key set (e.g. GLL per-step descriptor `seen` set `(gssId, slot, leftId)`). */
export class Int3Set {
	private mask: number
	private size = 0
	private gen = 1
	private k0: Int32Array
	private k1: Int32Array
	private k2: Int32Array
	private stamp: Int32Array

	constructor(initialCapacity = 64) {
		let cap = 16
		while (cap < initialCapacity) cap <<= 1
		this.mask = cap - 1
		this.k0 = new Int32Array(cap)
		this.k1 = new Int32Array(cap)
		this.k2 = new Int32Array(cap)
		this.stamp = new Int32Array(cap)
	}

	clear(): void {
		this.size = 0
		this.gen += 1
		if (this.gen === 0x7fffffff) {
			this.stamp.fill(0)
			this.gen = 1
		}
	}

	/** Returns true if inserted (new), false if duplicate. */
	add(a: number, b: number, c: number): boolean {
		if ((this.size + 1) * 10 >= (this.mask + 1) * 7) {
			this.grow()
		}
		const mask = this.mask
		const gen = this.gen
		const k0 = this.k0
		const k1 = this.k1
		const k2 = this.k2
		const stamp = this.stamp
		let idx = hash3(a, b, c) & mask
		while (true) {
			if (stamp[idx] !== gen) {
				stamp[idx] = gen
				k0[idx] = a
				k1[idx] = b
				k2[idx] = c
				this.size += 1
				return true
			}
			if (k0[idx] === a && k1[idx] === b && k2[idx] === c) return false
			idx = (idx + 1) & mask
		}
	}

	private grow(): void {
		const oldCap = this.mask + 1
		const newCap = oldCap << 1
		const oldK0 = this.k0
		const oldK1 = this.k1
		const oldK2 = this.k2
		const oldStamp = this.stamp
		const oldGen = this.gen
		this.mask = newCap - 1
		this.k0 = new Int32Array(newCap)
		this.k1 = new Int32Array(newCap)
		this.k2 = new Int32Array(newCap)
		this.stamp = new Int32Array(newCap)
		this.gen = 1
		this.size = 0
		for (let i = 0; i < oldCap; i += 1) {
			if (oldStamp[i] === oldGen) {
				this.add(oldK0[i] ?? 0, oldK1[i] ?? 0, oldK2[i] ?? 0)
			}
		}
	}
}

function hash2(a: number, b: number): number {
	let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b)
	h = Math.imul(h ^ b, 0xc2b2ae35)
	return (h ^ (h >>> 16)) | 0
}

function hash3(a: number, b: number, c: number): number {
	let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b)
	h = Math.imul(h ^ b, 0xc2b2ae35)
	h = Math.imul(h ^ c, 0x27d4eb2f)
	return (h ^ (h >>> 16)) | 0
}
