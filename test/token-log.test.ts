import { describe, expect, it } from "vitest"
import { TokenLog } from "../src/token-log.ts"

describe("T-TOKENLOG: persistent 32-way vector", () => {
	const sizes = [0, 1, 31, 32, 33, 64, 1024, 100_000]

	for (const size of sizes) {
		it(`stores and retrieves all elements accurately at size ${size}`, () => {
			let log = TokenLog.ofEmpty<number>()
			for (let i = 0; i < size; i += 1) {
				log = log.append(i)
			}
			expect(log.length).toBe(size)
			if (size <= 2000) {
				for (let i = 0; i < size; i += 1) {
					expect(log.get(i)).toBe(i)
				}
				expect(log.toArray()).toEqual(Array.from({ length: size }, (_, i) => i))
			} else {
				// Spot-check boundaries + full scan at 100,000
				for (let i = 0; i < size; i += 1) {
					if (log.get(i) !== i) {
						throw new Error(`Mismatch at index ${i}: got ${log.get(i)}`)
					}
				}
			}
			expect(() => log.get(-1)).toThrow(RangeError)
			expect(() => log.get(size)).toThrow(RangeError)
		})
	}

	it("preserves persistence across diverging branches at every trie boundary", () => {
		const checkpoints = [0, 1, 31, 32, 33, 1024, 1056]
		let base = TokenLog.ofEmpty<string>()
		const saved: { readonly size: number; readonly log: TokenLog<string> }[] = []

		for (let i = 0; i <= 1100; i += 1) {
			if (checkpoints.includes(i)) {
				saved.push({ size: i, log: base })
			}
			base = base.append(`base-${i}`)
		}

		// Branch independently from each checkpoint
		for (const cp of saved) {
			let branchA = cp.log
			let branchB = cp.log
			for (let k = 0; k < 100; k += 1) {
				branchA = branchA.append(`A-${cp.size}-${k}`)
				branchB = branchB.append(`B-${cp.size}-${k}`)
			}

			// Original checkpoint untouched
			expect(cp.log.length).toBe(cp.size)
			for (let i = 0; i < cp.size; i += 1) {
				expect(cp.log.get(i)).toBe(`base-${i}`)
				expect(branchA.get(i)).toBe(`base-${i}`)
				expect(branchB.get(i)).toBe(`base-${i}`)
			}
			// Diverging tails completely independent
			for (let k = 0; k < 100; k += 1) {
				expect(branchA.get(cp.size + k)).toBe(`A-${cp.size}-${k}`)
				expect(branchB.get(cp.size + k)).toBe(`B-${cp.size}-${k}`)
			}
		}

		// Original full log untouched
		expect(base.length).toBe(1101)
		for (let i = 0; i < 1101; i += 1) {
			expect(base.get(i)).toBe(`base-${i}`)
		}
	})
})
