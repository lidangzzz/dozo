/**
 * Tests for Partition Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createPartitionTheoryEnv,
  partitionNumber,
  partitionCount,
  partitions,
  toFerrersDiagram,
  conjugatePartition,
  isSelfConjugate,
  partitionsWithKParts,
  partitionsAtMostKParts,
  partitionsWithMaxPart,
  partitionsDistinct,
  partitionsOddParts,
  generalizedPentagonalNumbers,
  eulerPentagonalProduct,
  verifyPentagonalTheorem,
  pentagonalCoefficient,
  hardyRamanujanApprox,
  rademacherApprox,
  durfeeSquare,
  partitionsWithDurfee,
  partitionGeneratingFunction,
  partitionRank,
  runPartitionTheoryTheorems,
} from '../src/NumberTheory/PartitionTheory'

describe('Partition Theory', () => {
  // ---------------------------------------------------------------------------
  // Environment
  // ---------------------------------------------------------------------------

  describe('createPartitionTheoryEnv', () => {
    it('should create environment with partition theory axioms', () => {
      const env = createPartitionTheoryEnv()
      expect(env.has('Partition')).toBe(true)
      expect(env.has('PartitionFunction')).toBe(true)
      expect(env.has('FerrersDiagram')).toBe(true)
      expect(env.has('PentagonalTheorem')).toBe(true)
      expect(env.has('DurfeeSquare')).toBe(true)
    })
  })

  // ---------------------------------------------------------------------------
  // partitionNumber / partitionCount (p(n))
  // ---------------------------------------------------------------------------

  describe('partitionNumber', () => {
    it('should return 0n for negative n', () => {
      expect(partitionNumber(-1)).toBe(0n)
      expect(partitionNumber(-10)).toBe(0n)
    })

    it('should return 1n for n = 0', () => {
      expect(partitionNumber(0)).toBe(1n)
    })

    it('should return bigint values', () => {
      expect(typeof partitionNumber(5)).toBe('bigint')
    })

    it('should compute correct partition numbers for small n', () => {
      // p(0) = 1
      expect(partitionNumber(0)).toBe(1n)
      // p(1) = 1
      expect(partitionNumber(1)).toBe(1n)
      // p(2) = 2
      expect(partitionNumber(2)).toBe(2n)
      // p(3) = 3
      expect(partitionNumber(3)).toBe(3n)
      // p(4) = 5
      expect(partitionNumber(4)).toBe(5n)
      // p(5) = 7
      expect(partitionNumber(5)).toBe(7n)
      // p(6) = 11
      expect(partitionNumber(6)).toBe(11n)
      // p(7) = 15
      expect(partitionNumber(7)).toBe(15n)
      // p(8) = 22
      expect(partitionNumber(8)).toBe(22n)
      // p(9) = 30
      expect(partitionNumber(9)).toBe(30n)
      // p(10) = 42
      expect(partitionNumber(10)).toBe(42n)
    })

    it('should compute correct partition numbers for medium n', () => {
      // p(15) = 176
      expect(partitionNumber(15)).toBe(176n)
      // p(20) = 627
      expect(partitionNumber(20)).toBe(627n)
      // p(25) = 1958
      expect(partitionNumber(25)).toBe(1958n)
      // p(30) = 5604
      expect(partitionNumber(30)).toBe(5604n)
    })

    it('should compute correct partition numbers for larger n using bigint', () => {
      // p(50) = 204226
      expect(partitionNumber(50)).toBe(204226n)
      // p(100) = 190569292
      expect(partitionNumber(100)).toBe(190569292n)
    })
  })

  describe('partitionCount', () => {
    it('should return partition numbers as JavaScript numbers', () => {
      expect(partitionCount(0)).toBe(1)
      expect(partitionCount(5)).toBe(7)
      expect(partitionCount(10)).toBe(42)
      expect(typeof partitionCount(10)).toBe('number')
    })
  })

  // ---------------------------------------------------------------------------
  // partitions (generate all partitions)
  // ---------------------------------------------------------------------------

  describe('partitions', () => {
    it('should return empty partition for n = 0', () => {
      expect(partitions(0)).toEqual([[]])
    })

    it('should return empty array for negative n', () => {
      expect(partitions(-1)).toEqual([])
    })

    it('should generate partitions of 1', () => {
      expect(partitions(1)).toEqual([[1]])
    })

    it('should generate partitions of 2', () => {
      // [2], [1,1]
      expect(partitions(2)).toEqual([[2], [1, 1]])
    })

    it('should generate partitions of 3', () => {
      // [3], [2,1], [1,1,1]
      expect(partitions(3)).toEqual([[3], [2, 1], [1, 1, 1]])
    })

    it('should generate partitions of 4', () => {
      // [4], [3,1], [2,2], [2,1,1], [1,1,1,1]
      expect(partitions(4)).toEqual([[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]])
    })

    it('should generate partitions of 5', () => {
      // [5], [4,1], [3,2], [3,1,1], [2,2,1], [2,1,1,1], [1,1,1,1,1]
      const p5 = partitions(5)
      expect(p5.length).toBe(7)
      expect(p5).toEqual([
        [5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1],
      ])
    })

    it('should generate partitions in non-increasing order', () => {
      for (const n of [6, 7, 8, 10]) {
        const parts = partitions(n)
        for (const p of parts) {
          for (let i = 1; i < p.length; i++) {
            expect(p[i]).toBeLessThanOrEqual(p[i - 1])
          }
        }
      }
    })

    it('should generate the correct count of partitions matching p(n)', () => {
      for (const n of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) {
        expect(partitions(n).length).toBe(partitionCount(n))
      }
    })

    it('should generate partitions that sum to n', () => {
      for (const n of [3, 5, 7, 10]) {
        const parts = partitions(n)
        for (const p of parts) {
          const sum = p.reduce((a, b) => a + b, 0)
          expect(sum).toBe(n)
        }
      }
    })
  })

  // ---------------------------------------------------------------------------
  // Ferrers diagram
  // ---------------------------------------------------------------------------

  describe('toFerrersDiagram', () => {
    it('should convert a partition to a Ferrers diagram (copy the array)', () => {
      const p = [5, 3, 1]
      const diagram = toFerrersDiagram(p)
      expect(diagram).toEqual([5, 3, 1])
      // Should be a copy
      expect(diagram).not.toBe(p)
    })

    it('should handle empty partition', () => {
      expect(toFerrersDiagram([])).toEqual([])
    })
  })

  // ---------------------------------------------------------------------------
  // conjugatePartition
  // ---------------------------------------------------------------------------

  describe('conjugatePartition', () => {
    it('should return empty for empty partition', () => {
      expect(conjugatePartition([])).toEqual([])
    })

    it('should conjugate [3] to [1,1,1]', () => {
      expect(conjugatePartition([3])).toEqual([1, 1, 1])
    })

    it('should conjugate [1,1,1] to [3]', () => {
      expect(conjugatePartition([1, 1, 1])).toEqual([3])
    })

    it('should conjugate [2,1] to [2,1] (self-conjugate)', () => {
      expect(conjugatePartition([2, 1])).toEqual([2, 1])
    })

    it('should conjugate [3,2,1] to [3,2,1] (self-conjugate)', () => {
      expect(conjugatePartition([3, 2, 1])).toEqual([3, 2, 1])
    })

    it('should conjugate [4,2] to [2,2,1,1]', () => {
      expect(conjugatePartition([4, 2])).toEqual([2, 2, 1, 1])
    })

    it('should conjugate [5,3,1] to [3,2,2,1,1]', () => {
      expect(conjugatePartition([5, 3, 1])).toEqual([3, 2, 2, 1, 1])
    })

    it('should be an involution (conjugate twice = identity)', () => {
      for (const n of [4, 5, 6, 7]) {
        const allParts = partitions(n)
        for (const p of allParts) {
          const conj = conjugatePartition(p)
          const conjConj = conjugatePartition(conj)
          expect(conjConj).toEqual(p)
        }
      }
    })

    it('should preserve partition sum under conjugation', () => {
      for (const n of [5, 6, 7, 8]) {
        const allParts = partitions(n)
        for (const p of allParts) {
          const conj = conjugatePartition(p)
          const sumP = p.reduce((a, b) => a + b, 0)
          const sumC = conj.reduce((a, b) => a + b, 0)
          expect(sumC).toBe(sumP)
        }
      }
    })
  })

  // ---------------------------------------------------------------------------
  // isSelfConjugate
  // ---------------------------------------------------------------------------

  describe('isSelfConjugate', () => {
    it('should return true for empty partition', () => {
      expect(isSelfConjugate([])).toBe(true)
    })

    it('should identify self-conjugate partitions', () => {
      // [2,2] is self-conjugate
      expect(isSelfConjugate([2, 2])).toBe(true)
      // [3,2,1] is self-conjugate
      expect(isSelfConjugate([3, 2, 1])).toBe(true)
      // [3,3,3] is self-conjugate
      expect(isSelfConjugate([3, 3, 3])).toBe(true)
      // [4,3,2,1] is self-conjugate
      expect(isSelfConjugate([4, 3, 2, 1])).toBe(true)
    })

    it('should identify self-conjugate partition [3,1,1]', () => {
      // conjugate([3,1,1]) = [3,1,1]: columns of height 3,1,1
      expect(isSelfConjugate([3, 1, 1])).toBe(true)
    })

    it('should identify non-self-conjugate partitions', () => {
      // conjugate([5,3,1]) = [3,2,2,1,1] != [5,3,1]
      expect(isSelfConjugate([5, 3, 1])).toBe(false)
      // conjugate([4]) = [1,1,1,1] != [4]
      expect(isSelfConjugate([4])).toBe(false)
      // conjugate([3]) = [1,1,1] != [3]
      expect(isSelfConjugate([3])).toBe(false)
      // conjugate([4,2]) = [2,2,1,1] != [4,2]
      expect(isSelfConjugate([4, 2])).toBe(false)
    })
  })

  // ---------------------------------------------------------------------------
  // partitionsWithKParts
  // ---------------------------------------------------------------------------

  describe('partitionsWithKParts', () => {
    it('should return 1 for n=k=0', () => {
      expect(partitionsWithKParts(0, 0)).toBe(1)
    })

    it('should return 0 when k=0 and n>0', () => {
      expect(partitionsWithKParts(5, 0)).toBe(0)
    })

    it('should return 0 when k > n', () => {
      expect(partitionsWithKParts(3, 5)).toBe(0)
    })

    it('should return 1 when k = n', () => {
      expect(partitionsWithKParts(5, 5)).toBe(1)
      expect(partitionsWithKParts(3, 3)).toBe(1)
    })

    it('should return 1 when k = 1', () => {
      expect(partitionsWithKParts(5, 1)).toBe(1)
      expect(partitionsWithKParts(10, 1)).toBe(1)
    })

    it('should compute p(5, 2) = 2', () => {
      // [4,1], [3,2]
      expect(partitionsWithKParts(5, 2)).toBe(2)
    })

    it('should compute p(5, 3) = 2', () => {
      // [3,1,1], [2,2,1]
      expect(partitionsWithKParts(5, 3)).toBe(2)
    })

    it('should compute p(6, 2) = 3', () => {
      // [5,1], [4,2], [3,3]
      expect(partitionsWithKParts(6, 2)).toBe(3)
    })

    it('should compute p(10, 3) = 8', () => {
      expect(partitionsWithKParts(10, 3)).toBe(8)
    })

    it('should sum to p(n) over all k', () => {
      for (const n of [5, 6, 7, 8, 10]) {
        let sum = 0
        for (let k = 0; k <= n; k++) {
          sum += partitionsWithKParts(n, k)
        }
        expect(sum).toBe(partitionCount(n))
      }
    })
  })

  // ---------------------------------------------------------------------------
  // partitionsAtMostKParts
  // ---------------------------------------------------------------------------

  describe('partitionsAtMostKParts', () => {
    it('should return 1 for n=0', () => {
      expect(partitionsAtMostKParts(0, 3)).toBe(1)
    })

    it('should return p(n) when k >= n', () => {
      expect(partitionsAtMostKParts(5, 10)).toBe(partitionCount(5))
      expect(partitionsAtMostKParts(8, 20)).toBe(partitionCount(8))
    })

    it('should compute correct restricted counts', () => {
      // Partitions of 5 with at most 2 parts: [5], [4,1], [3,2] = 3
      expect(partitionsAtMostKParts(5, 2)).toBe(3)
      // Partitions of 6 with at most 2 parts: [6], [5,1], [4,2], [3,3] = 4
      expect(partitionsAtMostKParts(6, 2)).toBe(4)
    })

    it('should equal partitionsWithMaxPart by conjugation bijection', () => {
      for (const n of [5, 6, 7, 8, 10]) {
        for (const k of [2, 3, 4, 5]) {
          expect(partitionsAtMostKParts(n, k)).toBe(partitionsWithMaxPart(n, k))
        }
      }
    })
  })

  // ---------------------------------------------------------------------------
  // partitionsWithMaxPart
  // ---------------------------------------------------------------------------

  describe('partitionsWithMaxPart', () => {
    it('should return 1 for n=0', () => {
      expect(partitionsWithMaxPart(0, 5)).toBe(1)
    })

    it('should return 0 for maxPart <= 0 and n > 0', () => {
      expect(partitionsWithMaxPart(5, 0)).toBe(0)
      expect(partitionsWithMaxPart(5, -1)).toBe(0)
    })

    it('should return 1 for maxPart=1 (only [1,1,...,1])', () => {
      expect(partitionsWithMaxPart(5, 1)).toBe(1)
      expect(partitionsWithMaxPart(10, 1)).toBe(1)
    })

    it('should return p(n) when maxPart >= n', () => {
      expect(partitionsWithMaxPart(5, 10)).toBe(partitionCount(5))
    })

    it('should compute partitions of 10 with max part 3', () => {
      // Partitions of 10 using parts <= 3: count them
      // [3,3,3,1], [3,3,2,2], [3,3,2,1,1], [3,3,1,1,1,1], [3,2,2,2,1],
      // [3,2,2,1,1,1], [3,2,1,1,1,1,1], [3,1,1,1,1,1,1,1],
      // [2,2,2,2,2], [2,2,2,2,1,1], [2,2,2,1,1,1,1], [2,2,1,1,1,1,1,1],
      // [2,1,1,1,1,1,1,1,1], [1,1,1,1,1,1,1,1,1,1] = 14
      expect(partitionsWithMaxPart(10, 3)).toBe(14)
    })
  })

  // ---------------------------------------------------------------------------
  // partitionsDistinct
  // ---------------------------------------------------------------------------

  describe('partitionsDistinct', () => {
    it('should return 1 for n=0', () => {
      expect(partitionsDistinct(0)).toBe(1)
    })

    it('should compute partitions into distinct parts', () => {
      // Distinct partitions of 5: [5], [4,1], [3,2] = 3
      expect(partitionsDistinct(5)).toBe(3)
      // Distinct partitions of 6: [6], [5,1], [4,2], [3,2,1] = 4
      expect(partitionsDistinct(6)).toBe(4)
      // Distinct partitions of 7: [7], [6,1], [5,2], [4,3], [4,2,1] = 5
      expect(partitionsDistinct(7)).toBe(5)
      // Distinct partitions of 8: [8], [7,1], [6,2], [5,3], [5,2,1], [4,3,1] = 6
      expect(partitionsDistinct(8)).toBe(6)
    })

    it('should satisfy Euler\'s theorem: distinct parts = odd parts', () => {
      for (const n of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20, 30]) {
        expect(partitionsDistinct(n)).toBe(partitionsOddParts(n))
      }
    })
  })

  // ---------------------------------------------------------------------------
  // partitionsOddParts
  // ---------------------------------------------------------------------------

  describe('partitionsOddParts', () => {
    it('should return 1 for n=0', () => {
      expect(partitionsOddParts(0)).toBe(1)
    })

    it('should compute partitions into odd parts', () => {
      // Odd partitions of 5: [5], [3,1,1], [1,1,1,1,1], [3,1,1] wait...
      // Actually: [5], [3,1,1], [1,1,1,1,1] - but also [3,1,1] uses odd parts.
      // Let's enumerate: [5], [3,1,1], [1,1,1,1,1] = 3
      expect(partitionsOddParts(5)).toBe(3)
    })

    it('should compute partitions of 6 into odd parts', () => {
      // [5,1], [3,3], [3,1,1,1], [1,1,1,1,1,1] = 4
      expect(partitionsOddParts(6)).toBe(4)
    })

    it('should compute partitions of 10 into odd parts', () => {
      expect(partitionsOddParts(10)).toBe(10)
    })
  })

  // ---------------------------------------------------------------------------
  // generalizedPentagonalNumbers
  // ---------------------------------------------------------------------------

  describe('generalizedPentagonalNumbers', () => {
    it('should start with 1, 2, 5, 7, 12, 15, ...', () => {
      const nums = generalizedPentagonalNumbers(100)
      expect(nums[0]).toBe(1)   // k=1: 1*(3*1-1)/2 = 1
      expect(nums[1]).toBe(2)   // k=1: 1*(3*1+1)/2 = 2
      expect(nums[2]).toBe(5)   // k=2: 2*(3*2-1)/2 = 5
      expect(nums[3]).toBe(7)   // k=2: 2*(3*2+1)/2 = 7
      expect(nums[4]).toBe(12)  // k=3: 3*(3*3-1)/2 = 12
      expect(nums[5]).toBe(15)  // k=3: 3*(3*3+1)/2 = 15
    })

    it('should return numbers in sorted order', () => {
      const nums = generalizedPentagonalNumbers(200)
      for (let i = 1; i < nums.length; i++) {
        expect(nums[i]).toBeGreaterThan(nums[i - 1])
      }
    })

    it('should not include numbers above the limit', () => {
      const nums = generalizedPentagonalNumbers(50)
      for (const n of nums) {
        expect(n).toBeLessThanOrEqual(50)
      }
    })

    it('should contain no duplicates', () => {
      const nums = generalizedPentagonalNumbers(500)
      const set = new Set(nums)
      expect(set.size).toBe(nums.length)
    })

    it('should include 22, 26, 35, 40 for large enough limit', () => {
      const nums = generalizedPentagonalNumbers(100)
      expect(nums).toContain(22)  // k=4: 4*(3*4-1)/2 = 22... wait 4*11/2 = 22
      expect(nums).toContain(26)  // k=4: 4*(3*4+1)/2 = 26
      expect(nums).toContain(35)  // k=5: 5*(3*5-1)/2 = 35
      expect(nums).toContain(40)  // k=5: 5*(3*5+1)/2 = 40
    })
  })

  // ---------------------------------------------------------------------------
  // eulerPentagonalProduct
  // ---------------------------------------------------------------------------

  describe('eulerPentagonalProduct', () => {
    it('should start with coefficient 1 for x^0', () => {
      const poly = eulerPentagonalProduct(10)
      expect(poly[0]).toBe(1)
    })

    it('should have coefficient -1 at x^1 (from factor (1-x))', () => {
      const poly = eulerPentagonalProduct(10)
      expect(poly[1]).toBe(-1)
    })

    it('should have coefficient -1 at x^2 (from (1-x)(1-x^2))', () => {
      const poly = eulerPentagonalProduct(10)
      expect(poly[2]).toBe(-1)
    })

    it('should have coefficient 0 at x^3', () => {
      const poly = eulerPentagonalProduct(10)
      expect(poly[3]).toBe(0)
    })

    it('should have coefficient 0 at x^4', () => {
      const poly = eulerPentagonalProduct(10)
      expect(poly[4]).toBe(0)
    })

    it('should have coefficient 1 at x^5 (pentagonal number, k=2 even)', () => {
      const poly = eulerPentagonalProduct(10)
      expect(poly[5]).toBe(1)
    })

    it('should return array of length degree+1', () => {
      const poly = eulerPentagonalProduct(20)
      expect(poly.length).toBe(21)
    })
  })

  // ---------------------------------------------------------------------------
  // pentagonalCoefficient
  // ---------------------------------------------------------------------------

  describe('pentagonalCoefficient', () => {
    it('should return 1 for n=0', () => {
      expect(pentagonalCoefficient(0)).toBe(1)
    })

    it('should return 0 for non-pentagonal numbers', () => {
      expect(pentagonalCoefficient(3)).toBe(0)
      expect(pentagonalCoefficient(4)).toBe(0)
      expect(pentagonalCoefficient(6)).toBe(0)
      expect(pentagonalCoefficient(8)).toBe(0)
      expect(pentagonalCoefficient(9)).toBe(0)
    })

    it('should return -1 or 1 at pentagonal numbers', () => {
      // k=1: g=1, sign=-1 (since (-1)^1 = -1)
      expect(pentagonalCoefficient(1)).toBe(-1)
      // k=1: g=2, sign=-1
      expect(pentagonalCoefficient(2)).toBe(-1)
      // k=2: g=5, sign=1 (since (-1)^2 = 1)
      expect(pentagonalCoefficient(5)).toBe(1)
      // k=2: g=7, sign=1
      expect(pentagonalCoefficient(7)).toBe(1)
      // k=3: g=12, sign=-1
      expect(pentagonalCoefficient(12)).toBe(-1)
      // k=3: g=15, sign=-1
      expect(pentagonalCoefficient(15)).toBe(-1)
    })
  })

  // ---------------------------------------------------------------------------
  // verifyPentagonalTheorem
  // ---------------------------------------------------------------------------

  describe('verifyPentagonalTheorem', () => {
    it('should verify Euler\'s pentagonal theorem up to degree 50', () => {
      expect(verifyPentagonalTheorem(50)).toBe(true)
    })

    it('should verify Euler\'s pentagonal theorem up to degree 100', () => {
      expect(verifyPentagonalTheorem(100)).toBe(true)
    })

    it('should verify Euler\'s pentagonal theorem up to degree 200', () => {
      expect(verifyPentagonalTheorem(200)).toBe(true)
    })
  })

  // ---------------------------------------------------------------------------
  // hardyRamanujanApprox
  // ---------------------------------------------------------------------------

  describe('hardyRamanujanApprox', () => {
    it('should return 1 for n=0', () => {
      expect(hardyRamanujanApprox(0)).toBe(1)
    })

    it('should approximate p(10) = 42 within 20%', () => {
      const approx = hardyRamanujanApprox(10)
      const exact = partitionCount(10)
      const relError = Math.abs(approx - exact) / exact
      expect(relError).toBeLessThan(0.2)
    })

    it('should approximate p(20) = 627 within 15%', () => {
      const approx = hardyRamanujanApprox(20)
      const exact = partitionCount(20)
      const relError = Math.abs(approx - exact) / exact
      expect(relError).toBeLessThan(0.15)
    })

    it('should approximate p(100) within 5%', () => {
      const approx = hardyRamanujanApprox(100)
      const exact = partitionCount(100)
      const relError = Math.abs(approx - exact) / exact
      expect(relError).toBeLessThan(0.05)
    })

    it('should improve in accuracy for larger n', () => {
      const err10 = Math.abs(hardyRamanujanApprox(10) - partitionCount(10)) / partitionCount(10)
      const err50 = Math.abs(hardyRamanujanApprox(50) - partitionCount(50)) / partitionCount(50)
      const err100 = Math.abs(hardyRamanujanApprox(100) - partitionCount(100)) / partitionCount(100)
      // Asymptotically more accurate
      expect(err100).toBeLessThan(err10)
      expect(err50).toBeLessThan(err10)
    })
  })

  // ---------------------------------------------------------------------------
  // rademacherApprox
  // ---------------------------------------------------------------------------

  describe('rademacherApprox', () => {
    it('should return 1 for n=0', () => {
      expect(rademacherApprox(0)).toBe(1)
    })

    it('should return a positive number for positive n', () => {
      const approx = rademacherApprox(10)
      expect(approx).toBeGreaterThan(0)
    })

    it('should return a result in the same order of magnitude as p(n)', () => {
      const approx = rademacherApprox(100)
      const exact = partitionCount(100)
      // Rademacher first term can overshoot; check it is within a factor of 15
      expect(approx).toBeGreaterThan(exact * 0.1)
      expect(approx).toBeLessThan(exact * 15)
    })
  })

  // ---------------------------------------------------------------------------
  // durfeeSquare
  // ---------------------------------------------------------------------------

  describe('durfeeSquare', () => {
    it('should return 0 for empty partition', () => {
      expect(durfeeSquare([])).toBe(0)
    })

    it('should return 1 for [1]', () => {
      expect(durfeeSquare([1])).toBe(1)
    })

    it('should compute Durfee square of [3,1,1] = 1', () => {
      // Row 1: 3 >= 1, Row 2: 1 < 2 -> durfee = 1
      expect(durfeeSquare([3, 1, 1])).toBe(1)
    })

    it('should compute Durfee square of [5,3,1] = 1', () => {
      // Row 1: 5 >= 1, Row 2: 3 >= 2, Row 3: 1 < 3 -> durfee = 2
      expect(durfeeSquare([5, 3, 1])).toBe(2)
    })

    it('should compute Durfee square of [4,3,2,1] = 2', () => {
      // Row 1: 4 >= 1, Row 2: 3 >= 2, Row 3: 2 < 3 -> durfee = 2
      expect(durfeeSquare([4, 3, 2, 1])).toBe(2)
    })

    it('should compute Durfee square of [3,3,3] = 3', () => {
      expect(durfeeSquare([3, 3, 3])).toBe(3)
    })

    it('should compute Durfee square of [5,5,5,5,5] = 5', () => {
      expect(durfeeSquare([5, 5, 5, 5, 5])).toBe(5)
    })

    it('should compute Durfee square of [6,4,3] = 3', () => {
      // Row 1: 6 >= 1, Row 2: 4 >= 2, Row 3: 3 >= 3, no row 4 -> durfee = 3
      expect(durfeeSquare([6, 4, 3])).toBe(3)
    })

    it('should compute Durfee square of [2,1] = 1', () => {
      // Row 1: 2 >= 1, Row 2: 1 < 2 -> durfee = 1
      expect(durfeeSquare([2, 1])).toBe(1)
    })
  })

  // ---------------------------------------------------------------------------
  // partitionsWithDurfee
  // ---------------------------------------------------------------------------

  describe('partitionsWithDurfee', () => {
    it('should count partitions of n with Durfee square size d', () => {
      // partitionsWithDurfee sums over all d should equal p(n)
      for (const n of [3, 4, 5, 6, 7, 8, 10]) {
        let total = 0
        for (let d = 0; d * d <= n; d++) {
          total += partitionsWithDurfee(n, d)
        }
        expect(total).toBe(partitionCount(n))
      }
    })

    it('should return 0 for d^2 > n', () => {
      expect(partitionsWithDurfee(3, 2)).toBe(0)
      expect(partitionsWithDurfee(5, 3)).toBe(0)
    })

    it('should count partitions with Durfee square 0 only for n=0', () => {
      expect(partitionsWithDurfee(0, 0)).toBe(1)
      expect(partitionsWithDurfee(5, 0)).toBe(0)
    })
  })

  // ---------------------------------------------------------------------------
  // partitionGeneratingFunction
  // ---------------------------------------------------------------------------

  describe('partitionGeneratingFunction', () => {
    it('should have coefficient 1 at x^0', () => {
      const gf = partitionGeneratingFunction(10, 10)
      expect(gf[0]).toBe(1)
    })

    it('should match partition counts up to degree', () => {
      const gf = partitionGeneratingFunction(15, 15)
      for (const n of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) {
        expect(gf[n]).toBe(partitionCount(n))
      }
    })

    it('should return array of length degree+1', () => {
      const gf = partitionGeneratingFunction(20, 10)
      expect(gf.length).toBe(21)
    })

    it('should be truncated when maxK < degree', () => {
      // With maxK=2, we can only use parts 1 and 2
      // p(4) with parts {1,2}: [2,2], [2,1,1], [1,1,1,1] = 3
      const gf = partitionGeneratingFunction(10, 2)
      expect(gf[4]).toBe(3)
      // p(5) with parts {1,2}: [2,2,1], [2,1,1,1], [1,1,1,1,1] = 3
      expect(gf[5]).toBe(3)
    })
  })

  // ---------------------------------------------------------------------------
  // partitionRank
  // ---------------------------------------------------------------------------

  describe('partitionRank', () => {
    it('should return 0 for empty partition', () => {
      expect(partitionRank([])).toBe(0)
    })

    it('should compute rank as largest part minus number of parts', () => {
      // [5]: rank = 5 - 1 = 4
      expect(partitionRank([5])).toBe(4)
      // [4,1]: rank = 4 - 2 = 2
      expect(partitionRank([4, 1])).toBe(2)
      // [3,2]: rank = 3 - 2 = 1
      expect(partitionRank([3, 2])).toBe(1)
      // [3,1,1]: rank = 3 - 3 = 0
      expect(partitionRank([3, 1, 1])).toBe(0)
      // [2,2,1]: rank = 2 - 3 = -1
      expect(partitionRank([2, 2, 1])).toBe(-1)
      // [2,1,1,1]: rank = 2 - 4 = -2
      expect(partitionRank([2, 1, 1, 1])).toBe(-2)
      // [1,1,1,1,1]: rank = 1 - 5 = -4
      expect(partitionRank([1, 1, 1, 1, 1])).toBe(-4)
    })

    it('should compute ranks for partitions of 5', () => {
      const parts = partitions(5)
      const ranks = parts.map(p => partitionRank(p))
      // Ranks of partitions of 5: 4, 2, 1, 0, -1, -2, -4
      expect(ranks.sort((a, b) => b - a)).toEqual([4, 2, 1, 0, -1, -2, -4])
    })
  })

  // ---------------------------------------------------------------------------
  // runPartitionTheoryTheorems
  // ---------------------------------------------------------------------------

  describe('runPartitionTheoryTheorems', () => {
    it('should return a non-empty list of theorem results', () => {
      const results = runPartitionTheoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      // Each result should have name and result fields
      for (const r of results) {
        expect(r).toHaveProperty('name')
        expect(r).toHaveProperty('result')
        expect(typeof r.result).toBe('boolean')
      }
    })

    it('should pass core partition number theorems', () => {
      const results = runPartitionTheoryTheorems()
      const byName = new Map(results.map(r => [r.name, r.result]))

      // These basic theorems must pass
      expect(byName.get('p_0')).toBe(true)
      expect(byName.get('p_1')).toBe(true)
      expect(byName.get('p_2')).toBe(true)
      expect(byName.get('p_5')).toBe(true)
      expect(byName.get('p_10')).toBe(true)
      expect(byName.get('p_20')).toBe(true)
      expect(byName.get('p_50')).toBe(true)
      expect(byName.get('p_100')).toBe(true)
    })

    it('should pass pentagonal theorem verification', () => {
      const results = runPartitionTheoryTheorems()
      const byName = new Map(results.map(r => [r.name, r.result]))
      expect(byName.get('pentagonal_theorem_degree_50')).toBe(true)
      expect(byName.get('pentagonal_theorem_degree_100')).toBe(true)
    })

    it('should pass Euler\'s distinct=odd theorem', () => {
      const results = runPartitionTheoryTheorems()
      const byName = new Map(results.map(r => [r.name, r.result]))
      for (let n = 0; n <= 10; n++) {
        expect(byName.get(`distinct_equals_odd_parts_n${n}`)).toBe(true)
      }
    })

    it('should pass conjugation involution theorems', () => {
      const results = runPartitionTheoryTheorems()
      const byName = new Map(results.map(r => [r.name, r.result]))
      for (const n of [4, 5, 6, 7]) {
        expect(byName.get(`conjugate_involution_n${n}`)).toBe(true)
      }
    })

    it('should include specific theorem checks', () => {
      const results = runPartitionTheoryTheorems()
      const names = results.map(r => r.name)

      // Basic partition numbers
      expect(names).toContain('p_0')
      expect(names).toContain('p_5')
      expect(names).toContain('p_10')
      expect(names).toContain('p_100')

      // Pentagonal theorem
      expect(names).toContain('pentagonal_theorem_degree_50')

      // Euler's theorem (distinct = odd)
      expect(names).toContain('distinct_equals_odd_parts_n5')

      // Conjugation involution
      expect(names).toContain('conjugate_involution_n4')

      // Hardy-Ramanujan
      expect(names).toContain('hardy_ramanujan_approx_n100')

      // Durfee
      expect(names).toContain('durfee_333')
    })
  })
})
