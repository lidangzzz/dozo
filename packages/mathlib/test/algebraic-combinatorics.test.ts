/**
 * Tests for Algebraic Combinatorics
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicCombinatoricsEnv,
  type Partition,
  isValidPartition,
  conjugatePartition,
  partitions,
  partitionCount,
  isStandardYoungTableau,
  tableauShape,
  hookLengthCount,
  schurFunction,
  completeHomogeneous,
  elementarySymmetric,
  powerSum,
  rskCorrespondence,
  verifyRSK,
  monomialSymmetric,
  runAlgebraicCombinatoricsTheorems,
} from '../src/Combinatorics/AlgebraicCombinatorics'

describe('Algebraic Combinatorics', () => {
  it('should create environment', () => {
    const env = createAlgebraicCombinatoricsEnv()
    expect(env.has('SymmetricFunction')).toBe(true)
    expect(env.has('SchurFunction')).toBe(true)
    expect(env.has('YoungTableau')).toBe(true)
  })

  // --- Partitions ---

  it('should validate partitions', () => {
    expect(isValidPartition([])).toBe(true)
    expect(isValidPartition([3, 2, 1])).toBe(true)
    expect(isValidPartition([5])).toBe(true)
    expect(isValidPartition([3, 3, 1])).toBe(true)
    expect(isValidPartition([3, 4, 1])).toBe(false) // not decreasing
    expect(isValidPartition([3, 0, 1])).toBe(false) // zero entry
    expect(isValidPartition([3, -1, 1])).toBe(false) // negative
  })

  it('should generate partitions', () => {
    const p4 = partitions(4)
    expect(p4.length).toBe(5) // [4],[3,1],[2,2],[2,1,1],[1,1,1,1]

    const p5 = partitions(5)
    expect(p5.length).toBe(7)

    const p0 = partitions(0)
    expect(p0.length).toBe(1) // [[]]
  })

  it('should compute partition counts', () => {
    expect(partitionCount(0)).toBe(1)
    expect(partitionCount(1)).toBe(1)
    expect(partitionCount(2)).toBe(2)
    expect(partitionCount(3)).toBe(3)
    expect(partitionCount(4)).toBe(5)
    expect(partitionCount(5)).toBe(7)
    expect(partitionCount(6)).toBe(11)
  })

  it('should compute conjugate partitions', () => {
    // [3,2,1] -> [3,2,1] (self-conjugate)
    const c1 = conjugatePartition([3, 2, 1])
    expect(c1).toEqual([3, 2, 1])

    // [4,2] -> [2,2,1,1]
    const c2 = conjugatePartition([4, 2])
    expect(c2).toEqual([2, 2, 1, 1])

    // [5] -> [1,1,1,1,1]
    const c3 = conjugatePartition([5])
    expect(c3).toEqual([1, 1, 1, 1, 1])

    // [] -> []
    const c4 = conjugatePartition([])
    expect(c4).toEqual([])
  })

  // --- Young tableaux ---

  it('should check standard Young tableaux', () => {
    expect(isStandardYoungTableau([[1, 2, 3]])).toBe(true)
    expect(isStandardYoungTableau([[1, 3], [2]])).toBe(true)
    expect(isStandardYoungTableau([[1, 2], [3, 4]])).toBe(true)
    expect(isStandardYoungTableau([[2, 1]])).toBe(false) // not row-increasing
    expect(isStandardYoungTableau([[2], [1]])).toBe(false) // not col-increasing
  })

  it('should extract tableau shape', () => {
    expect(tableauShape([[1, 2, 3]])).toEqual([3])
    expect(tableauShape([[1, 3], [2]])).toEqual([2, 1])
  })

  it('should compute hook length formula', () => {
    // [2,1]: hooks are (3,1),(1) -> 3!*1/(3*1*1) = 2
    expect(hookLengthCount([2, 1])).toBe(2)

    // [2,2]: hooks are (3,2),(2,1) -> 24/(3*2*2*1) = 2
    expect(hookLengthCount([2, 2])).toBe(2)

    // [3]: hooks are (3,2,1) -> 6/6 = 1
    expect(hookLengthCount([3])).toBe(1)

    // [3,2,1]: 720/(5*3*1*3*1*1) = 720/45 = 16
    expect(hookLengthCount([3, 2, 1])).toBe(16)

    // [4]: 24/(4*3*2*1) = 1
    expect(hookLengthCount([4])).toBe(1)

    // [2,1,1]: hooks (4,1),(2),(1) -> 24/(4*1*2*1) = 3
    expect(hookLengthCount([2, 1, 1])).toBe(3)
  })

  // --- Symmetric functions ---

  it('should compute elementary symmetric polynomials', () => {
    const x = [1, 2, 3]
    expect(elementarySymmetric(0, x)).toBe(1)
    expect(elementarySymmetric(1, x)).toBe(6)     // 1+2+3
    expect(elementarySymmetric(2, x)).toBe(11)    // 1*2+1*3+2*3
    expect(elementarySymmetric(3, x)).toBe(6)     // 1*2*3
    expect(elementarySymmetric(4, x)).toBe(0)     // n=3, k=4
  })

  it('should compute complete homogeneous symmetric polynomials', () => {
    const x = [1, 2, 3]
    expect(completeHomogeneous(0, x)).toBe(1)
    expect(completeHomogeneous(1, x)).toBe(6)     // 1+2+3
    expect(completeHomogeneous(2, x)).toBe(25)    // 1+4+9+2+3+6
  })

  it('should compute power sum symmetric polynomials', () => {
    const x = [1, 2, 3]
    expect(powerSum(0, x)).toBe(3)      // count of variables
    expect(powerSum(1, x)).toBe(6)      // 1+2+3
    expect(powerSum(2, x)).toBe(14)     // 1+4+9
    expect(powerSum(3, x)).toBe(36)     // 1+8+27
  })

  it('should compute Schur functions', () => {
    const x = [2, 3, 5]
    // s_{(1)} = h_1 = 10
    expect(Math.abs(schurFunction([1], x) - 10)).toBeLessThan(1e-6)

    // s_{(2)} = h_2 = 4+9+25+6+10+15 = 69
    expect(Math.abs(schurFunction([2], x) - 69)).toBeLessThan(1e-6)

    // s_{(1,1)} = e_2 = 6+10+15 = 31
    expect(Math.abs(schurFunction([1, 1], x) - 31)).toBeLessThan(1e-6)
  })

  it('should compute monomial symmetric functions', () => {
    const x = [1, 2, 3]
    // m_{(1)} = 1+2+3 = 6
    expect(monomialSymmetric([1], x)).toBe(6)

    // m_{(2)} = 1+4+9 = 14
    expect(monomialSymmetric([2], x)).toBe(14)
  })

  // --- RSK ---

  it('should compute RSK for identity permutation', () => {
    const { P, Q } = rskCorrespondence([1, 2, 3])
    expect(isStandardYoungTableau(P)).toBe(true)
    expect(isStandardYoungTableau(Q)).toBe(true)
    expect(tableauShape(P)).toEqual([3])
    expect(tableauShape(Q)).toEqual([3])
  })

  it('should compute RSK for reverse permutation', () => {
    const { P, Q } = rskCorrespondence([3, 2, 1])
    expect(isStandardYoungTableau(P)).toBe(true)
    expect(isStandardYoungTableau(Q)).toBe(true)
    // Shape should be [1,1,1]
    expect(tableauShape(P)).toEqual([1, 1, 1])
  })

  it('should produce P and Q of same shape', () => {
    expect(verifyRSK([2, 1, 3])).toBe(true)
    expect(verifyRSK([3, 2, 1])).toBe(true)
    expect(verifyRSK([1, 3, 2])).toBe(true)
    expect(verifyRSK([3, 1, 2, 4])).toBe(true)
    expect(verifyRSK([4, 2, 3, 1])).toBe(true)
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runAlgebraicCombinatoricsTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
