/**
 * Tests for Cardinal Arithmetic (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCardinalArithmeticEnv,
  setSize,
  cartesianProductSize,
  powerSetSize,
  isCountable,
  cantorDiagonal,
  schroederBernstein,
  cardinalExponentiation,
  stirlingFirst,
  stirlingSecond,
  bellNumber,
  partitionCount,
  binomialCoefficient,
  binomialIdentity,
  konigsTheorem,
  bijectionCount,
  unionSize,
  intersectionSize,
  runCardinalArithmeticTheorems,
} from '../src/SetTheory/CardinalArithmetic'

describe('Cardinal Arithmetic', () => {
  it('should create environment', () => {
    const env = createCardinalArithmeticEnv()
    expect(env.has('CardinalArithmetic')).toBe(true)
    expect(env.has('CountableSet')).toBe(true)
    expect(env.has('Bijection')).toBe(true)
  })

  // Set size
  describe('setSize', () => {
    it('should compute cardinality of finite sets', () => {
      expect(setSize([1, 2, 3])).toBe(3)
      expect(setSize([1, 1, 2])).toBe(2)
      expect(setSize([])).toBe(0)
      expect(setSize(['a', 'b', 'c', 'd'])).toBe(4)
    })
  })

  // Cartesian product size
  describe('cartesianProductSize', () => {
    it('should compute |A x B| = |A| * |B|', () => {
      expect(cartesianProductSize(3, 4)).toBe(12)
      expect(cartesianProductSize(0, 5)).toBe(0)
      expect(cartesianProductSize(1, 1)).toBe(1)
    })
  })

  // Power set size
  describe('powerSetSize', () => {
    it('should compute |P(A)| = 2^|A|', () => {
      expect(powerSetSize(0)).toBe(1)
      expect(powerSetSize(1)).toBe(2)
      expect(powerSetSize(3)).toBe(8)
      expect(powerSetSize(10)).toBe(1024)
    })
  })

  // Countable check
  describe('isCountable', () => {
    it('should identify finite sets as countable', () => {
      expect(isCountable(0)).toBe(true)
      expect(isCountable(5)).toBe(true)
      expect(isCountable(1000000)).toBe(true)
    })

    it('should identify non-finite as not countable', () => {
      expect(isCountable(Infinity)).toBe(false)
      expect(isCountable(-1)).toBe(false)
    })
  })

  // Cantor diagonal
  describe('cantorDiagonal', () => {
    it('should produce a set not in the range of f', () => {
      const f: boolean[][] = [
        [true, false, false],
        [false, true, false],
        [false, false, true],
      ]
      const D = cantorDiagonal(f)
      // D should differ from every f(i) in at least one position
      for (let i = 0; i < f.length; i++) {
        expect(D[i]).toBe(!f[i][i])
      }
    })

    it('should work for a trivial case', () => {
      const f: boolean[][] = [
        [false, false],
        [false, false],
      ]
      const D = cantorDiagonal(f)
      expect(D[0]).toBe(true)
      expect(D[1]).toBe(true)
    })
  })

  // Schroder-Bernstein
  describe('schroederBernstein', () => {
    it('should verify for equal-sized sets with identity injections', () => {
      expect(schroederBernstein(3, 3, [0, 1, 2], [0, 1, 2])).toBe(true)
    })

    it('should reject for different-sized sets', () => {
      // Both injections can't exist for different sizes
      expect(schroederBernstein(2, 3, [0, 1], [0, 1])).toBe(false)
    })

    it('should work with non-trivial injections', () => {
      // A={0,1,2}, B={0,1,2}, f=[2,0,1], g=[1,2,0]
      expect(schroederBernstein(3, 3, [2, 0, 1], [1, 2, 0])).toBe(true)
    })
  })

  // Stirling numbers of the first kind
  describe('stirlingFirst', () => {
    it('should compute correct values', () => {
      expect(stirlingFirst(0, 0)).toBe(1)
      expect(stirlingFirst(1, 1)).toBe(1)
      expect(stirlingFirst(2, 1)).toBe(1)
      expect(stirlingFirst(2, 2)).toBe(1)
      expect(stirlingFirst(3, 1)).toBe(2)
      expect(stirlingFirst(3, 2)).toBe(3)
      expect(stirlingFirst(3, 3)).toBe(1)
      expect(stirlingFirst(4, 1)).toBe(6)
      expect(stirlingFirst(4, 2)).toBe(11)
      expect(stirlingFirst(4, 3)).toBe(6)
      expect(stirlingFirst(4, 4)).toBe(1)
    })

    it('should return 0 for k > n', () => {
      expect(stirlingFirst(3, 5)).toBe(0)
    })
  })

  // Stirling numbers of the second kind
  describe('stirlingSecond', () => {
    it('should compute correct values', () => {
      expect(stirlingSecond(0, 0)).toBe(1)
      expect(stirlingSecond(1, 1)).toBe(1)
      expect(stirlingSecond(2, 1)).toBe(1)
      expect(stirlingSecond(2, 2)).toBe(1)
      expect(stirlingSecond(3, 1)).toBe(1)
      expect(stirlingSecond(3, 2)).toBe(3)
      expect(stirlingSecond(3, 3)).toBe(1)
      expect(stirlingSecond(4, 1)).toBe(1)
      expect(stirlingSecond(4, 2)).toBe(7)
      expect(stirlingSecond(4, 3)).toBe(6)
      expect(stirlingSecond(4, 4)).toBe(1)
      expect(stirlingSecond(5, 1)).toBe(1)
      expect(stirlingSecond(5, 2)).toBe(15)
      expect(stirlingSecond(5, 3)).toBe(25)
    })

    it('should return 0 for k > n', () => {
      expect(stirlingSecond(3, 5)).toBe(0)
    })
  })

  // Bell numbers
  describe('bellNumber', () => {
    it('should compute correct values', () => {
      expect(bellNumber(0)).toBe(1)
      expect(bellNumber(1)).toBe(1)
      expect(bellNumber(2)).toBe(2)
      expect(bellNumber(3)).toBe(5)
      expect(bellNumber(4)).toBe(15)
      expect(bellNumber(5)).toBe(52)
      expect(bellNumber(6)).toBe(203)
    })
  })

  // Partition counting
  describe('partitionCount', () => {
    it('should compute correct values', () => {
      expect(partitionCount(0)).toBe(1)
      expect(partitionCount(1)).toBe(1)
      expect(partitionCount(2)).toBe(2)
      expect(partitionCount(3)).toBe(3)
      expect(partitionCount(4)).toBe(5)
      expect(partitionCount(5)).toBe(7)
      expect(partitionCount(6)).toBe(11)
      expect(partitionCount(7)).toBe(15)
      expect(partitionCount(8)).toBe(22)
      expect(partitionCount(10)).toBe(42)
    })

    it('should compute larger partition numbers', () => {
      expect(partitionCount(15)).toBe(176)
      expect(partitionCount(20)).toBe(627)
    })
  })

  // Binomial coefficient
  describe('binomialCoefficient', () => {
    it('should compute correct values', () => {
      expect(binomialCoefficient(0, 0)).toBe(1)
      expect(binomialCoefficient(5, 0)).toBe(1)
      expect(binomialCoefficient(5, 1)).toBe(5)
      expect(binomialCoefficient(5, 2)).toBe(10)
      expect(binomialCoefficient(5, 3)).toBe(10)
      expect(binomialCoefficient(5, 5)).toBe(1)
      expect(binomialCoefficient(10, 3)).toBe(120)
    })

    it('should return 0 for invalid inputs', () => {
      expect(binomialCoefficient(5, -1)).toBe(0)
      expect(binomialCoefficient(5, 6)).toBe(0)
    })
  })

  // Binomial identities
  describe('binomialIdentity', () => {
    it('should satisfy all identities for n=10', () => {
      const ids = binomialIdentity(10)
      expect(ids.symmetry).toBe(true)
      expect(ids.pascalRow).toBe(true)
      expect(ids.hockeyStick).toBe(true)
      expect(ids.vandermonde).toBe(true)
    })

    it('should satisfy all identities for n=8', () => {
      const ids = binomialIdentity(8)
      expect(ids.symmetry).toBe(true)
      expect(ids.pascalRow).toBe(true)
      expect(ids.hockeyStick).toBe(true)
      expect(ids.vandermonde).toBe(true)
    })
  })

  // Konig's theorem
  describe('konigsTheorem', () => {
    it('should hold for valid sequences', () => {
      expect(konigsTheorem([1, 2, 3], [3, 4, 5])).toBe(true)
      expect(konigsTheorem([1, 1], [2, 2])).toBe(true)
    })

    it('should reject when a_i >= b_i', () => {
      expect(konigsTheorem([3, 2], [2, 3])).toBe(false)
    })
  })

  // Bijections count
  describe('bijectionCount', () => {
    it('should equal n!', () => {
      expect(bijectionCount(0)).toBe(1)
      expect(bijectionCount(1)).toBe(1)
      expect(bijectionCount(2)).toBe(2)
      expect(bijectionCount(3)).toBe(6)
      expect(bijectionCount(4)).toBe(24)
      expect(bijectionCount(5)).toBe(120)
    })
  })

  // Cardinal exponentiation
  describe('cardinalExponentiation', () => {
    it('should compute n^k', () => {
      expect(cardinalExponentiation(2, 0)).toBe(1)
      expect(cardinalExponentiation(2, 3)).toBe(8)
      expect(cardinalExponentiation(3, 4)).toBe(81)
    })
  })

  // Union / intersection sizes
  describe('unionSize and intersectionSize', () => {
    it('should compute correctly', () => {
      expect(unionSize(5, 7, 3)).toBe(9)
      expect(intersectionSize(5, 7, 9)).toBe(3)
    })
  })

  it('should pass all theorem tests', () => {
    const results = runCardinalArithmeticTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
