/**
 * Tests for Semiring (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSemiringEnv,
  semiringAdd,
  semiringMul,
  semiringZero,
  semiringOne,
  isSemiring,
  isCommutativeSemiring,
  isRing,
  tropicalSemiring,
  booleanSemiring,
  probabilitySemiring,
  semiringFromRing,
  semiringPower,
  semiringSum,
  semiringMatrixAdd,
  semiringMatrixMul,
  semiringClosure,
  modSemiring,
  runSemiringTheorems,
  type Semiring,
} from '../src/Algebra/Semiring.js'

describe('Semiring', () => {
  it('should create environment with semiring definitions', () => {
    const env = createSemiringEnv()
    expect(env.has('Semiring')).toBe(true)
    expect(env.has('Carrier')).toBe(true)
    expect(env.has('Add')).toBe(true)
    expect(env.has('Mul')).toBe(true)
  })

  // --- Basic operations ---
  describe('basic operations', () => {
    it('should perform semiring addition', () => {
      const sr = booleanSemiring
      expect(semiringAdd(sr, 0, 1)).toBe(1)
      expect(semiringAdd(sr, 0, 0)).toBe(0)
      expect(semiringAdd(sr, 1, 1)).toBe(1)
    })

    it('should perform semiring multiplication', () => {
      const sr = booleanSemiring
      expect(semiringMul(sr, 1, 1)).toBe(1)
      expect(semiringMul(sr, 1, 0)).toBe(0)
      expect(semiringMul(sr, 0, 1)).toBe(0)
    })

    it('should return zero element', () => {
      expect(semiringZero(booleanSemiring)).toBe(0)
      expect(semiringZero(tropicalSemiring)).toBe(Infinity)
      expect(semiringZero(probabilitySemiring)).toBe(0)
    })

    it('should return one element', () => {
      expect(semiringOne(booleanSemiring)).toBe(1)
      expect(semiringOne(tropicalSemiring)).toBe(0)
      expect(semiringOne(probabilitySemiring)).toBe(1)
    })
  })

  // --- Property checks ---
  describe('property checks', () => {
    it('should verify boolean semiring is a semiring', () => {
      expect(isSemiring(booleanSemiring, [0, 1])).toBe(true)
    })

    it('should verify boolean semiring is commutative', () => {
      expect(isCommutativeSemiring(booleanSemiring, [0, 1])).toBe(true)
    })

    it('should verify probability semiring is a semiring', () => {
      expect(isSemiring(probabilitySemiring, [0, 0.5, 1])).toBe(true)
    })

    it('should verify tropical semiring is a semiring', () => {
      expect(isSemiring(tropicalSemiring, [1, 2, 3])).toBe(true)
    })

    it('should verify Z/5Z modular semiring is a semiring', () => {
      const z5 = modSemiring(5)
      expect(isSemiring(z5, [0, 1, 2, 3, 4])).toBe(true)
    })

    it('should verify Z/5Z is a commutative semiring', () => {
      const z5 = modSemiring(5)
      expect(isCommutativeSemiring(z5, [0, 1, 2, 3, 4])).toBe(true)
    })

    it('should detect Z/5Z as a ring', () => {
      const z5Ring: Semiring<number> & { neg: (a: number) => number } = {
        ...modSemiring(5),
        neg: (a) => ((-a) % 5 + 5) % 5,
      }
      expect(isRing(z5Ring, [0, 1, 2, 3, 4])).toBe(true)
    })
  })

  // --- Tropical semiring ---
  describe('tropical semiring', () => {
    it('should use min as addition', () => {
      expect(tropicalSemiring.add(2, 3)).toBe(2)
      expect(tropicalSemiring.add(5, 1)).toBe(1)
    })

    it('should use + as multiplication', () => {
      expect(tropicalSemiring.mul(2, 3)).toBe(5)
      expect(tropicalSemiring.mul(0, 5)).toBe(5)
    })

    it('should have Infinity as additive identity', () => {
      expect(tropicalSemiring.add(Infinity, 5)).toBe(5)
      expect(tropicalSemiring.add(5, Infinity)).toBe(5)
    })

    it('should have 0 as multiplicative identity', () => {
      expect(tropicalSemiring.mul(0, 5)).toBe(5)
      expect(tropicalSemiring.mul(5, 0)).toBe(5)
    })
  })

  // --- Boolean semiring ---
  describe('boolean semiring', () => {
    it('should use OR as addition', () => {
      expect(booleanSemiring.add(0, 0)).toBe(0)
      expect(booleanSemiring.add(0, 1)).toBe(1)
      expect(booleanSemiring.add(1, 0)).toBe(1)
      expect(booleanSemiring.add(1, 1)).toBe(1)
    })

    it('should use AND as multiplication', () => {
      expect(booleanSemiring.mul(0, 0)).toBe(0)
      expect(booleanSemiring.mul(0, 1)).toBe(0)
      expect(booleanSemiring.mul(1, 0)).toBe(0)
      expect(booleanSemiring.mul(1, 1)).toBe(1)
    })
  })

  // --- Probability semiring ---
  describe('probability semiring', () => {
    it('should use regular addition and multiplication', () => {
      expect(probabilitySemiring.add(0.3, 0.4)).toBeCloseTo(0.7)
      expect(probabilitySemiring.mul(0.3, 0.4)).toBeCloseTo(0.12)
    })
  })

  // --- semiringFromRing ---
  describe('semiringFromRing', () => {
    it('should create semiring from ring operations', () => {
      const sr = semiringFromRing(
        (a, b) => a + b, 0,
        (a, b) => a * b, 1,
        (a, b) => a === b
      )
      expect(sr.add(3, 4)).toBe(7)
      expect(sr.mul(3, 4)).toBe(12)
      expect(sr.zero).toBe(0)
      expect(sr.one).toBe(1)
      expect(isSemiring(sr, [0, 1, 2])).toBe(true)
    })
  })

  // --- Power ---
  describe('semiringPower', () => {
    const intSR = semiringFromRing(
      (a, b) => a + b, 0,
      (a, b) => a * b, 1,
      (a, b) => a === b
    )

    it('should compute 2^3 = 8', () => {
      expect(semiringPower(intSR, 2, 3)).toBe(8)
    })

    it('should compute x^0 = 1 (multiplicative identity)', () => {
      expect(semiringPower(intSR, 5, 0)).toBe(1)
    })

    it('should compute x^1 = x', () => {
      expect(semiringPower(intSR, 7, 1)).toBe(7)
    })

    it('should compute boolean power: 1^n = 1', () => {
      expect(semiringPower(booleanSemiring, 1, 5)).toBe(1)
    })

    it('should compute boolean power: 0^n = 0 for n > 0', () => {
      expect(semiringPower(booleanSemiring, 0, 3)).toBe(0)
    })
  })

  // --- Sum ---
  describe('semiringSum', () => {
    const intSR = semiringFromRing(
      (a, b) => a + b, 0,
      (a, b) => a * b, 1,
      (a, b) => a === b
    )

    it('should sum a list of integers', () => {
      expect(semiringSum(intSR, [1, 2, 3, 4])).toBe(10)
    })

    it('should return zero for empty list', () => {
      expect(semiringSum(intSR, [])).toBe(0)
    })

    it('should compute boolean OR-sum', () => {
      expect(semiringSum(booleanSemiring, [0, 0, 0])).toBe(0)
      expect(semiringSum(booleanSemiring, [0, 1, 0])).toBe(1)
    })
  })

  // --- Matrix operations ---
  describe('matrix operations', () => {
    it('should add boolean matrices', () => {
      const a = [[0, 1], [1, 0]]
      const b = [[1, 0], [0, 1]]
      const sum = semiringMatrixAdd(booleanSemiring, a, b)
      expect(sum).toEqual([[1, 1], [1, 1]])
    })

    it('should multiply boolean matrices', () => {
      const a = [[1, 1], [0, 1]]
      const b = [[1, 0], [1, 1]]
      const prod = semiringMatrixMul(booleanSemiring, a, b)
      expect(prod).toEqual([[1, 1], [1, 1]])
    })

    it('should multiply tropical matrices', () => {
      const a = [[1, 3], [2, 4]]
      const b = [[5, 1], [2, 6]]
      const prod = semiringMatrixMul(tropicalSemiring, a, b)
      expect(prod[0][0]).toBe(5) // min(1+5, 3+2) = min(6,5) = 5
      expect(prod[0][1]).toBe(2) // min(1+1, 3+6) = min(2,9) = 2
      expect(prod[1][0]).toBe(6) // min(2+5, 4+2) = min(7,6) = 6
      expect(prod[1][1]).toBe(3) // min(2+1, 4+6) = min(3,10) = 3
    })

    it('should compute identity matrix product correctly', () => {
      const identity = [[1, 0], [0, 1]]
      const a = [[1, 1], [1, 1]]
      const prod = semiringMatrixMul(booleanSemiring, identity, a)
      expect(prod).toEqual([[1, 1], [1, 1]])
    })
  })

  // --- Matrix closure ---
  describe('matrix closure', () => {
    it('should compute reachability via closure over boolean semiring', () => {
      // Graph: 0 -> 1 -> 2
      const adj = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
      const closure = semiringClosure(booleanSemiring, adj, 3)
      // 0 can reach 0,1,2; 1 can reach 1,2; 2 can reach 2
      expect(closure[0][0]).toBe(1)
      expect(closure[0][1]).toBe(1)
      expect(closure[0][2]).toBe(1)
      expect(closure[1][0]).toBe(0)
      expect(closure[1][1]).toBe(1)
      expect(closure[1][2]).toBe(1)
      expect(closure[2][0]).toBe(0)
      expect(closure[2][1]).toBe(0)
      expect(closure[2][2]).toBe(1)
    })
  })

  // --- Modular semiring ---
  describe('modular semiring', () => {
    it('should perform arithmetic mod n', () => {
      const z4 = modSemiring(4)
      expect(z4.add(3, 2)).toBe(1)
      expect(z4.mul(3, 2)).toBe(2)
      expect(z4.zero).toBe(0)
      expect(z4.one).toBe(1)
    })
  })

  // --- Theorems ---
  it('should pass all semiring theorem tests', () => {
    const results = runSemiringTheorems()
    expect(results.length).toBeGreaterThanOrEqual(20)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
