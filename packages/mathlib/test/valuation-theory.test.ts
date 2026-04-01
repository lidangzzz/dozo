/**
 * Tests for Valuation Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createValuationTheoryEnv,
  Valuation,
  createTrivialValuation,
  createPadicValuation,
  createArchimedeanValuation,
  isValidValuation,
  AbsoluteValue,
  createOrdinaryAbsoluteValue,
  createPadicAbsoluteValue,
  isValidAbsoluteValue,
  ValuationRing,
  createValuationRing,
  createPadicValuationRing,
  PadicNumber,
  intToPadic,
  padicExpansion,
  padicValFromExpansion,
  addPadic,
  scalePadic,
  henselConditions,
  henselLift,
  smallPrimes,
  primeFactorization,
  runValuationTheoryTheorems
} from '../src/NumberTheory/ValuationTheory'

describe('Valuation Theory', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createValuationTheoryEnv()
      expect(env.has('Valuation')).toBe(true)
      expect(env.has('ValuedField')).toBe(true)
      expect(env.has('Completion')).toBe(true)
      expect(env.has('Ostrowski')).toBe(true)
    })
  })

  describe('p-adic Valuation', () => {
    it('should compute 2-adic valuation', () => {
      const v = createPadicValuation(2)
      expect(v.val(0)).toBe(Infinity)
      expect(v.val(1)).toBe(0)
      expect(v.val(2)).toBe(1)
      expect(v.val(4)).toBe(2)
      expect(v.val(8)).toBe(3)
    })

    it('should compute 3-adic valuation', () => {
      const v = createPadicValuation(3)
      expect(v.val(0)).toBe(Infinity)
      expect(v.val(1)).toBe(0)
      expect(v.val(3)).toBe(1)
      expect(v.val(9)).toBe(2)
      expect(v.val(27)).toBe(3)
      expect(v.val(6)).toBe(1)
    })

    it('should compute 5-adic valuation', () => {
      const v = createPadicValuation(5)
      expect(v.val(25)).toBe(2)
      expect(v.val(125)).toBe(3)
      expect(v.val(5)).toBe(1)
    })

    it('should satisfy multiplicativity', () => {
      const v = createPadicValuation(2)
      expect(v.val(4 * 8)).toBe(v.val(4) + v.val(8))
      expect(v.val(6 * 12)).toBe(v.val(6) + v.val(12))
    })

    it('should throw for non-prime', () => {
      expect(() => createPadicValuation(4)).toThrow()
    })
  })

  describe('Trivial Valuation', () => {
    it('should assign 0 to all non-zero elements', () => {
      const v = createTrivialValuation(0, 1,
        (x) => x === 0,
        (a, b) => a + b,
        (a, b) => a * b
      )
      expect(v.val(0)).toBe(Infinity)
      expect(v.val(1)).toBe(0)
      expect(v.val(42)).toBe(0)
    })
  })

  describe('Absolute Values', () => {
    it('should compute ordinary absolute value', () => {
      const av = createOrdinaryAbsoluteValue()
      expect(av.abs(-5)).toBe(5)
      expect(av.abs(0)).toBe(0)
      expect(av.abs(3)).toBe(3)
    })

    it('should compute p-adic absolute value', () => {
      const av = createPadicAbsoluteValue(2)
      expect(av.abs(0)).toBe(0)
      expect(av.abs(1)).toBe(1)
      expect(Math.abs(av.abs(8) - 0.125)).toBeLessThan(1e-10)
      expect(Math.abs(av.abs(4) - 0.25)).toBeLessThan(1e-10)
    })

    it('should satisfy p-adic absolute value multiplicativity', () => {
      const av = createPadicAbsoluteValue(3)
      const a = 9, b = 27
      expect(Math.abs(av.abs(a * b) - av.abs(a) * av.abs(b))).toBeLessThan(1e-10)
    })

    it('should satisfy ultrametric inequality for p-adic', () => {
      const av = createPadicAbsoluteValue(2)
      expect(av.isUltrametric).toBe(true)
      expect(av.abs(3 + 4)).toBeLessThanOrEqual(Math.max(av.abs(3), av.abs(4)))
    })

    it('should validate ordinary absolute value', () => {
      const av = createOrdinaryAbsoluteValue()
      expect(isValidAbsoluteValue(av, [-2, -1, 0, 1, 2])).toBe(true)
    })

    it('should validate p-adic absolute value', () => {
      const av = createPadicAbsoluteValue(2)
      expect(isValidAbsoluteValue(av, [0, 1, 2, 3, 4, 6])).toBe(true)
    })
  })

  describe('Valuation Ring', () => {
    it('should create p-adic valuation ring', () => {
      const ring = createPadicValuationRing(5)
      expect(ring.isInRing(1)).toBe(true)
      expect(ring.isInRing(5)).toBe(true)
      expect(ring.isUnit(1)).toBe(true)
      expect(ring.isUnit(2)).toBe(true)
      expect(ring.isUnit(5)).toBe(false)
    })
  })

  describe('p-adic Numbers', () => {
    it('should convert integer to p-adic', () => {
      const p = intToPadic(8, 2)
      expect(p.startExp).toBe(3)
      expect(p.digits.length).toBe(1)
      expect(p.digits[0]).toBe(1)
    })

    it('should convert 42 to 2-adic', () => {
      const p = intToPadic(42, 2)
      expect(p.startExp).toBe(1)
      // 42 = 2 * (1 + 2^2 + 2^4) = 2 + 8 + 32
      expect(p.digits.length).toBe(5)
    })

    it('should compute p-adic expansion', () => {
      const digits = padicExpansion(42, 2)
      // 42 in binary: 101010
      expect(digits[0]).toBe(0)
      expect(digits[1]).toBe(1)
      expect(digits[2]).toBe(0)
      expect(digits[3]).toBe(1)
    })

    it('should add p-adic numbers', () => {
      const a = intToPadic(3, 2)
      const b = intToPadic(5, 2)
      const c = addPadic(a, b)
      // 3 + 5 = 8 = 2^3
      expect(c.startExp).toBe(3)
    })
  })

  describe('Hensel\'s Lemma', () => {
    it('should check Hensel conditions', () => {
      // x^2 ≡ 2 (mod 7): x=3, 3^2=9≡2, f'(3)=6≢0
      expect(henselConditions(x => x * x - 2, x => 2 * x, 3, 7)).toBe(true)
    })

    it('should fail Hensel conditions when derivative is zero', () => {
      // x^2 ≡ 0 (mod 2): x=0, f'(0)=0
      expect(henselConditions(x => x * x, x => 2 * x, 0, 2)).toBe(false)
    })
  })

  describe('Prime Functions', () => {
    it('should list small primes', () => {
      const primes = smallPrimes(20)
      expect(primes).toEqual([2, 3, 5, 7, 11, 13, 17, 19])
    })

    it('should compute prime factorization', () => {
      const factors = primeFactorization(60)
      expect(factors.get(2)).toBe(2)
      expect(factors.get(3)).toBe(1)
      expect(factors.get(5)).toBe(1)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runValuationTheoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
