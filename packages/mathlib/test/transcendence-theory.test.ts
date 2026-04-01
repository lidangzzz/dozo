/**
 * Tests for Transcendence Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createTranscendenceTheoryEnv,
  isAlgebraic,
  isTranscendental,
  isAlgebraicDegree,
  liouvilleConstant,
  liouvilleCriterion,
  rationalApproximations,
  isGelfondSchneider,
  lindemannWeierstrassCriterion,
  expAlphaIsTranscendental,
  areAlgebraicallyIndependent,
  runTranscendenceTheoryTheorems
} from '../src/NumberTheory/TranscendenceTheory'

import { TRANSCENDENTALS, GELFOND_SCHNEIDER } from '../src/NumberTheory/TranscendenceTheory'

describe('Transcendence Theory', () => {
  describe('Algebraic Numbers', () => {
    it('should identify integers as algebraic', () => {
      expect(isAlgebraic(5)).toBe(true)
      expect(isAlgebraic(-3)).toBe(true)
      expect(isAlgebraic(0)).toBe(true)
    })

    it('should identify √2 as algebraic', () => {
      expect(isAlgebraic(Math.sqrt(2), 3)).toBe(true)
    })

    it('should identify √3 as algebraic', () => {
      expect(isAlgebraic(Math.sqrt(3), 3)).toBe(true)
    })

    it('should compute algebraic degree of √2', () => {
      const deg = isAlgebraicDegree(Math.sqrt(2), 3)
      expect(deg).toBeLessThanOrEqual(2)
    })

    it('should identify rationals as algebraic', () => {
      expect(isAlgebraic(1/2)).toBe(true)
      expect(isAlgebraic(3/4)).toBe(true)
    })
  })

  describe('Transcendental Numbers', () => {
    it('should identify e as likely transcendental (small degree)', () => {
      // e is transcendental but we can't prove it computationally
      // Just check it's not algebraic with small degree
      expect(isAlgebraic(Math.E, 1)).toBe(false)
    })

    it('should identify π as likely transcendental (small degree)', () => {
      expect(isAlgebraic(Math.PI, 1)).toBe(false)
    })

    it('should have transcendental constants', () => {
      expect(TRANSCENDENTALS.PI).toBeCloseTo(Math.PI)
      expect(TRANSCENDENTALS.E).toBeCloseTo(Math.E)
    })
  })

  describe('Liouville Constant', () => {
    it('should compute Liouville constant', () => {
      const L = liouvilleConstant(5)
      expect(L).toBeGreaterThan(0)
      expect(L).toBeLessThan(1)
    })

    it('should have specific Liouville value', () => {
      // L_5 = 10^(-1) + 10^(-2) + 10^(-6) + 10^(-24) + 10^(-120)
      const L = liouvilleConstant(5)
      expect(L).toBeCloseTo(0.11000100000000001, 5)
    })

    it('should satisfy Liouville criterion', () => {
      const L = liouvilleConstant(5)
      const approxs = rationalApproximations(L, 100)
      expect(liouvilleCriterion(L, approxs, 3)).toBe(true)
    })
  })

  describe('Rational Approximations', () => {
    it('should generate rational approximations to π', () => {
      const approxs = rationalApproximations(Math.PI, 100)
      expect(approxs.length).toBeGreaterThan(0)
      expect(approxs.some(a => a.q > 0)).toBe(true)
    })

    it('should have 22/7 as approximation to π', () => {
      const approxs = rationalApproximations(Math.PI, 100)
      const hasGoodApprox = approxs.some(a => a.p === 22 && a.q === 7)
      expect(hasGoodApprox).toBe(true)
    })

    it('should generate convergents to e', () => {
      const approxs = rationalApproximations(Math.E, 100)
      expect(approxs.length).toBeGreaterThan(0)
    })
  })

  describe('Gelfond-Schneider Theorem', () => {
    it('should have Gelfond-Schneider examples', () => {
      expect(GELFOND_SCHNEIDER.TWO_ROOT2).toBeCloseTo(Math.pow(2, Math.sqrt(2)))
      expect(GELFOND_SCHNEIDER.E_PI).toBeCloseTo(Math.pow(Math.E, Math.PI))
    })

    it('should identify 2^√2 as Gelfond-Schneider', () => {
      expect(isGelfondSchneider(2, Math.sqrt(2))).toBe(true)
    })

    it('should reject 2^2 (not irrational)', () => {
      expect(isGelfondSchneider(2, 2)).toBe(false)
    })

    it('should reject 1^√2 (base is 1)', () => {
      expect(isGelfondSchneider(1, Math.sqrt(2))).toBe(false)
    })
  })

  describe('Lindemann-Weierstrass Theorem', () => {
    it('should verify criterion for distinct algebraic numbers', () => {
      expect(lindemannWeierstrassCriterion([1, 2])).toBe(true)
    })

    it('should reject non-distinct numbers', () => {
      expect(lindemannWeierstrassCriterion([1, 1])).toBe(false)
    })

    it('should verify e^α is transcendental for α ≠ 0', () => {
      expect(expAlphaIsTranscendental(1)).toBe(true)
      expect(expAlphaIsTranscendental(Math.sqrt(2))).toBe(true)
    })

    it('should reject e^0 (which equals 1, algebraic)', () => {
      expect(expAlphaIsTranscendental(0)).toBe(false)
    })
  })

  describe('Algebraic Independence', () => {
    it('should check π and e are independent (numerically)', () => {
      // Can't prove this, but can check for small polynomial relations
      const independent = areAlgebraicallyIndependent(Math.PI, Math.E, 2, 5)
      expect(independent).toBe(true)
    })

    it('should find relation for algebraically dependent numbers', () => {
      // √2 and 2√2 are dependent (y = 2x)
      const sqrt2 = Math.sqrt(2)
      const independent = areAlgebraicallyIndependent(sqrt2, 2 * sqrt2, 2, 5)
      expect(independent).toBe(false)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createTranscendenceTheoryEnv()
      expect(env.has('Transcendental')).toBe(true)
      expect(env.has('Algebraic')).toBe(true)
      expect(env.has('AlgebraicIndependence')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runTranscendenceTheoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
