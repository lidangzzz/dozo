/**
 * Tests for p-adic Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createPAdicAnalysisEnv,
  pAdicValuation,
  pAdicNorm,
  pAdicDistance,
  verifyUltrametricInequality,
  verifyValuationProperty,
  pAdicExpansion,
  fromPAdicExpansion,
  henselLift,
  isPAdicInteger,
  legendreSymbol,
  isSquareInQp,
  runPAdicAnalysisTheorems
} from '../src/NumberTheory/PAdicAnalysis'

describe('p-adic Analysis', () => {
  describe('p-adic Valuation', () => {
    it('should compute v_2(12) = 2', () => {
      expect(pAdicValuation(12, 2)).toBe(2) // 12 = 4*3 = 2² * 3
    })

    it('should compute v_3(18) = 2', () => {
      expect(pAdicValuation(18, 3)).toBe(2) // 18 = 9*2 = 3² * 2
    })

    it('should compute v_5(1) = 0', () => {
      expect(pAdicValuation(1, 5)).toBe(0)
    })

    it('should compute v_p(0) = ∞', () => {
      expect(pAdicValuation(0, 3)).toBe(Infinity)
    })

    it('should handle negative numbers', () => {
      expect(pAdicValuation(-12, 2)).toBe(2)
    })
  })

  describe('p-adic Norm', () => {
    it('should compute |12|_2 = 1/4', () => {
      expect(pAdicNorm(12, 2)).toBe(0.25)
    })

    it('should compute |0|_p = 0', () => {
      expect(pAdicNorm(0, 3)).toBe(0)
    })

    it('should compute |1|_p = 1', () => {
      expect(pAdicNorm(1, 7)).toBe(1)
    })

    it('should compute |9|_3 = 1/9', () => {
      expect(pAdicNorm(9, 3)).toBeCloseTo(1/9)
    })

    it('should compute |5|_5 = 1/5', () => {
      expect(pAdicNorm(5, 5)).toBe(0.2)
    })
  })

  describe('p-adic Distance', () => {
    it('should compute d_p(1, 17) for p=2', () => {
      const d = pAdicDistance(1, 17, 2)
      expect(d).toBeCloseTo(1/16) // |1-17|_2 = |-16|_2 = 2^{-4}
    })

    it('should compute d_p(0, 9) for p=3', () => {
      const d = pAdicDistance(0, 9, 3)
      expect(d).toBeCloseTo(1/9) // |9|_3 = 3^{-2}
    })
  })

  describe('Ultrametric Inequality', () => {
    it('should satisfy ultrametric inequality', () => {
      expect(verifyUltrametricInequality(3, 6, 3)).toBe(true)
    })

    it('should satisfy |a+b|_p <= max(|a|_p, |b|_p)', () => {
      expect(verifyUltrametricInequality(4, 4, 2)).toBe(true)
    })

    it('should satisfy stronger equality when norms differ', () => {
      // If |a|_p != |b|_p, then |a+b|_p = max(|a|_p, |b|_p)
      const a = 1
      const b = 2
      const normA = pAdicNorm(a, 2)
      const normB = pAdicNorm(b, 2)
      const normSum = pAdicNorm(a + b, 2)
      if (Math.abs(normA - normB) > 1e-10) {
        expect(normSum).toBeCloseTo(Math.max(normA, normB))
      }
    })
  })

  describe('p-adic Expansion', () => {
    it('should expand 13 in base 2', () => {
      const expansion = pAdicExpansion(13, 2) // 13 = 1 + 0*2 + 1*4 + 1*8
      expect(expansion).toEqual([1, 0, 1, 1])
    })

    it('should expand 0', () => {
      expect(pAdicExpansion(0, 2)).toEqual([0])
    })

    it('should expand 15 in base 3', () => {
      const expansion = pAdicExpansion(15, 3) // 15 = 0 + 2*3 + 1*9
      expect(expansion[0]).toBe(0)
      expect(expansion[1]).toBe(2)
      expect(expansion[2]).toBe(1)
    })
  })

  describe('Reconstruction from Expansion', () => {
    it('should reconstruct 13 from base 2 expansion', () => {
      expect(fromPAdicExpansion([1, 0, 1, 1], 2)).toBe(13)
    })

    it('should reconstruct 0', () => {
      expect(fromPAdicExpansion([0], 2)).toBe(0)
    })
  })

  describe('Legendre Symbol', () => {
    it('should compute (2/7) = 1', () => {
      expect(legendreSymbol(2, 7)).toBe(1) // 3² ≡ 2 (mod 7)
    })

    it('should compute (3/7) = -1', () => {
      expect(legendreSymbol(3, 7)).toBe(-1)
    })

    it('should compute (7/7) = 0', () => {
      expect(legendreSymbol(7, 7)).toBe(0)
    })

    it('should compute (1/p) = 1 for any p', () => {
      expect(legendreSymbol(1, 5)).toBe(1)
      expect(legendreSymbol(1, 7)).toBe(1)
    })

    it('should compute (-1/5) = 1', () => {
      expect(legendreSymbol(-1, 5)).toBe(1) // (-1)^((5-1)/2) = 1
    })

    it('should compute (-1/7) = -1', () => {
      expect(legendreSymbol(-1, 7)).toBe(-1) // (-1)^((7-1)/2) = -1
    })
  })

  describe('Is Square in Q_p', () => {
    it('should identify 4 as square in Q_2', () => {
      expect(isSquareInQp(4, 2)).toBe(true)
    })

    it('should identify 2 as square in Q_7', () => {
      expect(isSquareInQp(2, 7)).toBe(true)
    })

    it('should identify 0 as square', () => {
      expect(isSquareInQp(0, 3)).toBe(true)
    })

    it('should identify 3 as not square in Q_7', () => {
      expect(isSquareInQp(3, 7)).toBe(false)
    })
  })

  describe('p-adic Integers', () => {
    it('should identify 1/3 as Z_2 integer', () => {
      expect(isPAdicInteger(1, 3, 2)).toBe(true)
    })

    it('should identify 1/2 as not Z_2 integer', () => {
      expect(isPAdicInteger(1, 2, 2)).toBe(false)
    })

    it('should identify 5/3 as Z_2 integer', () => {
      expect(isPAdicInteger(5, 3, 2)).toBe(true)
    })

    it('should identify 5/2 as not Z_2 integer', () => {
      expect(isPAdicInteger(5, 2, 2)).toBe(false)
    })
  })

  describe('Hensel\'s Lemma', () => {
    it('should lift sqrt(2) mod 7 to mod 7^3', () => {
      const f = (x: number) => x * x - 2
      const fPrime = (x: number) => 2 * x
      const root = henselLift(f, fPrime, 3, 7, 3) // 3² ≡ 2 (mod 7)
      expect(root).not.toBeNull()
      if (root) {
        expect(Math.abs(f(root)) % 343).toBe(0)
      }
    })

    it('should fail when f\'(x) ≡ 0 (mod p)', () => {
      const f = (x: number) => (x - 1) * (x - 1)
      const fPrime = (x: number) => 2 * (x - 1)
      const root = henselLift(f, fPrime, 1, 2, 3) // f'(1) = 0 ≡ 0 (mod 2)
      expect(root).toBeNull()
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createPAdicAnalysisEnv()
      expect(env.has('PAdic')).toBe(true)
      expect(env.has('PAdicValuation')).toBe(true)
      expect(env.has('PAdicNorm')).toBe(true)
      expect(env.has('PAdicInteger')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runPAdicAnalysisTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
