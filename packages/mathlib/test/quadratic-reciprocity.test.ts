/**
 * Tests for Quadratic Reciprocity (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createQuadraticReciprocityEnv,
  legendreSymbol,
  isQuadraticResidue,
  quadraticResidues,
  gaussLemma,
  eisensteinLemma,
  jacobiSymbol,
  kroneckerSymbol,
  quadraticReciprocityLaw,
  firstSupplement,
  secondSupplement,
  quadraticCongruenceSolvable,
  solveQuadraticCongruence,
  isSumOfTwoSquares,
  sumOfTwoSquares,
  isSumOfSquareAndTwiceSquare,
  sumOfSquareAndTwiceSquare,
  isSumOfSquareAndThriceSquare,
  sumOfSquareAndThriceSquare,
  countQuadraticResidues,
  productOfQuadraticResidues,
  runQuadraticReciprocityTheorems,
} from '../src/NumberTheory/QuadraticReciprocity'

describe('QuadraticReciprocity', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createQuadraticReciprocityEnv()
      expect(env.has('LegendreSymbol')).toBe(true)
      expect(env.has('JacobiSymbol')).toBe(true)
      expect(env.has('QuadraticResidue')).toBe(true)
      expect(env.has('GaussLemma')).toBe(true)
      expect(env.has('EisensteinLemma')).toBe(true)
      expect(env.has('QuadraticReciprocityLaw')).toBe(true)
    })
  })

  describe('Legendre symbol', () => {
    it('should return 0 when a is divisible by p', () => {
      expect(legendreSymbol(7, 7)).toBe(0)
      expect(legendreSymbol(14, 7)).toBe(0)
    })

    it('should return 1 for a = 1', () => {
      expect(legendreSymbol(1, 7)).toBe(1)
      expect(legendreSymbol(1, 13)).toBe(1)
    })

    it('should correctly identify quadratic residues and non-residues', () => {
      // 2 is QR mod 7: 3^2 = 9 = 2 (mod 7)
      expect(legendreSymbol(2, 7)).toBe(1)
      // 3 is not QR mod 7
      expect(legendreSymbol(3, 7)).toBe(-1)
      // 5 is QR mod 11: 4^2 = 16 = 5 (mod 11)
      expect(legendreSymbol(5, 11)).toBe(1)
      // 2 is QR mod 17: 6^2 = 36 = 2 (mod 17)
      expect(legendreSymbol(2, 17)).toBe(1)
    })
  })

  describe('Quadratic residues', () => {
    it('should detect residues', () => {
      expect(isQuadraticResidue(1, 7)).toBe(true)
      expect(isQuadraticResidue(2, 7)).toBe(true)
      expect(isQuadraticResidue(3, 7)).toBe(false)
    })

    it('should list all residues', () => {
      const qr7 = quadraticResidues(7)
      expect(qr7).toContain(0)
      expect(qr7).toContain(1)
      expect(qr7).toContain(2)
      expect(qr7).toContain(4)
      expect(qr7).not.toContain(3)
      expect(qr7).not.toContain(5)
    })
  })

  describe('Gauss lemma', () => {
    it('should agree with Legendre symbol', () => {
      expect(gaussLemma(2, 7).symbol).toBe(legendreSymbol(2, 7))
      expect(gaussLemma(3, 11).symbol).toBe(legendreSymbol(3, 11))
      expect(gaussLemma(5, 13).symbol).toBe(legendreSymbol(5, 13))
    })
  })

  describe('Eisenstein lemma', () => {
    it('should agree with Legendre symbol', () => {
      expect(eisensteinLemma(3, 7).symbol).toBe(legendreSymbol(3, 7))
      expect(eisensteinLemma(5, 11).symbol).toBe(legendreSymbol(5, 11))
      expect(eisensteinLemma(2, 13).symbol).toBe(legendreSymbol(2, 13))
    })
  })

  describe('Jacobi symbol', () => {
    it('should extend Legendre symbol for prime denominators', () => {
      expect(jacobiSymbol(2, 7)).toBe(legendreSymbol(2, 7))
      expect(jacobiSymbol(3, 11)).toBe(legendreSymbol(3, 11))
    })

    it('should handle composite denominators', () => {
      expect(jacobiSymbol(2, 15)).toBe(1)
      expect(jacobiSymbol(3, 5)).toBe(-1)
      expect(jacobiSymbol(5, 9)).toBe(1)
    })

    it('should be multiplicative', () => {
      expect(jacobiSymbol(6, 35)).toBe(jacobiSymbol(2, 35) * jacobiSymbol(3, 35))
    })
  })

  describe('Kronecker symbol', () => {
    it('should handle special cases', () => {
      expect(kroneckerSymbol(1, 15)).toBe(1)
      expect(kroneckerSymbol(0, 7)).toBe(0)
    })
  })

  describe('Quadratic reciprocity law', () => {
    it('should hold for distinct odd primes', () => {
      expect(quadraticReciprocityLaw(3, 5)).toBe(true)
      expect(quadraticReciprocityLaw(3, 7)).toBe(true)
      expect(quadraticReciprocityLaw(5, 7)).toBe(true)
      expect(quadraticReciprocityLaw(7, 11)).toBe(true)
      expect(quadraticReciprocityLaw(11, 13)).toBe(true)
    })

    it('should reject invalid inputs', () => {
      expect(quadraticReciprocityLaw(4, 7)).toBe(false) // 4 not prime
      expect(quadraticReciprocityLaw(7, 7)).toBe(false) // same prime
    })
  })

  describe('First supplement', () => {
    it('should give (-1/p) = (-1)^((p-1)/2)', () => {
      expect(firstSupplement(3)).toBe(-1) // p=3: (3-1)/2=1, (-1)^1=-1
      expect(firstSupplement(5)).toBe(1)  // p=5: (5-1)/2=2, (-1)^2=1
      expect(firstSupplement(7)).toBe(-1)
      expect(firstSupplement(13)).toBe(1)
    })
  })

  describe('Second supplement', () => {
    it('should give (2/p) = (-1)^((p^2-1)/8)', () => {
      expect(secondSupplement(7)).toBe(1)   // (49-1)/8=6, (-1)^6=1
      expect(secondSupplement(3)).toBe(-1)   // (9-1)/8=1, (-1)^1=-1
      expect(secondSupplement(17)).toBe(1)   // (289-1)/8=36, (-1)^36=1
    })
  })

  describe('Quadratic congruences', () => {
    it('should determine solvability', () => {
      expect(quadraticCongruenceSolvable(2, 7)).toBe(true)
      expect(quadraticCongruenceSolvable(3, 7)).toBe(false)
    })

    it('should solve solvable congruences', () => {
      const sol = solveQuadraticCongruence(2, 7)
      expect(sol).not.toBeNull()
      expect(sol!.every(x => (x * x) % 7 === 2)).toBe(true)

      const sol2 = solveQuadraticCongruence(5, 11)
      expect(sol2).not.toBeNull()
      expect(sol2!.every(x => (x * x) % 11 === 5)).toBe(true)
    })

    it('should return null for unsolvable congruences', () => {
      expect(solveQuadraticCongruence(3, 7)).toBeNull()
    })
  })

  describe('Representation by quadratic forms', () => {
    it('should identify primes representable as x^2 + y^2', () => {
      expect(isSumOfTwoSquares(2)).toBe(true)
      expect(isSumOfTwoSquares(5)).toBe(true)
      expect(isSumOfTwoSquares(13)).toBe(true)
      expect(isSumOfTwoSquares(29)).toBe(true)
      expect(isSumOfTwoSquares(3)).toBe(false)
      expect(isSumOfTwoSquares(7)).toBe(false)
    })

    it('should find x^2 + y^2 representation', () => {
      const r = sumOfTwoSquares(5)
      expect(r).not.toBeNull()
      expect(r![0] * r![0] + r![1] * r![1]).toBe(5)

      const r2 = sumOfTwoSquares(13)
      expect(r2).not.toBeNull()
      expect(r2![0] * r2![0] + r2![1] * r2![1]).toBe(13)
    })

    it('should identify primes representable as x^2 + 2y^2', () => {
      expect(isSumOfSquareAndTwiceSquare(2)).toBe(true)
      expect(isSumOfSquareAndTwiceSquare(3)).toBe(true)
      expect(isSumOfSquareAndTwiceSquare(11)).toBe(true)
    })

    it('should find x^2 + 2y^2 representation', () => {
      const r = sumOfSquareAndTwiceSquare(3)
      expect(r).not.toBeNull()
      expect(r![0] * r![0] + 2 * r![1] * r![1]).toBe(3)
    })

    it('should identify primes representable as x^2 + 3y^2', () => {
      expect(isSumOfSquareAndThriceSquare(3)).toBe(true)
      expect(isSumOfSquareAndThriceSquare(7)).toBe(true)
      expect(isSumOfSquareAndThriceSquare(13)).toBe(true)
    })

    it('should find x^2 + 3y^2 representation', () => {
      const r = sumOfSquareAndThriceSquare(7)
      expect(r).not.toBeNull()
      expect(r![0] * r![0] + 3 * r![1] * r![1]).toBe(7)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runQuadraticReciprocityTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
