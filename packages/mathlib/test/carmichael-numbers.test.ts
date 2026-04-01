/**
 * Tests for Carmichael Numbers (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCarmichaelNumbersEnv,
  gcd,
  modPow,
  isPrime,
  primeFactors,
  distinctPrimeFactors,
  isFermatPseudoprime,
  isFermatPseudoprimeBase2,
  korseltCriterion,
  isCarmichael,
  carmichaelNumbers,
  CARMICHAEL_NUMBERS,
  HARDY_RAMANUJAN,
  SMALLEST_CARMICHAEL,
  carmichaelPrimeFactorCount,
  hasThreePrimeFactors,
  carmichaelLambda,
  eulerTotient,
  lambdaDividesPhi,
  chernickCarmichael,
  generateChernickCarmichaels,
  runCarmichaelNumbersTheorems
} from '../src/NumberTheory/CarmichaelNumbers'

describe('Carmichael Numbers', () => {
  describe('Basic Number Theory', () => {
    it('should compute gcd', () => {
      expect(gcd(12, 18)).toBe(6)
      expect(gcd(17, 23)).toBe(1)
      expect(gcd(100, 75)).toBe(25)
    })

    it('should compute modular exponentiation', () => {
      expect(modPow(2, 10, 1000)).toBe(24)
      expect(modPow(3, 7, 13)).toBe(3)
      expect(modPow(7, 256, 13)).toBe(9)
    })

    it('should check primality', () => {
      expect(isPrime(2)).toBe(true)
      expect(isPrime(17)).toBe(true)
      expect(isPrime(561)).toBe(false)
    })

    it('should factor numbers', () => {
      expect(primeFactors(561)).toEqual([3, 11, 17])
      expect(primeFactors(12)).toEqual([2, 2, 3])
    })

    it('should find distinct prime factors', () => {
      expect(distinctPrimeFactors(12)).toEqual([2, 3])
      expect(distinctPrimeFactors(561)).toEqual([3, 11, 17])
    })
  })

  describe('Fermat Pseudoprimes', () => {
    it('should identify 341 as pseudoprime base 2', () => {
      // 341 = 11 × 31 is composite but 2^340 ≡ 1 (mod 341)
      expect(isFermatPseudoprimeBase2(341)).toBe(true)
    })

    it('should not identify 15 as pseudoprime base 2', () => {
      // 15 = 3 × 5 but 2^14 ≠ 1 (mod 15)
      expect(isFermatPseudoprimeBase2(15)).toBe(false)
    })

    it('should reject primes as pseudoprimes', () => {
      expect(isFermatPseudoprime(17, 2)).toBe(false)
    })

    it('should handle different bases', () => {
      // 91 = 7 × 13
      expect(isFermatPseudoprime(91, 3)).toBe(true)
    })
  })

  describe('Korselt Criterion', () => {
    it('should verify Korselt for 561', () => {
      // 561 = 3 × 11 × 17
      // 560 / 2 = 280, 560 / 10 = 56, 560 / 16 = 35
      expect(korseltCriterion(561)).toBe(true)
    })

    it('should reject non-square-free numbers', () => {
      // 9 = 3² is not square-free
      expect(korseltCriterion(9)).toBe(false)
    })

    it('should reject numbers not satisfying p-1 | n-1', () => {
      // 341 = 11 × 31
      // 340 / 10 = 34, but 340 / 30 ≠ integer
      expect(korseltCriterion(341)).toBe(false)
    })
  })

  describe('Carmichael Numbers', () => {
    it('should identify 561 as Carmichael', () => {
      expect(isCarmichael(561)).toBe(true)
    })

    it('should identify 1105 as Carmichael', () => {
      expect(isCarmichael(1105)).toBe(true)
    })

    it('should identify 1729 as Carmichael', () => {
      expect(isCarmichael(1729)).toBe(true)
    })

    it('should identify 2465 as Carmichael', () => {
      expect(isCarmichael(2465)).toBe(true)
    })

    it('should not identify primes as Carmichael', () => {
      expect(isCarmichael(17)).toBe(false)
      expect(isCarmichael(97)).toBe(false)
    })

    it('should not identify 341 as Carmichael', () => {
      // 341 is pseudoprime but not Carmichael
      expect(isCarmichael(341)).toBe(false)
    })

    it('should generate Carmichael numbers', () => {
      const carmichaels = carmichaelNumbers(10000)
      expect(carmichaels).toContain(561)
      expect(carmichaels).toContain(1105)
      expect(carmichaels).toContain(1729)
      expect(carmichaels).toContain(2465)
      expect(carmichaels).toContain(2821)
      expect(carmichaels).toContain(6601)
      expect(carmichaels).toContain(8911)
    })
  })

  describe('Known Values', () => {
    it('should have correct constants', () => {
      expect(SMALLEST_CARMICHAEL).toBe(561)
      expect(HARDY_RAMANUJAN).toBe(1729)
    })

    it('should have first few Carmichael numbers', () => {
      expect(CARMICHAEL_NUMBERS.slice(0, 5)).toEqual([561, 1105, 1729, 2465, 2821])
    })
  })

  describe('Prime Factor Count', () => {
    it('should count factors of 561', () => {
      expect(carmichaelPrimeFactorCount(561)).toBe(3)
    })

    it('should count factors of 1729', () => {
      expect(carmichaelPrimeFactorCount(1729)).toBe(3)
    })

    it('should check three prime factors', () => {
      expect(hasThreePrimeFactors(561)).toBe(true)
      expect(hasThreePrimeFactors(1729)).toBe(true)
    })
  })

  describe('Carmichael Lambda Function', () => {
    it('should compute λ(1) = 1', () => {
      expect(carmichaelLambda(1)).toBe(1)
    })

    it('should compute λ(2) = 1', () => {
      expect(carmichaelLambda(2)).toBe(1)
    })

    it('should compute λ(prime) = prime - 1', () => {
      expect(carmichaelLambda(7)).toBe(6)
      expect(carmichaelLambda(11)).toBe(10)
    })

    it('should compute λ(561) = 80', () => {
      // λ(561) = lcm(2, 10, 16) = 80
      expect(carmichaelLambda(561)).toBe(80)
    })

    it('should compute λ(1729)', () => {
      // λ(1729) = lcm(6, 12, 18) = 36
      expect(carmichaelLambda(1729)).toBe(36)
    })
  })

  describe('Euler Totient', () => {
    it('should compute φ(561) = 320', () => {
      // φ(561) = 561 × (1 - 1/3) × (1 - 1/11) × (1 - 1/17) = 320
      expect(eulerTotient(561)).toBe(320)
    })

    it('should compute φ(1729)', () => {
      // φ(1729) = 1729 × (1 - 1/7) × (1 - 1/13) × (1 - 1/19)
      // = 7 × 13 × 19 × (6/7) × (12/13) × (18/19) = 6 × 12 × 18 = 1296
      expect(eulerTotient(1729)).toBe(1296)
    })

    it('should verify λ(n) | φ(n)', () => {
      expect(lambdaDividesPhi(561)).toBe(true)
      expect(lambdaDividesPhi(1729)).toBe(true)
    })
  })

  describe('Chernick Carmichaels', () => {
    it('should generate Carmichael for k = 1', () => {
      // 6×1 + 1 = 7, 12×1 + 1 = 13, 18×1 + 1 = 19
      // 7 × 13 × 19 = 1729
      expect(chernickCarmichael(1)).toBe(1729)
    })

    it('should generate Carmichael for k = 6', () => {
      // 6×6 + 1 = 37, 12×6 + 1 = 73, 18×6 + 1 = 109
      // 37 × 73 × 109 = 294409
      expect(chernickCarmichael(6)).toBe(294409)
    })

    it('should generate multiple Chernick Carmichaels', () => {
      const chernicks = generateChernickCarmichaels(50)
      expect(chernicks).toContain(1729)
      expect(chernicks).toContain(294409)
      expect(chernicks.length).toBeGreaterThan(1)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createCarmichaelNumbersEnv()
      expect(env.has('CarmichaelNumber')).toBe(true)
      expect(env.has('Pseudoprime')).toBe(true)
      expect(env.has('KorseltCriterion')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runCarmichaelNumbersTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
