/**
 * Tests for Computational Number Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createComputationalNumberTheoryEnv,
  isPrimeTrialDivision,
  millerRabinTest,
  pollardRho,
  trialDivision,
  discreteLogarithm,
  modularSquareRoot,
  chineseRemainderTheorem,
} from '../src/NumberTheory/ComputationalNumberTheory'

describe('Computational Number Theory', () => {
  it('should create environment', () => {
    const env = createComputationalNumberTheoryEnv()
    expect(env.has('Prime')).toBe(true)
    expect(env.has('Factorization')).toBe(true)
    expect(env.has('DiscreteLog')).toBe(true)
  })

  // --- Trial Division Primality ---

  describe('isPrimeTrialDivision', () => {
    it('should identify primes', () => {
      expect(isPrimeTrialDivision(2)).toBe(true)
      expect(isPrimeTrialDivision(3)).toBe(true)
      expect(isPrimeTrialDivision(5)).toBe(true)
      expect(isPrimeTrialDivision(7)).toBe(true)
      expect(isPrimeTrialDivision(11)).toBe(true)
      expect(isPrimeTrialDivision(13)).toBe(true)
    })

    it('should reject composites', () => {
      expect(isPrimeTrialDivision(4)).toBe(false)
      expect(isPrimeTrialDivision(6)).toBe(false)
      expect(isPrimeTrialDivision(9)).toBe(false)
      expect(isPrimeTrialDivision(15)).toBe(false)
      expect(isPrimeTrialDivision(21)).toBe(false)
    })

    it('should handle edge cases', () => {
      expect(isPrimeTrialDivision(0)).toBe(false)
      expect(isPrimeTrialDivision(1)).toBe(false)
      expect(isPrimeTrialDivision(-3)).toBe(false)
    })
  })

  // --- Miller-Rabin ---

  describe('millerRabinTest', () => {
    it('should identify small primes', () => {
      expect(millerRabinTest(2, 5)).toBe(true)
      expect(millerRabinTest(3, 5)).toBe(true)
      expect(millerRabinTest(5, 5)).toBe(true)
      expect(millerRabinTest(7, 5)).toBe(true)
      expect(millerRabinTest(11, 5)).toBe(true)
    })

    it('should reject small composites', () => {
      expect(millerRabinTest(4, 5)).toBe(false)
      expect(millerRabinTest(9, 5)).toBe(false)
      expect(millerRabinTest(15, 5)).toBe(false)
      expect(millerRabinTest(25, 5)).toBe(false)
    })

    it('should identify Carmichael number 561 as composite', () => {
      expect(millerRabinTest(561, 10)).toBe(false)
    })

    it('should identify larger primes', () => {
      expect(millerRabinTest(7919, 10)).toBe(true)
    })
  })

  // --- Pollard's Rho ---

  describe('pollardRho', () => {
    it('should find a factor of 91', () => {
      const f = pollardRho(91)
      expect(f === 7 || f === 13).toBe(true)
    })

    it('should find a factor of 221', () => {
      const f = pollardRho(221)
      expect(f === 13 || f === 17).toBe(true)
    })

    it('should return the number itself for primes', () => {
      expect(pollardRho(7)).toBe(7)
    })

    it('should return 2 for even numbers', () => {
      expect(pollardRho(14)).toBe(2)
    })
  })

  // --- Trial Division Factoring ---

  describe('trialDivision', () => {
    it('should factor 360', () => {
      const factors = trialDivision(360)
      expect(factors.length).toBe(3)
      const product = factors.reduce((s, f) => s * Math.pow(f.factor, f.exponent), 1)
      expect(product).toBe(360)
    })

    it('should factor 12', () => {
      const factors = trialDivision(12)
      expect(factors).toEqual([
        { factor: 2, exponent: 2 },
        { factor: 3, exponent: 1 },
      ])
    })

    it('should return empty for 1', () => {
      expect(trialDivision(1)).toEqual([])
    })

    it('should return single factor for primes', () => {
      const factors = trialDivision(17)
      expect(factors).toEqual([{ factor: 17, exponent: 1 }])
    })
  })

  // --- Discrete Logarithm ---

  describe('discreteLogarithm', () => {
    it('should solve 2^x ≡ 8 (mod 11)', () => {
      expect(discreteLogarithm(2, 8, 11)).toBe(3)
    })

    it('should verify result with modPow', () => {
      const g = 3
      const h = 13
      const p = 17
      const x = discreteLogarithm(g, h, p)
      expect(x).toBeGreaterThanOrEqual(0)
      // Verify: g^x mod p === h
      let pow = 1
      for (let i = 0; i < x; i++) pow = (pow * g) % p
      expect(pow).toBe(h)
    })

    it('should solve 2^x ≡ 1 (mod 7)', () => {
      expect(discreteLogarithm(2, 1, 7)).toBe(0)
    })
  })

  // --- Modular Square Root ---

  describe('modularSquareRoot', () => {
    it('should compute sqrt(4) mod 7', () => {
      const r = modularSquareRoot(4, 7)
      expect((r * r) % 7).toBe(4 % 7)
    })

    it('should compute sqrt(2) mod 7 (is a QR)', () => {
      const r = modularSquareRoot(2, 7)
      expect(r).toBeGreaterThanOrEqual(0)
      expect((r * r) % 7).toBe(2)
    })

    it('should return -1 for non-residue', () => {
      // 3 is not a QR mod 7: 3^((7-1)/2) = 3^3 = 27 ≡ 6 (mod 7) ≠ 1
      expect(modularSquareRoot(3, 7)).toBe(-1)
    })

    it('should compute sqrt(6) mod 23', () => {
      const r = modularSquareRoot(6, 23)
      expect(r).toBeGreaterThanOrEqual(0)
      expect((r * r) % 23).toBe(6)
    })

    it('should handle a = 0', () => {
      expect(modularSquareRoot(0, 7)).toBe(0)
    })
  })

  // --- Chinese Remainder Theorem ---

  describe('chineseRemainderTheorem', () => {
    it('should solve classic CRT example', () => {
      const r = chineseRemainderTheorem([2, 3, 2], [3, 5, 7])
      expect(r % 3).toBe(2)
      expect(r % 5).toBe(3)
      expect(r % 7).toBe(2)
    })

    it('should solve two congruences', () => {
      const r = chineseRemainderTheorem([1, 2], [3, 5])
      expect(r).toBe(7)
    })

    it('should solve single congruence', () => {
      expect(chineseRemainderTheorem([4], [7])).toBe(4)
    })
  })
})
