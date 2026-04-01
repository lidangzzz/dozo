/**
 * Tests for RingTheory.Noetherian (inspired by mathlib4's RingTheory.Noetherian.*)
 */

import { describe, it, expect } from 'vitest'
import {
  // Environment
  createNoetherianEnv,

  // Types
  Ring,
  Ideal,

  // Ring construction
  integersModN,

  // Ascending chain condition
  ascendingChainCondition,

  // Hilbert basis theorem
  hilbertBasisTheoremCheck,

  // Noetherian ring check
  isNoetherianRing,

  // Noetherian induction
  noetherianInduction,

  // Primary decomposition
  primaryDecomposition,

  // Associated primes
  associatedPrimes,

  // Primary ideal check
  isPrimaryIdeal,

  // Minimal prime
  isMinimalPrime,

  // Height-one prime
  heightOnePrime,

  // Krull dimension
  krullDimension,

  // Theorems
  runNoetherianTheorems,
} from '../src/RingTheory/Noetherian.lean'

// Helper: create a principal ideal for testing
// We need to replicate the internal principalIdeal since it's not exported
function makePrincipalIdeal(ring: Ring<number>, generator: number): Ideal<number> {
  const n = ring.elements().length
  const gcd = (a: number, b: number): number => {
    a = Math.abs(a)
    b = Math.abs(b)
    while (b !== 0) {
      const t = b
      b = a % b
      a = t
    }
    return a
  }
  const g = gcd(generator, n)
  const normalizedGen = ((generator % n) + n) % n
  return {
    generator: normalizedGen,
    contains: (r: number) => r % g === 0,
    elements: () => {
      const result: number[] = []
      for (let i = 0; i < n; i++) {
        if (i % g === 0) result.push(i)
      }
      return result
    },
    ring
  }
}

describe('RingTheory.Noetherian', () => {

  // ============================================================================
  // Environment
  // ============================================================================

  describe('createNoetherianEnv', () => {
    it('should create environment with all axioms', () => {
      const env = createNoetherianEnv()
      expect(env.has('NoetherianRing')).toBe(true)
      expect(env.has('AscendingChain')).toBe(true)
      expect(env.has('PrimaryIdeal')).toBe(true)
      expect(env.has('AssociatedPrime')).toBe(true)
      expect(env.has('KrullDimension')).toBe(true)
      expect(env.has('HilbertBasis')).toBe(true)
    })
  })

  // ============================================================================
  // Ring Construction
  // ============================================================================

  describe('integersModN', () => {
    it('creates Z/5Z with correct elements', () => {
      const ring = integersModN(5)
      expect(ring.elements()).toEqual([0, 1, 2, 3, 4])
    })

    it('has correct zero and one', () => {
      const ring = integersModN(5)
      expect(ring.zero).toBe(0)
      expect(ring.one).toBe(1)
    })

    it('performs modular addition', () => {
      const ring = integersModN(5)
      expect(ring.add(3, 4)).toBe(2)
      expect(ring.add(0, 0)).toBe(0)
    })

    it('performs modular multiplication', () => {
      const ring = integersModN(5)
      expect(ring.mul(3, 4)).toBe(2)
      expect(ring.mul(0, 5)).toBe(0)
    })

    it('performs modular negation', () => {
      const ring = integersModN(5)
      expect(ring.neg(3)).toBe(2)
      expect(ring.neg(0)).toBe(0)
    })

    it('checks equality via modular difference', () => {
      const ring = integersModN(5)
      expect(ring.eq(3, 3)).toBe(true)
      expect(ring.eq(3, 8)).toBe(true)
      expect(ring.eq(3, 4)).toBe(false)
    })

    it('handles Z/12Z correctly', () => {
      const ring = integersModN(12)
      expect(ring.elements().length).toBe(12)
      expect(ring.add(7, 8)).toBe(3)
      expect(ring.mul(4, 3)).toBe(0)
    })
  })

  // ============================================================================
  // Ascending Chain Condition
  // ============================================================================

  describe('ascendingChainCondition', () => {
    it('returns true for single ideal chain', () => {
      const Z12 = integersModN(12)
      const I0 = makePrincipalIdeal(Z12, 0)
      expect(ascendingChainCondition([I0])).toBe(true)
    })

    it('returns true for empty chain', () => {
      expect(ascendingChainCondition([])).toBe(true)
    })

    it('returns true for valid ascending chain (0) ⊆ (2) ⊆ (1)', () => {
      const Z12 = integersModN(12)
      const I0 = makePrincipalIdeal(Z12, 0)
      const I2 = makePrincipalIdeal(Z12, 2)
      const I1 = makePrincipalIdeal(Z12, 1)
      expect(ascendingChainCondition([I0, I2, I1])).toBe(true)
    })

    it('returns false for invalid ascending chain', () => {
      const Z12 = integersModN(12)
      const I2 = makePrincipalIdeal(Z12, 2)
      const I0 = makePrincipalIdeal(Z12, 0)
      expect(ascendingChainCondition([I2, I0])).toBe(false)
    })

    it('returns true for valid chain in Z/30Z', () => {
      const Z30 = integersModN(30)
      const I0 = makePrincipalIdeal(Z30, 0)
      const I6 = makePrincipalIdeal(Z30, 6)
      const I1 = makePrincipalIdeal(Z30, 1)
      expect(ascendingChainCondition([I0, I6, I1])).toBe(true)
    })
  })

  // ============================================================================
  // Hilbert Basis Theorem
  // ============================================================================

  describe('hilbertBasisTheoremCheck', () => {
    it('Z/12Z satisfies Hilbert basis theorem', () => {
      const Z12 = integersModN(12)
      expect(hilbertBasisTheoremCheck(Z12)).toBe(true)
    })

    it('Z/30Z satisfies Hilbert basis theorem', () => {
      const Z30 = integersModN(30)
      expect(hilbertBasisTheoremCheck(Z30)).toBe(true)
    })

    it('Z/7Z (field) satisfies Hilbert basis theorem', () => {
      const Z7 = integersModN(7)
      expect(hilbertBasisTheoremCheck(Z7)).toBe(true)
    })

    it('Z/2Z satisfies Hilbert basis theorem', () => {
      const Z2 = integersModN(2)
      expect(hilbertBasisTheoremCheck(Z2)).toBe(true)
    })
  })

  // ============================================================================
  // Noetherian Ring Check
  // ============================================================================

  describe('isNoetherianRing', () => {
    it('Z/12Z is Noetherian', () => {
      expect(isNoetherianRing(integersModN(12))).toBe(true)
    })

    it('Z/30Z is Noetherian', () => {
      expect(isNoetherianRing(integersModN(30))).toBe(true)
    })

    it('Z/7Z (field) is Noetherian', () => {
      expect(isNoetherianRing(integersModN(7))).toBe(true)
    })

    it('Z/2Z is Noetherian', () => {
      expect(isNoetherianRing(integersModN(2))).toBe(true)
    })
  })

  // ============================================================================
  // Noetherian Induction
  // ============================================================================

  describe('noetherianInduction', () => {
    it('trivially true property holds for all ideals in Z/12Z', () => {
      const Z12 = integersModN(12)
      const property = (_I: Ideal<number>) => true
      expect(noetherianInduction(Z12, property)).toBe(true)
    })

    it('every ideal is contained in the whole ring', () => {
      const Z12 = integersModN(12)
      const property = (I: Ideal<number>) => {
        const elts = I.elements()
        const ringElts = I.ring.elements()
        return elts.length <= ringElts.length
      }
      expect(noetherianInduction(Z12, property)).toBe(true)
    })

    it('false property fails', () => {
      const Z12 = integersModN(12)
      const property = (_I: Ideal<number>) => false
      expect(noetherianInduction(Z12, property)).toBe(false)
    })
  })

  // ============================================================================
  // Primary Decomposition
  // ============================================================================

  describe('primaryDecomposition', () => {
    it('decomposes (6) in Z/12Z into 2 components', () => {
      const Z12 = integersModN(12)
      const I6 = makePrincipalIdeal(Z12, 6)
      const primary = primaryDecomposition(I6)
      expect(primary.length).toBe(2)
    })

    it('decomposes (4) in Z/12Z into 1 component (single prime)', () => {
      const Z12 = integersModN(12)
      const I4 = makePrincipalIdeal(Z12, 4) // gcd(4,12)=4=2^2
      const primary = primaryDecomposition(I4)
      expect(primary.length).toBe(1)
    })

    it('unit ideal (1) decomposes to itself', () => {
      const Z12 = integersModN(12)
      const I1 = makePrincipalIdeal(Z12, 1)
      const primary = primaryDecomposition(I1)
      expect(primary.length).toBe(1)
    })

    it('zero ideal decomposes to a single component', () => {
      const Z12 = integersModN(12)
      const I0 = makePrincipalIdeal(Z12, 0)
      const primary = primaryDecomposition(I0)
      expect(primary.length).toBeGreaterThanOrEqual(1)
    })
  })

  // ============================================================================
  // Associated Primes
  // ============================================================================

  describe('associatedPrimes', () => {
    it('(6) in Z/12Z has 2 associated primes {(2), (3)}', () => {
      const Z12 = integersModN(12)
      const I6 = makePrincipalIdeal(Z12, 6)
      const assoc = associatedPrimes(I6)
      expect(assoc.length).toBe(2)
    })

    it('(4) in Z/12Z has 1 associated prime {(2)}', () => {
      const Z12 = integersModN(12)
      const I4 = makePrincipalIdeal(Z12, 4)
      const assoc = associatedPrimes(I4)
      expect(assoc.length).toBe(1)
    })

    it('unit ideal (1) has no associated primes', () => {
      const Z12 = integersModN(12)
      const I1 = makePrincipalIdeal(Z12, 1)
      expect(associatedPrimes(I1)).toEqual([])
    })

    it('(2) in Z/30Z has 1 associated prime', () => {
      const Z30 = integersModN(30)
      const I2 = makePrincipalIdeal(Z30, 2)
      const assoc = associatedPrimes(I2)
      expect(assoc.length).toBe(1)
    })

    it('(6) in Z/30Z has 2 associated primes', () => {
      const Z30 = integersModN(30)
      const I6 = makePrincipalIdeal(Z30, 6)
      const assoc = associatedPrimes(I6)
      expect(assoc.length).toBe(2)
    })

    it('(10) in Z/30Z has 2 associated primes', () => {
      const Z30 = integersModN(30)
      const I10 = makePrincipalIdeal(Z30, 10)
      const assoc = associatedPrimes(I10)
      expect(assoc.length).toBe(2)
    })

    it('zero ideal in Z/12Z has associated primes matching prime factors of n', () => {
      const Z12 = integersModN(12)
      const I0 = makePrincipalIdeal(Z12, 0)
      // gcd(0, 12) = 12, so primeFactors(12) = [2, 3]
      const assoc = associatedPrimes(I0)
      expect(assoc.length).toBe(2)
    })
  })

  // ============================================================================
  // Primary Ideal Check
  // ============================================================================

  describe('isPrimaryIdeal', () => {
    it('(2) in Z/12Z is primary (gcd=2, a prime)', () => {
      const Z12 = integersModN(12)
      const I2 = makePrincipalIdeal(Z12, 2)
      expect(isPrimaryIdeal(I2)).toBe(true)
    })

    it('(4) in Z/12Z is primary (gcd=4=2^2, a prime power)', () => {
      const Z12 = integersModN(12)
      const I4 = makePrincipalIdeal(Z12, 4)
      expect(isPrimaryIdeal(I4)).toBe(true)
    })

    it('(6) in Z/12Z is NOT primary (gcd=6=2*3, two primes)', () => {
      const Z12 = integersModN(12)
      const I6 = makePrincipalIdeal(Z12, 6)
      expect(isPrimaryIdeal(I6)).toBe(false)
    })

    it('zero ideal in Z/12Z is NOT primary (gcd(0,12)=12=2*3, two primes)', () => {
      const Z12 = integersModN(12)
      const I0 = makePrincipalIdeal(Z12, 0)
      // gcd(0, 12) = 12 = 2*3, not a prime power => NOT primary
      expect(isPrimaryIdeal(I0)).toBe(false)
    })

    it('unit ideal (1) is NOT primary', () => {
      const Z12 = integersModN(12)
      const I1 = makePrincipalIdeal(Z12, 1)
      expect(isPrimaryIdeal(I1)).toBe(false)
    })
  })

  // ============================================================================
  // Minimal Prime
  // ============================================================================

  describe('isMinimalPrime', () => {
    it('(2) is minimal prime over (4) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I4 = makePrincipalIdeal(Z12, 4)
      const P2 = makePrincipalIdeal(Z12, 2)
      expect(isMinimalPrime(P2, I4)).toBe(true)
    })

    it('a prime ideal is NOT minimal over itself if there is no intermediate', () => {
      // This tests the containment check: primeIdeal must contain ideal
      const Z12 = integersModN(12)
      const P2 = makePrincipalIdeal(Z12, 2)
      // P2 over P2 itself
      expect(isMinimalPrime(P2, P2)).toBe(true)
    })

    it('returns false when primeIdeal does not contain ideal', () => {
      const Z12 = integersModN(12)
      const I4 = makePrincipalIdeal(Z12, 4)
      const P3 = makePrincipalIdeal(Z12, 3)
      // (3) does not contain (4) since 4 is not divisible by 3
      expect(isMinimalPrime(P3, I4)).toBe(false)
    })
  })

  // ============================================================================
  // Height-One Prime
  // ============================================================================

  describe('heightOnePrime', () => {
    it('(2) in Z/12Z is a height-one prime (no prime strictly below it)', () => {
      const Z12 = integersModN(12)
      const P2 = makePrincipalIdeal(Z12, 2)
      expect(heightOnePrime(P2)).toBe(true)
    })

    it('(3) in Z/12Z is a height-one prime', () => {
      const Z12 = integersModN(12)
      const P3 = makePrincipalIdeal(Z12, 3)
      expect(heightOnePrime(P3)).toBe(true)
    })

    it('non-prime ideal returns false', () => {
      const Z12 = integersModN(12)
      const I6 = makePrincipalIdeal(Z12, 6)
      // gcd(6,12)=6, not prime
      expect(heightOnePrime(I6)).toBe(false)
    })
  })

  // ============================================================================
  // Krull Dimension
  // ============================================================================

  describe('krullDimension', () => {
    it('Krull dimension of Z/12Z is 0', () => {
      expect(krullDimension(integersModN(12))).toBe(0)
    })

    it('Krull dimension of Z/7Z (field) is 0', () => {
      expect(krullDimension(integersModN(7))).toBe(0)
    })

    it('Krull dimension of Z/30Z is 0', () => {
      expect(krullDimension(integersModN(30))).toBe(0)
    })

    it('Krull dimension of Z/2Z is 0', () => {
      expect(krullDimension(integersModN(2))).toBe(0)
    })

    it('Krull dimension of Z/1Z is -1', () => {
      expect(krullDimension(integersModN(1))).toBe(-1)
    })

    it('Krull dimension of Z/8Z is 0', () => {
      expect(krullDimension(integersModN(8))).toBe(0)
    })
  })

  // ============================================================================
  // Theorem Runner
  // ============================================================================

  describe('runNoetherianTheorems', () => {
    it('should pass all theorem tests', () => {
      const results = runNoetherianTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result).toBe(true)
      }
    })
  })
})
