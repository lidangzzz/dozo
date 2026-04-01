/**
 * Tests for RingTheory.Ideal (inspired by mathlib4's RingTheory.Ideal.*)
 */

import { describe, it, expect } from 'vitest'
import {
  // Environment
  createIdealEnv,

  // Ring
  Ring,
  integersModN,

  // Helpers
  gcd,
  lcm,
  isPrime,
  extendedGcd,
  primeFactors,

  // Ideal construction
  Ideal,
  zeroIdeal,
  unitIdeal,
  principalIdeal,
  idealFromGenerators,

  // Ideal properties
  isProper,
  idealContains,
  idealEq,

  // Ideal operations
  idealSum,
  idealProduct,
  idealIntersection,
  idealPower,

  // Prime ideals
  isPrimeIdeal,
  primeIdeals,

  // Maximal ideals
  isMaximalIdeal,
  maximalIdeals,
  quotientIsField,
  quotientIsDomain,

  // Radical
  radicalIdeal,
  isRadicalIdeal,

  // Nilradical
  nilradical,
  isNilpotent,
  nilpotencyIndex,

  // Jacobson radical
  jacobsonRadical,
  inJacobsonRadical,

  // Quotient
  quotientRing,
  quotientProjection,

  // CRT
  areCoprime,
  crtIdeals,
  crt,

  // Noetherian
  ascendingChainStabilizes,
  chainStabilizationIndex,
  allIdealsFinitelyGenerated,
  countIdeals,
  allIdeals,

  // Theorems
  principalIdealInclusion,
  idealSumCommutative,
  idealProductCommutative,
  productInIntersection,
  radicalIdempotent,
  radicalIntersection,
  runIdealTheorems,
} from '../src/RingTheory/Ideal'

import type { Expr } from '@dozo/core'

describe('RingTheory.Ideal', () => {

  // ============================================================================
  // Environment
  // ============================================================================

  describe('createIdealEnv', () => {
    it('should create environment with all axioms', () => {
      const env = createIdealEnv()
      expect(env.has('Ring')).toBe(true)
      expect(env.has('Ideal')).toBe(true)
      expect(env.has('PrincipalIdeal')).toBe(true)
      expect(env.has('PrimeIdeal')).toBe(true)
      expect(env.has('MaximalIdeal')).toBe(true)
      expect(env.has('Nilradical')).toBe(true)
      expect(env.has('JacobsonRadical')).toBe(true)
      expect(env.has('NoetherianRing')).toBe(true)
    })
  })

  // ============================================================================
  // Helper Functions
  // ============================================================================

  describe('gcd', () => {
    it('computes gcd correctly', () => {
      expect(gcd(12, 18)).toBe(6)
      expect(gcd(7, 13)).toBe(1)
      expect(gcd(100, 75)).toBe(25)
      expect(gcd(0, 5)).toBe(5)
      expect(gcd(5, 0)).toBe(5)
    })

    it('handles negative numbers', () => {
      expect(gcd(-12, 18)).toBe(6)
      expect(gcd(12, -18)).toBe(6)
      expect(gcd(-12, -18)).toBe(6)
    })
  })

  describe('lcm', () => {
    it('computes lcm correctly', () => {
      expect(lcm(4, 6)).toBe(12)
      expect(lcm(3, 5)).toBe(15)
      expect(lcm(7, 13)).toBe(91)
    })

    it('handles zero', () => {
      expect(lcm(0, 5)).toBe(0)
      expect(lcm(5, 0)).toBe(0)
    })
  })

  describe('isPrime', () => {
    it('identifies primes', () => {
      expect(isPrime(2)).toBe(true)
      expect(isPrime(3)).toBe(true)
      expect(isPrime(5)).toBe(true)
      expect(isPrime(7)).toBe(true)
      expect(isPrime(11)).toBe(true)
      expect(isPrime(13)).toBe(true)
    })

    it('rejects non-primes', () => {
      expect(isPrime(0)).toBe(false)
      expect(isPrime(1)).toBe(false)
      expect(isPrime(4)).toBe(false)
      expect(isPrime(6)).toBe(false)
      expect(isPrime(9)).toBe(false)
      expect(isPrime(-2)).toBe(false)
    })
  })

  describe('extendedGcd', () => {
    it('returns correct coefficients', () => {
      const [g, x, y] = extendedGcd(12, 18)
      expect(g).toBe(6)
      expect(12 * x + 18 * y).toBe(g)
    })

    it('works for coprime numbers', () => {
      const [g, x, y] = extendedGcd(7, 13)
      expect(g).toBe(1)
      expect(7 * x + 13 * y).toBe(1)
    })
  })

  describe('primeFactors', () => {
    it('factorizes correctly', () => {
      expect(primeFactors(12)).toEqual(new Map([[2, 2], [3, 1]]))
      expect(primeFactors(30)).toEqual(new Map([[2, 1], [3, 1], [5, 1]]))
      expect(primeFactors(16)).toEqual(new Map([[2, 4]]))
    })
  })

  // ============================================================================
  // Ring Construction
  // ============================================================================

  describe('integersModN', () => {
    it('creates Z/5Z correctly', () => {
      const Z5 = integersModN(5)
      expect(Z5.zero).toBe(0)
      expect(Z5.one).toBe(1)
      expect(Z5.add(3, 4)).toBe(2)
      expect(Z5.mul(3, 4)).toBe(2)
      expect(Z5.neg(3)).toBe(2)
      expect(Z5.eq(7, 2)).toBe(true)
      expect(Z5.elements()).toEqual([0, 1, 2, 3, 4])
    })
  })

  // ============================================================================
  // Ideal Construction
  // ============================================================================

  describe('zeroIdeal', () => {
    it('creates the zero ideal', () => {
      const Z12 = integersModN(12)
      const I = zeroIdeal(Z12)
      expect(I.generator).toBe(0)
      expect(I.contains(0)).toBe(true)
      expect(I.contains(1)).toBe(false)
      expect(I.elements()).toEqual([0])
    })
  })

  describe('unitIdeal', () => {
    it('creates the whole ring', () => {
      const Z12 = integersModN(12)
      const I = unitIdeal(Z12)
      expect(I.generator).toBe(1)
      expect(I.contains(0)).toBe(true)
      expect(I.contains(1)).toBe(true)
      expect(I.contains(11)).toBe(true)
      expect(I.elements().length).toBe(12)
    })
  })

  describe('principalIdeal', () => {
    it('creates (2) in Z/12Z correctly', () => {
      const Z12 = integersModN(12)
      const I = principalIdeal(Z12, 2)
      expect(I.generator).toBe(2)
      expect(I.contains(0)).toBe(true)
      expect(I.contains(2)).toBe(true)
      expect(I.contains(4)).toBe(true)
      expect(I.contains(6)).toBe(true)
      expect(I.contains(1)).toBe(false)
      expect(I.contains(3)).toBe(false)
      expect(I.elements()).toEqual([0, 2, 4, 6, 8, 10])
    })

    it('creates (4) in Z/12Z correctly', () => {
      const Z12 = integersModN(12)
      const I = principalIdeal(Z12, 4)
      expect(I.generator).toBe(4)
      expect(I.contains(0)).toBe(true)
      expect(I.contains(4)).toBe(true)
      expect(I.contains(8)).toBe(true)
      expect(I.contains(2)).toBe(false)
      expect(I.elements()).toEqual([0, 4, 8])
    })
  })

  describe('idealFromGenerators', () => {
    it('creates ideal from multiple generators', () => {
      const Z12 = integersModN(12)
      const I = idealFromGenerators(Z12, [4, 6])
      // gcd(gcd(4,12), gcd(6,12)) = gcd(4, 6) = 2
      expect(I.generator).toBe(2)
    })
  })

  // ============================================================================
  // Ideal Properties
  // ============================================================================

  describe('isProper', () => {
    it('identifies proper ideals', () => {
      const Z12 = integersModN(12)
      expect(isProper(principalIdeal(Z12, 2))).toBe(true)
      expect(isProper(principalIdeal(Z12, 4))).toBe(true)
      expect(isProper(principalIdeal(Z12, 1))).toBe(false)
      expect(isProper(unitIdeal(Z12))).toBe(false)
    })
  })

  describe('idealContains', () => {
    it('checks ideal containment', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I4 = principalIdeal(Z12, 4)
      // (4) ⊆ (2) because every element of (4) is in (2)
      expect(idealContains(I2, I4)).toBe(true)
      // (2) ⊄ (4)
      expect(idealContains(I4, I2)).toBe(false)
    })
  })

  describe('idealEq', () => {
    it('checks ideal equality', () => {
      const Z12 = integersModN(12)
      const I1 = principalIdeal(Z12, 4)
      const I2 = principalIdeal(Z12, 16) // 16 ≡ 4 (mod 12)
      expect(idealEq(I1, I2)).toBe(true)
    })
  })

  // ============================================================================
  // Ideal Operations
  // ============================================================================

  describe('idealSum', () => {
    it('computes (4) + (6) = (2) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I4 = principalIdeal(Z12, 4)
      const I6 = principalIdeal(Z12, 6)
      const sum = idealSum(I4, I6)
      expect(sum.generator).toBe(2)
    })

    it('computes (3) + (4) = (1) in Z/12Z (coprime)', () => {
      const Z12 = integersModN(12)
      const I3 = principalIdeal(Z12, 3)
      const I4 = principalIdeal(Z12, 4)
      const sum = idealSum(I3, I4)
      expect(sum.generator).toBe(1)
    })
  })

  describe('idealProduct', () => {
    it('computes (2)(3) = (6) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I3 = principalIdeal(Z12, 3)
      const prod = idealProduct(I2, I3)
      expect(prod.generator).toBe(6)
    })

    it('computes (4)(3) = (0) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I4 = principalIdeal(Z12, 4)
      const I3 = principalIdeal(Z12, 3)
      const prod = idealProduct(I4, I3)
      expect(prod.generator).toBe(0)
    })
  })

  describe('idealIntersection', () => {
    it('computes (2) ∩ (3) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I3 = principalIdeal(Z12, 3)
      const inter = idealIntersection(I2, I3)
      // (2) ∩ (3) = (lcm(2,3)) in Z/12Z = (6)
      expect(inter.generator).toBe(6)
    })
  })

  describe('idealPower', () => {
    it('computes (2)^2 = (4) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I2sq = idealPower(I2, 2)
      expect(I2sq.generator).toBe(4)
    })

    it('computes I^0 = R', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I2_0 = idealPower(I2, 0)
      expect(isProper(I2_0)).toBe(false)
    })
  })

  // ============================================================================
  // Prime Ideals
  // ============================================================================

  describe('isPrimeIdeal', () => {
    it('identifies prime ideals in Z/12Z', () => {
      const Z12 = integersModN(12)
      // (2) is prime because gcd(2,12) = 2 is prime
      expect(isPrimeIdeal(principalIdeal(Z12, 2))).toBe(true)
      // (3) is prime because gcd(3,12) = 3 is prime
      expect(isPrimeIdeal(principalIdeal(Z12, 3))).toBe(true)
      // (4) is NOT prime because gcd(4,12) = 4 is not prime
      expect(isPrimeIdeal(principalIdeal(Z12, 4))).toBe(false)
      // (6) is NOT prime because gcd(6,12) = 6 is not prime
      expect(isPrimeIdeal(principalIdeal(Z12, 6))).toBe(false)
    })

    it('rejects the unit ideal', () => {
      const Z12 = integersModN(12)
      expect(isPrimeIdeal(unitIdeal(Z12))).toBe(false)
    })
  })

  describe('primeIdeals', () => {
    it('lists all prime ideals in Z/12Z', () => {
      const Z12 = integersModN(12)
      // Prime ideals: gcd(d,12) prime => d=2,3
      const primes = primeIdeals(Z12)
      expect(primes.length).toBe(2)
    })

    it('lists all prime ideals in Z/30Z', () => {
      const Z30 = integersModN(30)
      // gcd(2,30)=2, gcd(3,30)=3, gcd(5,30)=5 all prime
      const primes = primeIdeals(Z30)
      expect(primes.length).toBe(3)
    })
  })

  // ============================================================================
  // Maximal Ideals
  // ============================================================================

  describe('isMaximalIdeal', () => {
    it('identifies maximal ideals', () => {
      const Z12 = integersModN(12)
      // (2) and (3) are maximal since gcd(2,12)=2 and gcd(3,12)=3 are prime
      expect(isMaximalIdeal(principalIdeal(Z12, 2))).toBe(true)
      expect(isMaximalIdeal(principalIdeal(Z12, 3))).toBe(true)
      // (4) and (6) are NOT maximal
      expect(isMaximalIdeal(principalIdeal(Z12, 4))).toBe(false)
      expect(isMaximalIdeal(principalIdeal(Z12, 6))).toBe(false)
    })
  })

  describe('maximalIdeals', () => {
    it('lists all maximal ideals', () => {
      const Z12 = integersModN(12)
      const maximals = maximalIdeals(Z12)
      expect(maximals.length).toBe(2)
    })
  })

  describe('quotientIsField', () => {
    it('checks if quotient is a field', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      // Z/12Z / (2) has gcd(2,12)=2 elements, Z/2Z is a field
      expect(quotientIsField(I2)).toBe(true)
      // (4) is NOT maximal: gcd(4,12)=4, Z/4Z is not a field
      const I4 = principalIdeal(Z12, 4)
      expect(quotientIsField(I4)).toBe(false)
    })
  })

  describe('quotientIsDomain', () => {
    it('checks if quotient is an integral domain', () => {
      const Z12 = integersModN(12)
      const I3 = principalIdeal(Z12, 3)
      // gcd(3,12)=3, quotient Z/3Z is a domain
      expect(quotientIsDomain(I3)).toBe(true)
      // (4): gcd(4,12)=4, quotient Z/4Z has zero divisors (2*2=0)
      const I4 = principalIdeal(Z12, 4)
      expect(quotientIsDomain(I4)).toBe(false)
    })
  })

  // ============================================================================
  // Radical of an Ideal
  // ============================================================================

  describe('radicalIdeal', () => {
    it('computes radical of (4) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I4 = principalIdeal(Z12, 4)
      // rad((4)): gcd(4,12)=4, factors of 4 is just {2}, rad = (2)
      const rad = radicalIdeal(I4)
      expect(rad.generator).toBe(2)
    })

    it('computes radical of (8) in Z/12Z', () => {
      const Z12 = integersModN(12)
      const I8 = principalIdeal(Z12, 8)
      // gcd(8, 12) = 4, rad(4) = 2
      const rad = radicalIdeal(I8)
      expect(rad.generator).toBe(2)
    })
  })

  describe('isRadicalIdeal', () => {
    it('checks if ideal is radical', () => {
      const Z12 = integersModN(12)
      // (2) is radical
      expect(isRadicalIdeal(principalIdeal(Z12, 2))).toBe(true)
      // (4) is not radical
      expect(isRadicalIdeal(principalIdeal(Z12, 4))).toBe(false)
    })
  })

  // ============================================================================
  // Nilradical
  // ============================================================================

  describe('nilradical', () => {
    it('computes nilradical of Z/12Z', () => {
      const Z12 = integersModN(12)
      // nil(Z/12Z) = (rad(12)) = (2*3) = (6)
      const nil = nilradical(Z12)
      expect(nil.generator).toBe(6)
    })

    it('computes nilradical of Z/30Z', () => {
      const Z30 = integersModN(30)
      // nil(Z/30Z) = (2*3*5) = (30) = (0)
      const nil = nilradical(Z30)
      expect(nil.generator).toBe(0)
    })

    it('computes nilradical of Z/pZ for prime p', () => {
      const Z5 = integersModN(5)
      const nil = nilradical(Z5)
      expect(nil.generator).toBe(0)
    })
  })

  describe('isNilpotent', () => {
    it('identifies nilpotent elements', () => {
      const Z12 = integersModN(12)
      // 6^2 = 36 = 0 (mod 12)
      expect(isNilpotent(Z12, 6)).toBe(true)
      // 2 is not nilpotent
      expect(isNilpotent(Z12, 2)).toBe(false)
    })
  })

  describe('nilpotencyIndex', () => {
    it('computes nilpotency index', () => {
      const Z12 = integersModN(12)
      // 6^2 = 36 = 0 (mod 12)
      expect(nilpotencyIndex(Z12, 6)).toBe(2)
    })

    it('returns null for non-nilpotent elements', () => {
      const Z12 = integersModN(12)
      expect(nilpotencyIndex(Z12, 2)).toBeNull()
    })
  })

  // ============================================================================
  // Jacobson Radical
  // ============================================================================

  describe('jacobsonRadical', () => {
    it('computes Jacobson radical of Z/12Z', () => {
      const Z12 = integersModN(12)
      // J(Z/12Z) = intersection of maximal ideals (2) ∩ (3) = (6)
      const J = jacobsonRadical(Z12)
      expect(J.generator).toBe(6)
    })
  })

  describe('inJacobsonRadical', () => {
    it('checks membership in Jacobson radical', () => {
      const Z12 = integersModN(12)
      // J(Z/12Z) = (6) = {0, 6}
      expect(inJacobsonRadical(Z12, 6)).toBe(true)
      expect(inJacobsonRadical(Z12, 0)).toBe(true)
      expect(inJacobsonRadical(Z12, 2)).toBe(false)
    })
  })

  // ============================================================================
  // Quotient Ring
  // ============================================================================

  describe('quotientRing', () => {
    it('creates Z/12Z / (4) with correct size', () => {
      const Z12 = integersModN(12)
      const I4 = principalIdeal(Z12, 4)
      // gcd(4,12)=4, quotient has 4 elements
      const RmodI = quotientRing(Z12, I4)
      expect(RmodI.elements().length).toBe(3) // 12/gcd(4,12) = 3
    })
  })

  describe('quotientProjection', () => {
    it('creates projection map', () => {
      const Z12 = integersModN(12)
      // I=(2): gcd(2,12)=2, quotient has 2 elements
      const I2 = principalIdeal(Z12, 2)
      const pi = quotientProjection(Z12, I2)
      // Cosets: {0,2,4,6,8,10} → 0, {1,3,5,7,9,11} → 1
      expect(pi(0)).toBe(0)
      expect(pi(2)).toBe(0)
      expect(pi(4)).toBe(0)
      expect(pi(1)).toBe(1)
      expect(pi(3)).toBe(1)
    })
  })

  // ============================================================================
  // Chinese Remainder Theorem
  // ============================================================================

  describe('areCoprime', () => {
    it('checks if ideals are coprime', () => {
      const Z12 = integersModN(12)
      const I3 = principalIdeal(Z12, 3)
      const I4 = principalIdeal(Z12, 4)
      // (3) + (4) = (1) = R
      expect(areCoprime(I3, I4)).toBe(true)

      const I2 = principalIdeal(Z12, 2)
      const I6 = principalIdeal(Z12, 6)
      // (2) + (6) = (2) ≠ R
      expect(areCoprime(I2, I6)).toBe(false)
    })
  })

  describe('crtIdeals', () => {
    it('solves CRT for coprime ideals', () => {
      const Z12 = integersModN(12)
      // (3): quotient size = 12/gcd(3,12) = 4
      // (4): quotient size = 12/gcd(4,12) = 3
      const I3 = principalIdeal(Z12, 3)
      const I4 = principalIdeal(Z12, 4)
      const x = crtIdeals(I3, I4, 0, 1)
      // x ≡ 0 (mod 4), x ≡ 1 (mod 3)
      expect(x).not.toBeNull()
      expect(x! % 4).toBe(0)
      expect(x! % 3).toBe(1)
    })

    it('returns null for non-coprime ideals', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I6 = principalIdeal(Z12, 6)
      const x = crtIdeals(I2, I6, 0, 1)
      expect(x).toBeNull()
    })
  })

  describe('crt', () => {
    it('solves standard CRT', () => {
      const x = crt(2, 3, 3, 5)
      expect(x).not.toBeNull()
      expect(x! % 3).toBe(2)
      expect(x! % 5).toBe(3)
    })

    it('returns null when no solution exists', () => {
      const x = crt(0, 4, 1, 6)
      expect(x).toBeNull()
    })
  })

  // ============================================================================
  // Noetherian Properties
  // ============================================================================

  describe('ascendingChainStabilizes', () => {
    it('checks ascending chains', () => {
      const Z12 = integersModN(12)
      const I6 = principalIdeal(Z12, 6)
      const I2 = principalIdeal(Z12, 2)
      const I1 = unitIdeal(Z12)

      // Ascending chain (6) ⊆ (2) ⊆ (1)
      expect(ascendingChainStabilizes([I6, I2, I1])).toBe(true)

      // Not ascending
      expect(ascendingChainStabilizes([I2, I6])).toBe(false)
    })
  })

  describe('chainStabilizationIndex', () => {
    it('finds stabilization point', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I2copy = principalIdeal(Z12, 2)
      expect(chainStabilizationIndex([I2, I2copy])).toBe(0)
    })
  })

  describe('allIdealsFinitelyGenerated', () => {
    it('Z/nZ has all ideals finitely generated', () => {
      const Z12 = integersModN(12)
      expect(allIdealsFinitelyGenerated(Z12)).toBe(true)
    })
  })

  describe('countIdeals', () => {
    it('counts ideals in Z/12Z', () => {
      const Z12 = integersModN(12)
      expect(countIdeals(Z12)).toBe(6)
    })

    it('counts ideals in Z/30Z', () => {
      const Z30 = integersModN(30)
      expect(countIdeals(Z30)).toBe(8)
    })
  })

  describe('allIdeals', () => {
    it('lists all ideals in Z/12Z', () => {
      const Z12 = integersModN(12)
      const ideals = allIdeals(Z12)
      expect(ideals.length).toBe(6)
      const gens = ideals.map(i => i.generator ?? 0).sort((a, b) => a - b)
      expect(gens).toEqual([0, 1, 2, 3, 4, 6])
    })
  })

  // ============================================================================
  // Theorems
  // ============================================================================

  describe('principalIdealInclusion', () => {
    it('checks (a) ⊆ (b) iff b | a', () => {
      const Z12 = integersModN(12)
      // (4) ⊆ (2) because 2 | 4
      expect(principalIdealInclusion(Z12, 4, 2)).toBe(true)
      // (2) ⊄ (4) because 4 ∤ 2
      expect(principalIdealInclusion(Z12, 2, 4)).toBe(false)
    })
  })

  describe('idealSumCommutative', () => {
    it('I + J = J + I', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I3 = principalIdeal(Z12, 3)
      expect(idealSumCommutative(I2, I3)).toBe(true)
    })
  })

  describe('idealProductCommutative', () => {
    it('IJ = JI', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I3 = principalIdeal(Z12, 3)
      expect(idealProductCommutative(I2, I3)).toBe(true)
    })
  })

  describe('productInIntersection', () => {
    it('IJ ⊆ I ∩ J', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I3 = principalIdeal(Z12, 3)
      expect(productInIntersection(I2, I3)).toBe(true)
    })
  })

  describe('radicalIdempotent', () => {
    it('radical(radical(I)) = radical(I)', () => {
      const Z12 = integersModN(12)
      const I4 = principalIdeal(Z12, 4)
      expect(radicalIdempotent(I4)).toBe(true)
    })
  })

  describe('radicalIntersection', () => {
    it('radical(I ∩ J) = radical(I) ∩ radical(J)', () => {
      const Z12 = integersModN(12)
      const I2 = principalIdeal(Z12, 2)
      const I3 = principalIdeal(Z12, 3)
      expect(radicalIntersection(I2, I3)).toBe(true)
    })
  })

  // ============================================================================
  // Run All Theorems
  // ============================================================================

  describe('runIdealTheorems', () => {
    it('should pass all theorem tests', () => {
      const results = runIdealTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result).toBe(true)
      }
    })
  })
})
