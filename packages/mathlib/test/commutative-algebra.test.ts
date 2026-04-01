/**
 * Tests for Commutative Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCommutativeAlgebraEnv,
  isPrime,
  primeFactorization,
  eulerTotient,
  gcd,
  lcm,
  modInverse,
  modPow,
  isPrimeIdeal,
  isMaximalIdeal,
  radicalIdeal,
  nilradical,
  idealSum,
  idealProduct,
  idealIntersection,
  primaryDecomposition,
  noetherianTest,
  runCommutativeAlgebraTheorems
} from '../src/Algebra/CommutativeAlgebra'

describe('Commutative Algebra', () => {
  it('should create environment', () => {
    const env = createCommutativeAlgebraEnv()
    expect(env.has('CommutativeRing')).toBe(true)
    expect(env.has('PrimeIdeal')).toBe(true)
    expect(env.has('Localization')).toBe(true)
    expect(env.has('NoetherianRing')).toBe(true)
  })

  // ---- isPrime ----
  describe('isPrime', () => {
    it('identifies primes correctly', () => {
      expect(isPrime(2)).toBe(true)
      expect(isPrime(3)).toBe(true)
      expect(isPrime(5)).toBe(true)
      expect(isPrime(7)).toBe(true)
      expect(isPrime(11)).toBe(true)
      expect(isPrime(13)).toBe(true)
      expect(isPrime(17)).toBe(true)
      expect(isPrime(19)).toBe(true)
      expect(isPrime(23)).toBe(true)
      expect(isPrime(29)).toBe(true)
    })

    it('rejects non-primes', () => {
      expect(isPrime(0)).toBe(false)
      expect(isPrime(1)).toBe(false)
      expect(isPrime(4)).toBe(false)
      expect(isPrime(6)).toBe(false)
      expect(isPrime(8)).toBe(false)
      expect(isPrime(9)).toBe(false)
      expect(isPrime(10)).toBe(false)
      expect(isPrime(15)).toBe(false)
    })

    it('handles negative numbers', () => {
      expect(isPrime(-2)).toBe(false)
      expect(isPrime(-7)).toBe(false)
    })
  })

  // ---- primeFactorization ----
  describe('primeFactorization', () => {
    it('factorizes 1 as empty', () => {
      expect(primeFactorization(1)).toEqual([])
    })

    it('factorizes prime numbers', () => {
      expect(primeFactorization(7)).toEqual([{ prime: 7, exponent: 1 }])
      expect(primeFactorization(13)).toEqual([{ prime: 13, exponent: 1 }])
    })

    it('factorizes composite numbers', () => {
      expect(primeFactorization(12)).toEqual([
        { prime: 2, exponent: 2 },
        { prime: 3, exponent: 1 },
      ])
      expect(primeFactorization(60)).toEqual([
        { prime: 2, exponent: 2 },
        { prime: 3, exponent: 1 },
        { prime: 5, exponent: 1 },
      ])
      expect(primeFactorization(360)).toEqual([
        { prime: 2, exponent: 3 },
        { prime: 3, exponent: 2 },
        { prime: 5, exponent: 1 },
      ])
    })

    it('factorizes prime powers', () => {
      expect(primeFactorization(8)).toEqual([{ prime: 2, exponent: 3 }])
      expect(primeFactorization(27)).toEqual([{ prime: 3, exponent: 3 }])
      expect(primeFactorization(16)).toEqual([{ prime: 2, exponent: 4 }])
    })
  })

  // ---- eulerTotient ----
  describe('eulerTotient', () => {
    it('computes totient of 1', () => {
      expect(eulerTotient(1)).toBe(1)
    })

    it('computes totient of primes (p-1)', () => {
      expect(eulerTotient(2)).toBe(1)
      expect(eulerTotient(3)).toBe(2)
      expect(eulerTotient(5)).toBe(4)
      expect(eulerTotient(7)).toBe(6)
      expect(eulerTotient(11)).toBe(10)
    })

    it('computes totient of composites', () => {
      expect(eulerTotient(4)).toBe(2)
      expect(eulerTotient(6)).toBe(2)
      expect(eulerTotient(8)).toBe(4)
      expect(eulerTotient(10)).toBe(4)
      expect(eulerTotient(12)).toBe(4)
      expect(eulerTotient(15)).toBe(8)
    })
  })

  // ---- gcd ----
  describe('gcd', () => {
    it('computes GCD correctly', () => {
      expect(gcd(12, 18)).toBe(6)
      expect(gcd(7, 13)).toBe(1)
      expect(gcd(100, 75)).toBe(25)
      expect(gcd(0, 5)).toBe(5)
      expect(gcd(5, 0)).toBe(5)
    })

    it('handles negative inputs', () => {
      expect(gcd(-12, 18)).toBe(6)
      expect(gcd(12, -18)).toBe(6)
      expect(gcd(-12, -18)).toBe(6)
    })
  })

  // ---- lcm ----
  describe('lcm', () => {
    it('computes LCM correctly', () => {
      expect(lcm(4, 6)).toBe(12)
      expect(lcm(3, 5)).toBe(15)
      expect(lcm(7, 13)).toBe(91)
    })

    it('returns 0 when either input is 0', () => {
      expect(lcm(0, 5)).toBe(0)
      expect(lcm(5, 0)).toBe(0)
    })

    it('satisfies gcd * lcm = |a*b|', () => {
      expect(gcd(12, 18) * lcm(12, 18)).toBe(12 * 18)
      expect(gcd(7, 13) * lcm(7, 13)).toBe(7 * 13)
    })
  })

  // ---- modInverse ----
  describe('modInverse', () => {
    it('finds modular inverses', () => {
      expect(modInverse(3, 7)).toBe(5)
      expect((3 * 5) % 7).toBe(1)
      expect(modInverse(2, 5)).toBe(3)
      expect((2 * 3) % 5).toBe(1)
    })

    it('returns null when inverse does not exist', () => {
      expect(modInverse(2, 4)).toBeNull()
      expect(modInverse(6, 9)).toBeNull()
    })

    it('handles 1 mod m', () => {
      expect(modInverse(1, 7)).toBe(1)
    })
  })

  // ---- modPow ----
  describe('modPow', () => {
    it('computes modular exponentiation', () => {
      expect(modPow(2, 10, 1000)).toBe(24)
      expect(modPow(3, 4, 10)).toBe(1)
      expect(modPow(2, 5, 3)).toBe(2)
    })

    it('handles base cases', () => {
      expect(modPow(5, 0, 7)).toBe(1)
      expect(modPow(5, 1, 7)).toBe(5)
    })

    it('satisfies Fermat little theorem for primes', () => {
      expect(modPow(2, 6, 7)).toBe(1)
      expect(modPow(3, 6, 7)).toBe(1)
      expect(modPow(2, 10, 11)).toBe(1)
    })

    it('satisfies Euler theorem for composites', () => {
      expect(modPow(7, eulerTotient(15), 15)).toBe(1)
    })
  })

  // ---- isPrimeIdeal ----
  describe('isPrimeIdeal', () => {
    it('identifies prime ideals in Z/nZ', () => {
      // <2> in Z/6Z: quotient 6/gcd(2,6)=6/2=3, prime
      expect(isPrimeIdeal(2, 6)).toBe(true)
      // <3> in Z/6Z: quotient 6/gcd(3,6)=6/3=2, prime
      expect(isPrimeIdeal(3, 6)).toBe(true)
    })

    it('rejects non-prime ideals', () => {
      // <2> in Z/8Z: quotient 8/2=4, not prime
      expect(isPrimeIdeal(2, 8)).toBe(false)
      // <0> is the whole ring, not a prime ideal
      expect(isPrimeIdeal(0, 6)).toBe(false)
    })
  })

  // ---- isMaximalIdeal ----
  describe('isMaximalIdeal', () => {
    it('identifies maximal ideals in Z/nZ', () => {
      // In Z/nZ, maximal ideals coincide with prime ideals
      expect(isMaximalIdeal(2, 6)).toBe(true)
      expect(isMaximalIdeal(4, 12)).toBe(true) // 12/4=3 prime
    })

    it('rejects non-maximal ideals', () => {
      expect(isMaximalIdeal(2, 8)).toBe(false) // 8/2=4 not prime
      expect(isMaximalIdeal(0, 6)).toBe(false)
    })
  })

  // ---- radicalIdeal ----
  describe('radicalIdeal', () => {
    it('computes radical of an ideal', () => {
      // rad(<4>) in Z/12Z: prime 2 divides gcd(4,12)=4, prime 3 does not
      // rad = <2> in Z/12Z = {0,2,4,6,8,10}
      const rad = radicalIdeal([4], 12)
      expect(rad).toEqual([0, 2, 4, 6, 8, 10])
    })

    it('computes radical of zero ideal', () => {
      // rad(<0>) in Z/12Z = nilradical = <6> = {0,6}
      const rad = radicalIdeal([0], 12)
      expect(rad).toEqual([0, 6])
    })
  })

  // ---- nilradical ----
  describe('nilradical', () => {
    it('computes nilradical for composite n', () => {
      // nilradical of Z/12Z = <2*3> = <6> = {0,6}
      expect(nilradical(12)).toEqual([0, 6])
      // nilradical of Z/30Z: 30=2*3*5, product of distinct primes=30 ≡ 0 mod 30
      // nilradical = {0}
      const nil30 = nilradical(30)
      expect(nil30).toEqual([0])
    })

    it('nilradical of Z/pZ is {0} for prime p', () => {
      expect(nilradical(5)).toEqual([0])
      expect(nilradical(7)).toEqual([0])
      expect(nilradical(13)).toEqual([0])
    })
  })

  // ---- idealSum ----
  describe('idealSum', () => {
    it('computes sum of coprime ideals as the whole ring', () => {
      // <4> + <3> in Z/12Z = <gcd(4,3)> = <1> = whole ring
      const sum = idealSum([4], [3], 12)
      expect(sum.length).toBe(12)
    })

    it('computes sum of non-coprime ideals', () => {
      // <4> + <6> in Z/12Z = <gcd(4,6)> = <2>
      const sum = idealSum([4], [6], 12)
      expect(sum).toEqual([0, 2, 4, 6, 8, 10])
    })
  })

  // ---- idealProduct ----
  describe('idealProduct', () => {
    it('computes product of ideals', () => {
      // <2> * <3> in Z/12Z = <6>
      const prod = idealProduct([2], [3], 12)
      expect(prod).toEqual([0, 6])
    })

    it('product with whole ring', () => {
      // <1> * <2> in Z/6Z = <2>
      const prod = idealProduct([1], [2], 6)
      expect(prod).toEqual([0, 2, 4])
    })
  })

  // ---- idealIntersection ----
  describe('idealIntersection', () => {
    it('computes intersection of ideals', () => {
      // <2> ∩ <3> in Z/12Z: lcm(2,3)=6, so <6> = {0,6}
      const inter = idealIntersection([2], [3], 12)
      expect(inter).toEqual([0, 6])
    })

    it('intersection with itself', () => {
      const inter = idealIntersection([4], [4], 12)
      expect(inter).toEqual([0, 4, 8])
    })
  })

  // ---- primaryDecomposition ----
  describe('primaryDecomposition', () => {
    it('decomposes zero ideal in Z/12Z', () => {
      // 12 = 2^2 * 3 => <4> ∩ <3>
      const decomp = primaryDecomposition(12)
      expect(decomp.length).toBe(2)
      const primes = decomp.map(d => d.prime).sort()
      expect(primes).toEqual([2, 3])
    })

    it('decomposes zero ideal in Z/30Z', () => {
      // 30 = 2 * 3 * 5 => <2> ∩ <3> ∩ <5>
      const decomp = primaryDecomposition(30)
      expect(decomp.length).toBe(3)
      const primes = decomp.map(d => d.prime).sort()
      expect(primes).toEqual([2, 3, 5])
    })

    it('returns single component for prime modulus', () => {
      const decomp = primaryDecomposition(7)
      expect(decomp.length).toBe(1)
      expect(decomp[0].prime).toBe(7)
    })

    it('returns empty for n=1', () => {
      expect(primaryDecomposition(1)).toEqual([])
    })
  })

  // ---- noetherianTest ----
  describe('noetherianTest', () => {
    it('validates ascending chains', () => {
      // Ascending chain in Z/12Z: <6> ⊆ <2> ⊆ Z/12Z
      expect(noetherianTest([
        [0, 6],
        [0, 2, 4, 6, 8, 10],
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      ])).toBe(true)
    })

    it('rejects non-ascending chains', () => {
      // Not ascending: <2> is NOT contained in <6>
      expect(noetherianTest([
        [0, 2, 4, 6, 8, 10],
        [0, 6],
      ])).toBe(false)
    })

    it('accepts single ideal', () => {
      expect(noetherianTest([[0, 2, 4]])).toBe(true)
    })

    it('accepts empty chain', () => {
      expect(noetherianTest([])).toBe(true)
    })
  })

  // ---- Theorem runner ----
  it('should pass all commutative algebra theorem tests', () => {
    const results = runCommutativeAlgebraTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
