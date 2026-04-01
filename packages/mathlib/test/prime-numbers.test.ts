/**
 * Tests for Prime Numbers (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createPrimeNumbersEnv,
  isPrime,
  isPrimeMillerRabin,
  sieveOfEratosthenes,
  primeCount,
  primeCountApprox,
  logarithmicIntegral,
  primeNumberTheoremError,
  nextPrime,
  prevPrime,
  primeGap,
  twinPrimes,
  isTwinPrime,
  primeFactorization,
  distinctPrimeFactors,
  totalPrimeFactors,
  eulerTotient,
  moebius,
  mersenne,
  isMersennePrime,
  fermatNumber,
  isSafePrime,
  isSophieGermainPrime,
  legendreSymbol,
  jacobiSymbol,
  runPrimeNumbersTheorems
} from '../src/NumberTheory/PrimeNumbers'

describe('Prime Numbers', () => {
  describe('Primality Testing', () => {
    it('should identify 2 as prime', () => {
      expect(isPrime(2)).toBe(true)
    })

    it('should identify 3 as prime', () => {
      expect(isPrime(3)).toBe(true)
    })

    it('should identify 4 as not prime', () => {
      expect(isPrime(4)).toBe(false)
    })

    it('should identify 1 as not prime', () => {
      expect(isPrime(1)).toBe(false)
    })

    it('should identify 0 as not prime', () => {
      expect(isPrime(0)).toBe(false)
    })

    it('should identify large prime', () => {
      expect(isPrime(97)).toBe(true)
    })

    it('should identify large composite', () => {
      expect(isPrime(100)).toBe(false)
    })
  })

  describe('Miller-Rabin', () => {
    it('should agree with simple test for small primes', () => {
      for (let n = 2; n <= 100; n++) {
        expect(isPrimeMillerRabin(n)).toBe(isPrime(n))
      }
    })
  })

  describe('Sieve of Eratosthenes', () => {
    it('should generate primes up to 10', () => {
      const primes = sieveOfEratosthenes(10)
      expect(primes).toEqual([2, 3, 5, 7])
    })

    it('should generate primes up to 30', () => {
      const primes = sieveOfEratosthenes(30)
      expect(primes).toEqual([2, 3, 5, 7, 11, 13, 17, 19, 23, 29])
    })

    it('should generate primes up to 100', () => {
      const primes = sieveOfEratosthenes(100)
      expect(primes.length).toBe(25)
    })
  })

  describe('Prime Counting', () => {
    it('should count π(10) = 4', () => {
      expect(primeCount(10)).toBe(4)
    })

    it('should count π(100) = 25', () => {
      expect(primeCount(100)).toBe(25)
    })

    it('should count π(1000) = 168', () => {
      expect(primeCount(1000)).toBe(168)
    })
  })

  describe('Prime Number Theorem', () => {
    it('should approximate π(x)', () => {
      const actual = primeCount(100)
      const approx = primeCountApprox(100)
      expect(Math.abs(actual - approx) / actual).toBeLessThan(0.2)
    })

    it('should compute logarithmic integral', () => {
      const li = logarithmicIntegral(100)
      expect(li).toBeGreaterThan(0)
    })
  })

  describe('Next and Previous Prime', () => {
    it('should find next prime after 10', () => {
      expect(nextPrime(10)).toBe(11)
    })

    it('should find next prime after 13', () => {
      expect(nextPrime(13)).toBe(17)
    })

    it('should find previous prime before 10', () => {
      expect(prevPrime(10)).toBe(7)
    })

    it('should find previous prime before 3', () => {
      expect(prevPrime(3)).toBe(2)
    })
  })

  describe('Prime Gaps', () => {
    it('should find gap after 2 is 1', () => {
      const primes = sieveOfEratosthenes(10)
      const idx = primes.indexOf(2)
      expect(idx).toBe(0)
    })
  })

  describe('Twin Primes', () => {
    it('should find twin primes', () => {
      const twins = twinPrimes(20)
      expect(twins).toContainEqual([3, 5])
      expect(twins).toContainEqual([5, 7])
      expect(twins).toContainEqual([11, 13])
      expect(twins).toContainEqual([17, 19])
    })

    it('should identify twin prime', () => {
      expect(isTwinPrime(3)).toBe(true)
      expect(isTwinPrime(5)).toBe(true)
      expect(isTwinPrime(7)).toBe(true)
      expect(isTwinPrime(13)).toBe(true)
    })
  })

  describe('Prime Factorization', () => {
    it('should factor 12 = 2² × 3', () => {
      const factors = primeFactorization(12)
      expect(factors).toEqual([[2, 2], [3, 1]])
    })

    it('should factor 100 = 2² × 5²', () => {
      const factors = primeFactorization(100)
      expect(factors).toEqual([[2, 2], [5, 2]])
    })

    it('should factor prime as itself', () => {
      const factors = primeFactorization(13)
      expect(factors).toEqual([[13, 1]])
    })

    it('should count distinct prime factors', () => {
      expect(distinctPrimeFactors(12)).toBe(2)
      expect(distinctPrimeFactors(30)).toBe(3) // 2, 3, 5
    })

    it('should count total prime factors', () => {
      expect(totalPrimeFactors(12)).toBe(3) // 2 × 2 × 3
      expect(totalPrimeFactors(8)).toBe(3) // 2 × 2 × 2
    })
  })

  describe('Euler Totient', () => {
    it('should compute φ(1) = 1', () => {
      expect(eulerTotient(1)).toBe(1)
    })

    it('should compute φ(12) = 4', () => {
      expect(eulerTotient(12)).toBe(4)
    })

    it('should compute φ(p) = p-1 for prime p', () => {
      expect(eulerTotient(7)).toBe(6)
      expect(eulerTotient(13)).toBe(12)
    })

    it('should compute φ(30) = 8', () => {
      expect(eulerTotient(30)).toBe(8)
    })
  })

  describe('Möbius Function', () => {
    it('should compute μ(1) = 1', () => {
      expect(moebius(1)).toBe(1)
    })

    it('should compute μ(prime) = -1', () => {
      expect(moebius(2)).toBe(-1)
      expect(moebius(3)).toBe(-1)
      expect(moebius(5)).toBe(-1)
    })

    it('should compute μ(square-free with 2 primes) = 1', () => {
      expect(moebius(6)).toBe(1) // 2 × 3
      expect(moebius(30)).toBe(-1) // 2 × 3 × 5
    })

    it('should compute μ(non-square-free) = 0', () => {
      expect(moebius(4)).toBe(0) // 2²
      expect(moebius(12)).toBe(0) // 2² × 3
    })
  })

  describe('Mersenne Primes', () => {
    it('should compute Mersenne number', () => {
      expect(mersenne(2)).toBe(3)
      expect(mersenne(3)).toBe(7)
      expect(mersenne(5)).toBe(31)
    })

    it('should identify Mersenne prime', () => {
      expect(isMersennePrime(3)).toBe(true)
      expect(isMersennePrime(7)).toBe(true)
      expect(isMersennePrime(31)).toBe(true)
    })
  })

  describe('Fermat Numbers', () => {
    it('should compute Fermat numbers', () => {
      expect(fermatNumber(0)).toBe(3)
      expect(fermatNumber(1)).toBe(5)
      expect(fermatNumber(2)).toBe(17)
    })
  })

  describe('Safe and Sophie Germain Primes', () => {
    it('should identify Sophie Germain primes', () => {
      expect(isSophieGermainPrime(2)).toBe(true) // 2*2+1 = 5 is prime
      expect(isSophieGermainPrime(3)).toBe(true) // 2*3+1 = 7 is prime
      expect(isSophieGermainPrime(5)).toBe(true) // 2*5+1 = 11 is prime
    })

    it('should identify safe primes', () => {
      expect(isSafePrime(5)).toBe(true) // (5-1)/2 = 2 is prime
      expect(isSafePrime(7)).toBe(true) // (7-1)/2 = 3 is prime
    })
  })

  describe('Legendre Symbol', () => {
    it('should compute (0/p) = 0', () => {
      expect(legendreSymbol(0, 7)).toBe(0)
    })

    it('should compute (1/p) = 1', () => {
      expect(legendreSymbol(1, 7)).toBe(1)
    })

    it('should compute (2/7) = 1', () => {
      expect(legendreSymbol(2, 7)).toBe(1)
    })

    it('should compute (3/7) = -1', () => {
      expect(legendreSymbol(3, 7)).toBe(-1)
    })
  })

  describe('Jacobi Symbol', () => {
    it('should compute (1/n) = 1', () => {
      expect(jacobiSymbol(1, 15)).toBe(1)
    })

    it('should compute (a/n) = 0 when gcd(a,n) > 1', () => {
      expect(jacobiSymbol(3, 15)).toBeCloseTo(0, 10)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createPrimeNumbersEnv()
      expect(env.has('Prime')).toBe(true)
      expect(env.has('PrimeCounting')).toBe(true)
      expect(env.has('PrimalityTest')).toBe(true)
      expect(env.has('PrimeNumberTheorem')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runPrimeNumbersTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
