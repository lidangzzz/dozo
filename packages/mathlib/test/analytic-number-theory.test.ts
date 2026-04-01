/**
 * Tests for Analytic Number Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAnalyticNumberTheoryEnv,
  primeCounting,
  chebyshevTheta,
  chebyshevPsi,
  mobiusFunction,
  mertensFunction,
  eulerTotient,
  eulerTotientSum,
  primeNumberTheoremCheck,
  riemannZeta,
  dirichletCharacters,
  dirichletCharacter,
  dirichletLFunction,
  sieveOfEratosthenes,
  goldbachCheck,
  twinPrimeCount,
  primorial,
  logIntegral,
  runAnalyticNumberTheoryTheorems,
} from '../src/NumberTheory/AnalyticNumberTheory'

describe('Analytic Number Theory', () => {
  it('should create environment', () => {
    const env = createAnalyticNumberTheoryEnv()
    expect(env.has('PrimeDistribution')).toBe(true)
    expect(env.has('RiemannZeta')).toBe(true)
    expect(env.has('DirichletCharacter')).toBe(true)
    expect(env.has('LFunction')).toBe(true)
  })

  // Sieve of Eratosthenes
  describe('sieveOfEratosthenes', () => {
    it('should correctly identify primes up to 30', () => {
      const sieve = sieveOfEratosthenes(30)
      const primes: number[] = []
      for (let i = 0; i <= 30; i++) {
        if (sieve[i]) primes.push(i)
      }
      expect(primes).toEqual([2, 3, 5, 7, 11, 13, 17, 19, 23, 29])
    })

    it('should handle small limits', () => {
      const sieve = sieveOfEratosthenes(1)
      expect(sieve[0]).toBe(false)
      expect(sieve[1]).toBe(false)
    })
  })

  // Prime counting function
  describe('primeCounting', () => {
    it('should count primes correctly', () => {
      expect(primeCounting(2)).toBe(1)
      expect(primeCounting(10)).toBe(4)  // 2,3,5,7
      expect(primeCounting(20)).toBe(8)  // 2,3,5,7,11,13,17,19
      expect(primeCounting(100)).toBe(25)
      expect(primeCounting(1000)).toBe(168)
    })

    it('should return 0 for x < 2', () => {
      expect(primeCounting(0)).toBe(0)
      expect(primeCounting(1)).toBe(0)
    })
  })

  // Chebyshev functions
  describe('chebyshevTheta', () => {
    it('should compute theta correctly', () => {
      // theta(10) = ln(2) + ln(3) + ln(5) + ln(7)
      const expected = Math.log(2) + Math.log(3) + Math.log(5) + Math.log(7)
      expect(chebyshevTheta(10)).toBeCloseTo(expected, 10)
    })

    it('should be non-negative', () => {
      expect(chebyshevTheta(100)).toBeGreaterThan(0)
    })
  })

  describe('chebyshevPsi', () => {
    it('should compute psi correctly', () => {
      // psi(10) = ln(2)+ln(2)+ln(3)+ln(2)+ln(5)+ln(7) (p^k <= 10)
      // p=2: 2,4,8 => 3*ln(2)
      // p=3: 3,9 => 2*ln(3)
      // p=5: 5 => 1*ln(5)
      // p=7: 7 => 1*ln(7)
      const expected = 3 * Math.log(2) + 2 * Math.log(3) + Math.log(5) + Math.log(7)
      expect(chebyshevPsi(10)).toBeCloseTo(expected, 10)
    })

    it('should be >= theta(x)', () => {
      expect(chebyshevPsi(100)).toBeGreaterThanOrEqual(chebyshevTheta(100) - 1e-10)
    })
  })

  // Mobius function
  describe('mobiusFunction', () => {
    it('should compute correct values', () => {
      expect(mobiusFunction(1)).toBe(1)
      expect(mobiusFunction(2)).toBe(-1)
      expect(mobiusFunction(3)).toBe(-1)
      expect(mobiusFunction(4)).toBe(0)   // 4 = 2^2
      expect(mobiusFunction(5)).toBe(-1)
      expect(mobiusFunction(6)).toBe(1)   // 6 = 2*3
      expect(mobiusFunction(7)).toBe(-1)
      expect(mobiusFunction(8)).toBe(0)   // 8 = 2^3
      expect(mobiusFunction(9)).toBe(0)   // 9 = 3^2
      expect(mobiusFunction(10)).toBe(1)  // 10 = 2*5
      expect(mobiusFunction(30)).toBe(-1) // 30 = 2*3*5
    })
  })

  // Mertens function
  describe('mertensFunction', () => {
    it('should compute correct Mertens values', () => {
      expect(mertensFunction(1)).toBe(1)
      expect(mertensFunction(2)).toBe(0)
      expect(mertensFunction(3)).toBe(-1)
      expect(mertensFunction(4)).toBe(-1)
      expect(mertensFunction(5)).toBe(-2)
      expect(mertensFunction(6)).toBe(-1)
      expect(mertensFunction(10)).toBe(-1)
    })
  })

  // Euler totient
  describe('eulerTotient', () => {
    it('should compute correct values', () => {
      expect(eulerTotient(1)).toBe(1)
      expect(eulerTotient(2)).toBe(1)
      expect(eulerTotient(6)).toBe(2)
      expect(eulerTotient(12)).toBe(4)
      expect(eulerTotient(7)).toBe(6) // prime
      expect(eulerTotient(30)).toBe(8)
    })
  })

  describe('eulerTotientSum', () => {
    it('should compute sum of totients', () => {
      // sum_{n=1}^{10} phi(n) = 1+1+2+2+4+2+6+4+6+4 = 32
      expect(eulerTotientSum(10)).toBe(32)
    })
  })

  // Prime number theorem check
  describe('primeNumberTheoremCheck', () => {
    it('should have small relative error for moderate x', () => {
      const err100 = primeNumberTheoremCheck(100)
      const err1000 = primeNumberTheoremCheck(1000)
      expect(err100).toBeLessThan(0.2)
      expect(err1000).toBeLessThan(0.2)
    })

    it('should improve for larger x', () => {
      const err100 = primeNumberTheoremCheck(100)
      const err10000 = primeNumberTheoremCheck(10000)
      // Should be roughly equal or improving
      expect(err10000).toBeLessThanOrEqual(err100 + 0.05)
    })
  })

  // Riemann zeta
  describe('riemannZeta', () => {
    it('should compute zeta(2) ~ pi^2/6', () => {
      const z2 = riemannZeta(2, 10000)
      expect(z2).toBeCloseTo(Math.PI * Math.PI / 6, 2)
    })

    it('should compute zeta(4) ~ pi^4/90', () => {
      const z4 = riemannZeta(4, 10000)
      expect(z4).toBeCloseTo(Math.pow(Math.PI, 4) / 90, 3)
    })

    it('should return Infinity for s = 1', () => {
      expect(riemannZeta(1, 100)).toBe(Infinity)
    })

    it('should converge to larger values for smaller s > 1', () => {
      expect(riemannZeta(2, 10000)).toBeGreaterThan(riemannZeta(3, 10000))
      expect(riemannZeta(3, 10000)).toBeGreaterThan(riemannZeta(4, 10000))
    })
  })

  // Dirichlet characters
  describe('dirichletCharacters', () => {
    it('should return principal character values', () => {
      const chi6 = dirichletCharacters(6)
      // chi_0(1)=1, chi_0(2)=0, chi_0(3)=0, chi_0(4)=0, chi_0(5)=1, chi_0(6)=0
      expect(chi6).toEqual([1, 0, 0, 0, 1, 0])
    })

    it('should be periodic', () => {
      const k = 5
      for (let n = 1; n <= 20; n++) {
        expect(dirichletCharacter(n, k)).toBe(dirichletCharacter(n + k, k))
      }
    })
  })

  describe('dirichletLFunction', () => {
    it('should equal zeta(s) for k=1', () => {
      const z2 = riemannZeta(2, 10000)
      const l2 = dirichletLFunction(2, 1, 10000)
      expect(l2).toBeCloseTo(z2, 2)
    })

    it('should be less than zeta(s) for k > 1', () => {
      const z2 = riemannZeta(2, 10000)
      const l2 = dirichletLFunction(2, 6, 10000)
      expect(l2).toBeLessThan(z2)
    })
  })

  // Goldbach check
  describe('goldbachCheck', () => {
    it('should verify Goldbach for evens up to 100', () => {
      expect(goldbachCheck(100)).toBe(true)
    })

    it('should verify Goldbach for evens up to 1000', () => {
      expect(goldbachCheck(1000)).toBe(true)
    })
  })

  // Twin prime count
  describe('twinPrimeCount', () => {
    it('should count twin prime pairs', () => {
      // Twin prime pairs up to 20: (3,5), (5,7), (11,13), (17,19) => 4
      expect(twinPrimeCount(20)).toBe(4)
    })

    it('should count twin prime pairs up to 100', () => {
      // (3,5),(5,7),(11,13),(17,19),(29,31),(41,43),(59,61),(71,73) => 8
      expect(twinPrimeCount(100)).toBe(8)
    })

    it('should return 0 for small x', () => {
      expect(twinPrimeCount(2)).toBe(0)
      expect(twinPrimeCount(3)).toBe(0)
    })
  })

  // Primorial
  describe('primorial', () => {
    it('should compute correct primorials', () => {
      expect(primorial(2)).toBe(2)
      expect(primorial(3)).toBe(6)     // 2*3
      expect(primorial(5)).toBe(30)    // 2*3*5
      expect(primorial(7)).toBe(210)   // 2*3*5*7
      expect(primorial(11)).toBe(2310) // 2*3*5*7*11
    })
  })

  // Logarithmic integral
  describe('logIntegral', () => {
    it('should return 0 for x <= 2', () => {
      expect(logIntegral(1)).toBe(0)
      expect(logIntegral(2)).toBe(0)
    })

    it('should approximate pi(x) well', () => {
      const pi100 = primeCounting(100)
      const li100 = logIntegral(100)
      // Li(100) should be close to pi(100) = 25
      expect(Math.abs(li100 - pi100)).toBeLessThan(10)
    })
  })

  it('should pass all theorem tests', () => {
    const results = runAnalyticNumberTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
