/**
 * Tests for Dedekind Domains module
 */

import { describe, it, expect } from 'vitest'
import {
  createDedekindDomainEnv,
  runDedekindDomainTheorems,
  NumberFieldRing,
  ringOfIntegers,
  makeSquarefree,
  fieldDiscriminant,
  norm,
  trace,
  IdealInField,
  principalIdealInField,
  integerIdeal,
  idealNorm,
  isPrincipal,
  PrimeIdeal,
  factorPrime,
  legendreSymbol,
  factorIdeal,
  primeFactorsList,
  isIntegrallyClosed,
  isNoetherian,
  isKrullDimensionOne,
  isDedekindDomain,
  idealMultiply,
  idealAdd,
  idealDivides,
  idealQuotient,
  verifyUniqueFactorization,
  FractionalIdeal,
  fractionalFromIntegral,
  fractionalMultiply,
  fractionalInverse,
  gcd,
  isPrime,
  sieveOfEratosthenes,
  minkowskiBound,
  classNumber,
  hasUniqueFactorization,
} from '../src/RingTheory/DedekindDomains.js'

describe('DedekindDomains: Environment', () => {
  it('should create environment with all axioms', () => {
    const env = createDedekindDomainEnv()
    expect(env.has('DedekindDomain')).toBe(true)
    expect(env.has('FractionalIdeal')).toBe(true)
    expect(env.has('IdealFactorization')).toBe(true)
    expect(env.has('ClassNumber')).toBe(true)
  })
})

describe('DedekindDomains: Number Field Basics', () => {
  it('should create ring of integers', () => {
    const R = ringOfIntegers(-1)
    expect(R.discriminant).toBe(-1)
    expect(R.halfInteger).toBe(false)
  })

  it('should make numbers squarefree', () => {
    expect(makeSquarefree(12)).toBe(3)
    expect(makeSquarefree(8)).toBe(2)
    expect(makeSquarefree(6)).toBe(6)
    expect(makeSquarefree(1)).toBe(1)
    expect(makeSquarefree(-4)).toBe(-1)
  })

  it('should compute discriminants', () => {
    expect(fieldDiscriminant(-1)).toBe(-4)
    expect(fieldDiscriminant(-5)).toBe(-20)
    expect(fieldDiscriminant(2)).toBe(8)
    expect(fieldDiscriminant(5)).toBe(5)
  })

  it('should compute norms', () => {
    expect(norm(1, 1, -1)).toBe(2)  // N(1+i) = 2
    expect(norm(2, 0, -1)).toBe(4)  // N(2) = 4
    expect(norm(1, 0, 5)).toBe(1)
  })

  it('should compute traces', () => {
    expect(trace(1, 1, -1)).toBe(2)
    expect(trace(3, 0, -1)).toBe(6)
  })
})

describe('DedekindDomains: Legendre Symbol', () => {
  it('should compute Legendre symbols', () => {
    expect(legendreSymbol(1, 7)).toBe(1)
    expect(legendreSymbol(2, 5)).toBe(-1)
    expect(legendreSymbol(4, 5)).toBe(1)
    expect(legendreSymbol(5, 5)).toBe(0)
    expect(legendreSymbol(0, 7)).toBe(0)
  })
})

describe('DedekindDomains: Prime Factorization', () => {
  it('should factor ramified primes', () => {
    // 2 ramifies in Z[i]: disc = -4, 2 | 4
    const f = factorPrime(2, -1)
    expect(f.length).toBe(1)
    expect(f[0].e).toBe(2)
  })

  it('should factor split primes', () => {
    // 5 splits in Z[i]
    const f = factorPrime(5, -1)
    expect(f.length).toBe(2)
    expect(f[0].e).toBe(1)
    expect(f[1].e).toBe(1)
  })

  it('should factor inert primes', () => {
    // 3 is inert in Z[i]
    const f = factorPrime(3, -1)
    expect(f.length).toBe(1)
    expect(f[0].f).toBe(2)
  })

  it('should factor ideals', () => {
    const factors = factorIdeal(6, -1)
    expect(factors.length).toBeGreaterThan(0)
  })

  it('should list prime factors', () => {
    expect(primeFactorsList(12)).toEqual([2, 3])
    expect(primeFactorsList(30)).toEqual([2, 3, 5])
    expect(primeFactorsList(7)).toEqual([7])
  })
})

describe('DedekindDomains: Dedekind Domain Properties', () => {
  it('should verify integrally closed', () => {
    expect(isIntegrallyClosed(-1)).toBe(true)
    expect(isIntegrallyClosed(-5)).toBe(true)
  })

  it('should verify Noetherian', () => {
    expect(isNoetherian(-1)).toBe(true)
  })

  it('should verify Krull dimension 1', () => {
    expect(isKrullDimensionOne(-1)).toBe(true)
  })

  it('should verify Dedekind domain', () => {
    expect(isDedekindDomain(-1)).toBe(true)
    expect(isDedekindDomain(-5)).toBe(true)
    expect(isDedekindDomain(2)).toBe(true)
  })
})

describe('DedekindDomains: Ideal Operations', () => {
  it('should compute ideal norms', () => {
    const I = integerIdeal(6, -1)
    expect(idealNorm(I)).toBe(6)
  })

  it('should multiply ideals', () => {
    const I = integerIdeal(2, -1)
    const J = integerIdeal(3, -1)
    const IJ = idealMultiply(I, J)
    expect(idealNorm(IJ)).toBe(6)
  })

  it('should add ideals', () => {
    const I = integerIdeal(4, -1)
    const J = integerIdeal(6, -1)
    const sum = idealAdd(I, J)
    expect(idealNorm(sum)).toBe(2)  // gcd(4,6) = 2
  })

  it('should check ideal division', () => {
    const I = integerIdeal(2, -1)
    const J = integerIdeal(6, -1)
    expect(idealDivides(I, J)).toBe(true)
    expect(idealDivides(J, I)).toBe(false)
  })

  it('should compute ideal quotient', () => {
    const I = integerIdeal(6, -1)
    const J = integerIdeal(2, -1)
    const q = idealQuotient(I, J)
    expect(idealNorm(q)).toBe(3)
  })
})

describe('DedekindDomains: Fractional Ideals', () => {
  it('should create fractional ideals', () => {
    const I = integerIdeal(6, -1)
    const FI = fractionalFromIntegral(I)
    expect(FI.denominator).toBe(1)
  })

  it('should multiply fractional ideals', () => {
    const FI = fractionalFromIntegral(integerIdeal(2, -1))
    const FJ = fractionalFromIntegral(integerIdeal(3, -1))
    const prod = fractionalMultiply(FI, FJ)
    expect(idealNorm(prod.numerator)).toBe(6)
  })

  it('should invert fractional ideals', () => {
    const FI = fractionalFromIntegral(integerIdeal(6, -1))
    const inv = fractionalInverse(FI)
    expect(inv.denominator).toBe(6)
  })
})

describe('DedekindDomains: Class Number', () => {
  it('should compute Minkowski bound', () => {
    const b = minkowskiBound(-1)
    expect(b).toBeGreaterThan(0)
    expect(b).toBeLessThan(2)
  })

  it('should compute class number', () => {
    expect(classNumber(-1)).toBe(1)  // Z[i] has class number 1
  })

  it('should check unique factorization', () => {
    expect(hasUniqueFactorization(-1)).toBe(true)
  })

  it('should verify unique factorization', () => {
    expect(verifyUniqueFactorization(6, -1)).toBe(true)
  })
})

describe('DedekindDomains: Utility Functions', () => {
  it('should compute gcd', () => {
    expect(gcd(12, 8)).toBe(4)
    expect(gcd(7, 13)).toBe(1)
  })

  it('should check primality', () => {
    expect(isPrime(2)).toBe(true)
    expect(isPrime(7)).toBe(true)
    expect(isPrime(1)).toBe(false)
    expect(isPrime(4)).toBe(false)
  })

  it('should sieve primes', () => {
    const primes = sieveOfEratosthenes(20)
    expect(primes).toEqual([2, 3, 5, 7, 11, 13, 17, 19])
  })
})

describe('DedekindDomains: Theorems', () => {
  it('should pass all theorem tests', () => {
    const results = runDedekindDomainTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const { name, result } of results) {
      expect(result, `Theorem ${name} should hold`).toBe(true)
    }
  })
})
