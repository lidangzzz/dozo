/**
 * Tests for Number Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createNumberTheoryEnv,
  divides,
  quotient,
  remainder,
  gcd,
  lcm,
  isPrime,
  nextPrime,
  primeFactors,
  primeFactorCount,
  totient,
  modPow,
  factorial,
  binomial,
  fibonacci,
  gcd_comm,
  gcd_assoc,
  gcd_zero_left,
  gcd_zero_right,
  gcd_divides_left,
  gcd_divides_right,
  lcm_gcd,
  prime_def,
  fermat_little,
  euler_totient_product,
  fibonacci_satisfies_recurrence,
  factorial_growth,
  binomial_symmetry,
  pascal_identity,
  divides_trans,
  divides_add,
  divides_mul,
  unique_factorization,
  runNumberTheoryTheorems
} from '../src/NumberTheory/Basic'

describe('Number Theory', () => {
  it('should create environment', () => {
    const env = createNumberTheoryEnv()
    expect(env.has('Prime')).toBe(true)
    expect(env.has('gcd')).toBe(true)
    expect(env.has('lcm')).toBe(true)
  })

  it('should check divisibility', () => {
    expect(divides(2, 6)).toBe(true)
    expect(divides(3, 6)).toBe(true)
    expect(divides(4, 6)).toBe(false)
    expect(divides(1, 6)).toBe(true)
    expect(divides(6, 6)).toBe(true)
  })

  it('should compute quotient and remainder', () => {
    expect(quotient(7, 3)).toBe(2)
    expect(remainder(7, 3)).toBe(1)
    expect(remainder(-7, 3)).toBe(2) // always non-negative
  })

  it('should compute GCD', () => {
    expect(gcd(12, 18)).toBe(6)
    expect(gcd(7, 11)).toBe(1)
    expect(gcd(0, 5)).toBe(5)
    expect(gcd(5, 0)).toBe(5)
    expect(gcd(100, 75)).toBe(25)
  })

  it('should compute LCM', () => {
    expect(lcm(4, 6)).toBe(12)
    expect(lcm(3, 7)).toBe(21)
    expect(lcm(0, 5)).toBe(0)
  })

  it('should test primality', () => {
    expect(isPrime(2)).toBe(true)
    expect(isPrime(3)).toBe(true)
    expect(isPrime(4)).toBe(false)
    expect(isPrime(5)).toBe(true)
    expect(isPrime(6)).toBe(false)
    expect(isPrime(7)).toBe(true)
    expect(isPrime(11)).toBe(true)
    expect(isPrime(13)).toBe(true)
    expect(isPrime(15)).toBe(false)
    expect(isPrime(1)).toBe(false)
    expect(isPrime(0)).toBe(false)
  })

  it('should find next prime', () => {
    expect(nextPrime(2)).toBe(3)
    expect(nextPrime(3)).toBe(5)
    expect(nextPrime(5)).toBe(7)
    expect(nextPrime(10)).toBe(11)
  })

  it('should factorize', () => {
    expect(primeFactors(12)).toEqual([2, 2, 3])
    expect(primeFactors(30)).toEqual([2, 3, 5])
    expect(primeFactors(7)).toEqual([7])
    expect(primeFactors(1)).toEqual([])
  })

  it('should count prime factors', () => {
    expect(primeFactorCount(12, 2)).toBe(2)
    expect(primeFactorCount(12, 3)).toBe(1)
    expect(primeFactorCount(12, 5)).toBe(0)
  })

  it('should compute Euler totient', () => {
    expect(totient(1)).toBe(1)
    expect(totient(7)).toBe(6) // prime
    expect(totient(12)).toBe(4)
  })

  it('should compute modular exponentiation', () => {
    expect(modPow(2, 10, 1000)).toBe(24)  // 1024 mod 1000
    expect(modPow(3, 4, 5)).toBe(1)  // 81 mod 5
    expect(modPow(2, 3, 7)).toBe(1)  // 8 mod 7
  })

  it('should compute Fibonacci numbers', () => {
    expect(fibonacci(0)).toBe(0)
    expect(fibonacci(1)).toBe(1)
    expect(fibonacci(2)).toBe(1)
    expect(fibonacci(3)).toBe(2)
    expect(fibonacci(4)).toBe(3)
    expect(fibonacci(5)).toBe(5)
    expect(fibonacci(10)).toBe(55)
  })

  it('should compute factorial', () => {
    expect(factorial(0)).toBe(1)
    expect(factorial(1)).toBe(1)
    expect(factorial(5)).toBe(120)
    expect(factorial(10)).toBe(3628800)
  })

  it('should compute binomial coefficients', () => {
    expect(binomial(5, 0)).toBe(1)
    expect(binomial(5, 1)).toBe(5)
    expect(binomial(5, 2)).toBe(10)
    expect(binomial(5, 3)).toBe(10)
    expect(binomial(5, 5)).toBe(1)
  })

  it('should satisfy GCD laws', () => {
    expect(gcd_comm(12, 18)).toBe(true)
    expect(gcd_assoc(12, 18, 24)).toBe(true)
    expect(gcd_zero_left(42)).toBe(true)
    expect(gcd_zero_right(42)).toBe(true)
    expect(gcd_divides_left(12, 18)).toBe(true)
    expect(gcd_divides_right(12, 18)).toBe(true)
  })

  it('should satisfy LCM-GCD relationship', () => {
    expect(lcm_gcd(12, 18)).toBe(true)
    expect(lcm_gcd(7, 11)).toBe(true)
  })

  it('should satisfy prime definition', () => {
    expect(prime_def(2)).toBe(true)
    expect(prime_def(7)).toBe(true)
    expect(prime_def(11)).toBe(true)
  })

  it('should satisfy Fermat\'s little theorem', () => {
    expect(fermat_little(7, 3)).toBe(true)
    expect(fermat_little(11, 5)).toBe(true)
  })

  it('should satisfy Euler totient for primes', () => {
    expect(euler_totient_product(2)).toBe(true)
    expect(euler_totient_product(7)).toBe(true)
    expect(euler_totient_product(11)).toBe(true)
  })

  it('should satisfy Fibonacci recurrence', () => {
    for (let n = 2; n <= 20; n++) {
      expect(fibonacci_satisfies_recurrence(n)).toBe(true)
    }
  })

  it('should satisfy factorial growth', () => {
    expect(factorial_growth(5)).toBe(true)
    expect(factorial_growth(10)).toBe(true)
  })

  it('should satisfy binomial symmetry', () => {
    expect(binomial_symmetry(10, 3)).toBe(true)
    expect(binomial_symmetry(8, 2)).toBe(true)
  })

  it('should satisfy Pascal identity', () => {
    expect(pascal_identity(10, 4)).toBe(true)
    expect(pascal_identity(8, 3)).toBe(true)
  })

  it('should satisfy divisibility laws', () => {
    expect(divides_trans(3, 6, 12)).toBe(true)
    expect(divides_add(3, 6, 9)).toBe(true)
    expect(divides_mul(3, 5)).toBe(true)
  })

  it('should satisfy unique factorization', () => {
    expect(unique_factorization(360)).toBe(true)
    expect(unique_factorization(100)).toBe(true)
    expect(unique_factorization(42)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runNumberTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
