/**
 * Carmichael Numbers: Pseudoprimes, Korselt's criterion
 * Inspired by mathlib4's NumberTheory.Carmichael.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createCarmichaelNumbersEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CarmichaelNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('Pseudoprime', eSort(lvlSucc(lvlZero)))
  env.axiom('KorseltCriterion', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Basic Number Theory Functions
// ============================================================================

/**
 * Greatest common divisor using Euclidean algorithm
 */
export function gcd(a: number, b: number): number {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b > 0) {
    const temp = b
    b = a % b
    a = temp
  }
  return a
}

/**
 * Modular exponentiation: a^b mod m
 */
export function modPow(base: number, exp: number, mod: number): number {
  if (mod === 1) return 0
  let result = 1
  let b = ((base % mod) + mod) % mod
  let e = exp

  while (e > 0) {
    if (e % 2 === 1) {
      result = (result * b) % mod
    }
    e = Math.floor(e / 2)
    b = (b * b) % mod
  }

  return result
}

/**
 * Check if a number is prime
 */
export function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false

  const sqrt = Math.sqrt(n)
  for (let i = 3; i <= sqrt; i += 2) {
    if (n % i === 0) return false
  }
  return true
}

/**
 * Prime factorization
 */
export function primeFactors(n: number): number[] {
  if (n < 2) return []
  const factors: number[] = []
  let remaining = n

  while (remaining % 2 === 0) {
    factors.push(2)
    remaining = Math.floor(remaining / 2)
  }

  for (let i = 3; i * i <= remaining; i += 2) {
    while (remaining % i === 0) {
      factors.push(i)
      remaining = Math.floor(remaining / i)
    }
  }

  if (remaining > 1) {
    factors.push(remaining)
  }

  return factors
}

/**
 * Distinct prime factors
 */
export function distinctPrimeFactors(n: number): number[] {
  return [...new Set(primeFactors(n))]
}

// ============================================================================
// Fermat Pseudoprimes
// ============================================================================

/**
 * Fermat's little theorem: if p is prime and gcd(a, p) = 1, then a^(p-1) ≡ 1 (mod p)
 *
 * A Fermat pseudoprime to base a is a composite n such that a^(n-1) ≡ 1 (mod n)
 */
export function isFermatPseudoprime(n: number, a: number): boolean {
  if (isPrime(n)) return false
  if (gcd(n, a) !== 1) return false
  return modPow(a, n - 1, n) === 1
}

/**
 * Fermat pseudoprime to base 2 (most common)
 * Also called Poulet number or Sarrus number
 */
export function isFermatPseudoprimeBase2(n: number): boolean {
  return isFermatPseudoprime(n, 2)
}

/**
 * Absolute Fermat pseudoprime (Poulet number that is pseudoprime to all bases)
 */
export function isAbsoluteFermatPseudoprime(n: number, bases: number[] = [2, 3, 5, 7, 11]): boolean {
  if (isPrime(n)) return false
  return bases.every(a => isFermatPseudoprime(n, a))
}

// ============================================================================
// Carmichael Numbers
// ============================================================================

/**
 * Korselt's criterion: n is a Carmichael number iff:
 * 1. n is composite
 * 2. n is square-free (no repeated prime factors)
 * 3. p - 1 divides n - 1 for all prime factors p of n
 */
export function korseltCriterion(n: number): boolean {
  // Check if n is prime
  if (isPrime(n)) return false

  // Get distinct prime factors
  const factors = distinctPrimeFactors(n)

  // Check if square-free (distinct primes count = total prime count)
  if (factors.length !== primeFactors(n).length) return false

  // Check if p - 1 | n - 1 for all prime factors p
  const nMinus1 = n - 1
  for (const p of factors) {
    if (nMinus1 % (p - 1) !== 0) {
      return false
    }
  }

  return true
}

/**
 * Check if n is a Carmichael number
 */
export function isCarmichael(n: number): boolean {
  return korseltCriterion(n)
}

/**
 * Generate all Carmichael numbers up to n
 */
export function carmichaelNumbers(n: number): number[] {
  const carmichaels: number[] = []

  for (let i = 561; i <= n; i++) { // 561 is the smallest Carmichael number
    if (isCarmichael(i)) {
      carmichaels.push(i)
    }
  }

  return carmichaels
}

// ============================================================================
// Known Carmichael Numbers
// ============================================================================

/**
 * First few Carmichael numbers
 */
export const CARMICHAEL_NUMBERS = [
  561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841,
  29341, 41041, 46657, 52633, 62745, 63973, 75361, 101101,
  115921, 126217, 162401, 172081, 188461, 252601, 278545,
  294409, 314821, 334153, 340561, 399001, 410041, 449065,
  488881, 512461
]

/**
 * 1729: Hardy-Ramanujan number (taxicab number)
 * Also a Carmichael number: 7 × 13 × 19
 */
export const HARDY_RAMANUJAN = 1729

/**
 * 561: Smallest Carmichael number
 * 561 = 3 × 11 × 17
 */
export const SMALLEST_CARMICHAEL = 561

// ============================================================================
// Properties of Carmichael Numbers
// ============================================================================

/**
 * Count prime factors of a Carmichael number
 */
export function carmichaelPrimeFactorCount(n: number): number {
  if (!isCarmichael(n)) return -1
  return distinctPrimeFactors(n).length
}

/**
 * Check if Carmichael number has exactly 3 prime factors
 * (Majority of small Carmichael numbers have 3 factors)
 */
export function hasThreePrimeFactors(n: number): boolean {
  return carmichaelPrimeFactorCount(n) === 3
}

/**
 * Carmichael lambda function λ(n)
 * Smallest positive integer m such that a^m ≡ 1 (mod n) for all a coprime to n
 * For prime power p^k: λ(p^k) = φ(p^k) = p^(k-1)(p-1) for p > 2 or k ≤ 2
 * For composite: λ(lcm(λ(p1^k1), ..., λ(pm^km)))
 */
export function carmichaelLambda(n: number): number {
  if (n === 1) return 1
  if (n === 2) return 1
  if (n === 4) return 2

  // Check if prime power of 2
  if (n > 4 && (n & (n - 1)) === 0) {
    const k = Math.log2(n)
    return Math.pow(2, k - 2)
  }

  const factors = primeFactors(n)
  const distinctFactors = distinctPrimeFactors(n)

  // If not square-free, need special handling
  // For simplicity, handle square-free case
  if (factors.length !== distinctFactors.length) {
    // Has repeated factors - compute lcm of λ(p^k)
    const factorCounts = new Map<number, number>()
    for (const p of factors) {
      factorCounts.set(p, (factorCounts.get(p) ?? 0) + 1)
    }

    let result = 1
    for (const [p, k] of factorCounts) {
      let lambdaPk: number
      if (p === 2 && k >= 3) {
        lambdaPk = Math.pow(2, k - 2)
      } else {
        lambdaPk = Math.pow(p, k - 1) * (p - 1)
      }
      result = lcm(result, lambdaPk)
    }
    return result
  }

  // Square-free case: λ(n) = lcm(p1-1, ..., pk-1)
  let result = 1
  for (const p of distinctFactors) {
    result = lcm(result, p - 1)
  }
  return result
}

/**
 * Least common multiple
 */
function lcm(a: number, b: number): number {
  return Math.abs(a * b) / gcd(a, b)
}

/**
 * Euler's totient function φ(n)
 */
export function eulerTotient(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1

  const factors = distinctPrimeFactors(n)
  let result = n

  for (const p of factors) {
    result = Math.floor(result * (1 - 1 / p))
  }

  return result
}

/**
 * Check Carmichael's theorem: λ(n) divides φ(n)
 */
export function lambdaDividesPhi(n: number): boolean {
  const lambda = carmichaelLambda(n)
  const phi = eulerTotient(n)
  return phi % lambda === 0
}

// ============================================================================
// Chernick's Carmichael Numbers
// ============================================================================

/**
 * Chernick's formula for generating Carmichael numbers
 * If k >= 3 and 6k + 1, 12k + 1, 18k + 1 are all prime,
 * then (6k + 1)(12k + 1)(18k + 1) is a Carmichael number
 */
export function chernickCarmichael(k: number): number | null {
  const p1 = 6 * k + 1
  const p2 = 12 * k + 1
  const p3 = 18 * k + 1

  if (isPrime(p1) && isPrime(p2) && isPrime(p3)) {
    return p1 * p2 * p3
  }

  return null
}

/**
 * Generate Chernick Carmichael numbers
 */
export function generateChernickCarmichaels(maxK: number = 100): number[] {
  const result: number[] = []

  for (let k = 1; k <= maxK; k++) {
    const carmichael = chernickCarmichael(k)
    if (carmichael !== null) {
      result.push(carmichael)
    }
  }

  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function runCarmichaelNumbersTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. 561 is smallest Carmichael number
  {
    results.push({
      name: '561_is_carmichael',
      result: isCarmichael(561)
    })
  }

  // 2. 561 = 3 × 11 × 17
  {
    const factors = distinctPrimeFactors(561)
    results.push({
      name: '561_factorization',
      result: factors.length === 3 && factors.includes(3) && factors.includes(11) && factors.includes(17)
    })
  }

  // 3. 1729 is a Carmichael number
  {
    results.push({
      name: '1729_is_carmichael',
      result: isCarmichael(1729)
    })
  }

  // 4. 1729 = 7 × 13 × 19
  {
    const factors = distinctPrimeFactors(1729)
    results.push({
      name: '1729_factorization',
      result: factors.length === 3 && factors.includes(7) && factors.includes(13) && factors.includes(19)
    })
  }

  // 5. Korselt criterion for 1105
  {
    results.push({
      name: 'korselt_1105',
      result: korseltCriterion(1105)
    })
  }

  // 6. 341 is Fermat pseudoprime base 2 but not Carmichael
  {
    const isPseudo = isFermatPseudoprimeBase2(341)
    const isCarm = isCarmichael(341)
    results.push({
      name: '341_pseudoprime_not_carmichael',
      result: isPseudo && !isCarm
    })
  }

  // 7. λ(561) = 80
  {
    const lambda = carmichaelLambda(561)
    results.push({
      name: 'lambda_561',
      result: lambda === 80
    })
  }

  // 8. φ(561) = 320
  {
    const phi = eulerTotient(561)
    results.push({
      name: 'phi_561',
      result: phi === 320
    })
  }

  // 9. λ(n) | φ(n) for 561
  {
    results.push({
      name: 'lambda_divides_phi_561',
      result: lambdaDividesPhi(561)
    })
  }

  // 10. Chernick's formula for k = 6 gives 294409
  {
    const carmichael = chernickCarmichael(6)
    results.push({
      name: 'chernick_k6',
      result: carmichael === 294409
    })
  }

  // 11. 1105 = 5 × 13 × 17
  {
    const factors = distinctPrimeFactors(1105)
    results.push({
      name: '1105_factorization',
      result: factors.length === 3 && factors.includes(5) && factors.includes(13) && factors.includes(17)
    })
  }

  // 12. 6601 is Carmichael
  {
    results.push({
      name: '6601_is_carmichael',
      result: isCarmichael(6601)
    })
  }

  // 13. Prime is not Carmichael
  {
    results.push({
      name: 'prime_not_carmichael',
      result: !isCarmichael(17)
    })
  }

  // 14. Non square-free is not Carmichael
  {
    results.push({
      name: 'non_squarefree_not_carmichael',
      result: !isCarmichael(9)
    })
  }

  // 15. Environment check
  {
    const env = createCarmichaelNumbersEnv()
    results.push({
      name: 'env_has_CarmichaelNumber',
      result: env.has('CarmichaelNumber') && env.has('KorseltCriterion')
    })
  }

  return results
}
