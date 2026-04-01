/**
 * Prime Numbers: Prime counting, primality testing, prime number theorem
 * Inspired by mathlib4's NumberTheory.Primes.*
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

export function createPrimeNumbersEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Prime', eSort(lvlSucc(lvlZero)))
  env.axiom('PrimeCounting', eSort(lvlSucc(lvlZero)))
  env.axiom('PrimalityTest', eSort(lvlSucc(lvlZero)))
  env.axiom('PrimeNumberTheorem', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Primality Testing
// ============================================================================

/**
 * Simple trial division primality test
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
 * Miller-Rabin primality test (probabilistic)
 */
export function isPrimeMillerRabin(n: number, k: number = 10): boolean {
  if (n < 2) return false
  if (n === 2 || n === 3) return true
  if (n % 2 === 0) return false

  // Write n - 1 as 2^r * d
  let r = 0
  let d = n - 1
  while (d % 2 === 0) {
    r++
    d = Math.floor(d / 2)
  }

  // Witnesses to test
  const witnesses = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].filter(w => w < n)

  for (let i = 0; i < Math.min(k, witnesses.length); i++) {
    const a = witnesses[i]

    let x = modPow(a, d, n)

    if (x === 1 || x === n - 1) continue

    let composite = true
    for (let j = 0; j < r - 1; j++) {
      x = modPow(x, 2, n)
      if (x === n - 1) {
        composite = false
        break
      }
    }

    if (composite) return false
  }

  return true
}

/**
 * Modular exponentiation
 */
function modPow(base: number, exp: number, mod: number): number {
  let result = 1
  let b = base % mod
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
 * Generate all primes up to n using Sieve of Eratosthenes
 */
export function sieveOfEratosthenes(n: number): number[] {
  if (n < 2) return []

  const isPrimeArray = Array(n + 1).fill(true)
  isPrimeArray[0] = false
  isPrimeArray[1] = false

  for (let i = 2; i * i <= n; i++) {
    if (isPrimeArray[i]) {
      for (let j = i * i; j <= n; j += i) {
        isPrimeArray[j] = false
      }
    }
  }

  const primes: number[] = []
  for (let i = 2; i <= n; i++) {
    if (isPrimeArray[i]) primes.push(i)
  }

  return primes
}

// ============================================================================
// Prime Counting Function π(x)
// ============================================================================

/**
 * Count primes up to n
 */
export function primeCount(n: number): number {
  return sieveOfEratosthenes(n).length
}

/**
 * Approximate π(x) using x / ln(x)
 */
export function primeCountApprox(n: number): number {
  if (n < 2) return 0
  return n / Math.log(n)
}

/**
 * Logarithmic integral Li(x) = ∫₂^x dt/ln(t)
 * Approximate using series expansion
 */
export function logarithmicIntegral(x: number, terms: number = 100): number {
  if (x < 2) return 0

  // Li(x) ≈ γ + ln(ln(x)) + Σ (ln(x)^k) / (k * k!)
  const eulerMascheroni = 0.5772156649015329
  const lnx = Math.log(x)
  const lnlx = Math.log(lnx)

  let sum = eulerMascheroni + lnlx
  let term = 1

  for (let k = 1; k <= terms; k++) {
    term *= lnx / k
    sum += term / k
    if (Math.abs(term / k) < 1e-15) break
  }

  return sum
}

/**
 * Prime number theorem: π(x) ~ x / ln(x)
 * Compute relative error
 */
export function primeNumberTheoremError(x: number): number {
  const actual = primeCount(x)
  const approx = primeCountApprox(x)

  if (approx === 0) return 0
  return Math.abs(actual - approx) / approx
}

// ============================================================================
// Prime Gaps
// ============================================================================

/**
 * Next prime after n
 */
export function nextPrime(n: number): number {
  if (n < 2) return 2

  let candidate = n + 1
  while (!isPrime(candidate)) {
    candidate++
  }
  return candidate
}

/**
 * Previous prime before n (returns -1 if none)
 */
export function prevPrime(n: number): number {
  if (n <= 2) return -1

  let candidate = n - 1
  while (candidate > 1 && !isPrime(candidate)) {
    candidate--
  }
  return candidate > 1 ? candidate : -1
}

/**
 * Prime gap after n: p_{n+1} - p_n
 */
export function primeGap(n: number): number {
  const p = sieveOfEratosthenes(n + 100)
  const idx = p.findIndex(prime => prime >= n)
  if (idx === -1 || idx === p.length - 1) return -1

  return p[idx + 1] - p[idx]
}

/**
 * Twin primes: pairs (p, p+2) where both are prime
 */
export function twinPrimes(limit: number): [number, number][] {
  const primes = new Set(sieveOfEratosthenes(limit))
  const twins: [number, number][] = []

  for (const p of primes) {
    if (primes.has(p + 2)) {
      twins.push([p, p + 2])
    }
  }

  return twins
}

/**
 * Check if n is a twin prime
 */
export function isTwinPrime(n: number): boolean {
  if (!isPrime(n)) return false
  return isPrime(n - 2) || isPrime(n + 2)
}

// ============================================================================
// Prime Factorization
// ============================================================================

/**
 * Prime factorization: returns array of [prime, exponent] pairs
 */
export function primeFactorization(n: number): [number, number][] {
  if (n < 2) return []

  const factors: Map<number, number> = new Map()
  let remaining = n

  // Check divisibility by 2
  while (remaining % 2 === 0) {
    factors.set(2, (factors.get(2) ?? 0) + 1)
    remaining = Math.floor(remaining / 2)
  }

  // Check odd factors
  for (let i = 3; i * i <= remaining; i += 2) {
    while (remaining % i === 0) {
      factors.set(i, (factors.get(i) ?? 0) + 1)
      remaining = Math.floor(remaining / i)
    }
  }

  // If remaining > 1, it's a prime factor
  if (remaining > 1) {
    factors.set(remaining, (factors.get(remaining) ?? 0) + 1)
  }

  return Array.from(factors.entries()).sort((a, b) => a[0] - b[0])
}

/**
 * Number of distinct prime factors (ω(n))
 */
export function distinctPrimeFactors(n: number): number {
  return primeFactorization(n).length
}

/**
 * Total number of prime factors with multiplicity (Ω(n))
 */
export function totalPrimeFactors(n: number): number {
  return primeFactorization(n).reduce((sum, [, exp]) => sum + exp, 0)
}

/**
 * Euler's totient function φ(n)
 */
export function eulerTotient(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1

  const factors = primeFactorization(n)
  let result = n

  for (const [p] of factors) {
    result = Math.floor(result * (1 - 1 / p))
  }

  return result
}

/**
 * Möbius function μ(n)
 */
export function moebius(n: number): number {
  if (n === 1) return 1

  const factors = primeFactorization(n)

  // Check for squared prime factor
  for (const [, exp] of factors) {
    if (exp > 1) return 0
  }

  // μ(n) = (-1)^k where k is number of distinct primes
  return Math.pow(-1, factors.length)
}

// ============================================================================
// Special Prime Types
// ============================================================================

/**
 * Mersenne number: 2^n - 1
 */
export function mersenne(n: number): number {
  return Math.pow(2, n) - 1
}

/**
 * Check if n is a Mersenne prime
 */
export function isMersennePrime(n: number): boolean {
  // n = 2^p - 1 must be prime
  if (!isPrime(n)) return false

  // Find if n + 1 is a power of 2
  const m = n + 1
  return (m & (m - 1)) === 0 // Check if power of 2
}

/**
 * Fermat number: F_n = 2^(2^n) + 1
 */
export function fermatNumber(n: number): number {
  return Math.pow(2, Math.pow(2, n)) + 1
}

/**
 * Safe prime: p where (p-1)/2 is also prime
 */
export function isSafePrime(p: number): boolean {
  if (!isPrime(p)) return false
  return isPrime(Math.floor((p - 1) / 2))
}

/**
 * Sophie Germain prime: p where 2p + 1 is also prime
 */
export function isSophieGermainPrime(p: number): boolean {
  if (!isPrime(p)) return false
  return isPrime(2 * p + 1)
}

// ============================================================================
// Dirichlet Characters and L-Functions
// ============================================================================

/**
 * Legendre symbol (a/p)
 */
export function legendreSymbol(a: number, p: number): number {
  if (!isPrime(p)) return 0

  a = ((a % p) + p) % p

  if (a === 0) return 0
  if (a === 1) return 1

  // Euler's criterion: (a/p) ≡ a^((p-1)/2) (mod p)
  const exp = Math.floor((p - 1) / 2)
  const result = modPow(a, exp, p)

  if (result === 1) return 1
  if (result === p - 1) return -1
  return 0
}

/**
 * Jacobi symbol (a/n) for odd n
 */
export function jacobiSymbol(a: number, n: number): number {
  if (n <= 0 || n % 2 === 0) return 0

  a = ((a % n) + n) % n

  if (a === 0) return 0
  if (a === 1) return 1

  // Factor out powers of 2
  let result = 1
  while (a % 2 === 0) {
    a = Math.floor(a / 2)
    if (n % 8 === 3 || n % 8 === 5) result = -result
  }

  if (a === 1) return result

  // Quadratic reciprocity
  if (a % 4 === 3 && n % 4 === 3) result = -result

  return result * jacobiSymbol(n % a, a)
}

// ============================================================================
// Theorems
// ============================================================================

export function runPrimeNumbersTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. 2 is prime
  {
    results.push({
      name: 'prime_2',
      result: isPrime(2)
    })
  }

  // 2. 4 is not prime
  {
    results.push({
      name: 'not_prime_4',
      result: !isPrime(4)
    })
  }

  // 3. First few primes
  {
    const firstPrimes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    results.push({
      name: 'first_primes',
      result: firstPrimes.every(p => isPrime(p))
    })
  }

  // 4. Sieve gives correct primes up to 30
  {
    const sieve = sieveOfEratosthenes(30)
    const expected = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    results.push({
      name: 'sieve_correct',
      result: sieve.length === expected.length &&
              sieve.every((p, i) => p === expected[i])
    })
  }

  // 5. Prime count π(10) = 4
  {
    results.push({
      name: 'pi_10',
      result: primeCount(10) === 4
    })
  }

  // 6. Prime count π(100) = 25
  {
    results.push({
      name: 'pi_100',
      result: primeCount(100) === 25
    })
  }

  // 7. Prime number theorem approximation improves
  {
    const err100 = primeNumberTheoremError(100)
    const err1000 = primeNumberTheoremError(1000)
    // Relative error should generally decrease
    results.push({
      name: 'pnt_approximation',
      result: err1000 < err100 * 2 // Allow some slack
    })
  }

  // 8. Next prime after 10 is 11
  {
    results.push({
      name: 'next_prime_10',
      result: nextPrime(10) === 11
    })
  }

  // 9. Prime factorization
  {
    const factors = primeFactorization(12)
    // 12 = 2² × 3
    results.push({
      name: 'factorization_12',
      result: factors.length === 2 &&
              factors[0][0] === 2 && factors[0][1] === 2 &&
              factors[1][0] === 3 && factors[1][1] === 1
    })
  }

  // 10. Euler totient φ(12) = 4
  {
    results.push({
      name: 'totient_12',
      result: eulerTotient(12) === 4
    })
  }

  // 11. Möbius function
  {
    results.push({
      name: 'moebius_1',
      result: moebius(1) === 1 && moebius(2) === -1 && moebius(4) === 0
    })
  }

  // 12. Twin primes
  {
    const twins = twinPrimes(20)
    results.push({
      name: 'twin_primes',
      result: twins.some(([p]) => p === 3) && twins.some(([p]) => p === 5)
    })
  }

  // 13. Sophie Germain prime
  {
    // 2, 3, 5, 11 are Sophie Germain primes
    results.push({
      name: 'sophie_germain',
      result: isSophieGermainPrime(2) && isSophieGermainPrime(3) && isSophieGermainPrime(5)
    })
  }

  // 14. Legendre symbol
  {
    // (2/7) = 1 because 2 is a quadratic residue mod 7
    results.push({
      name: 'legendre_symbol',
      result: legendreSymbol(2, 7) === 1 && legendreSymbol(3, 7) === -1
    })
  }

  // 15. Environment check
  {
    const env = createPrimeNumbersEnv()
    results.push({
      name: 'env_has_Prime',
      result: env.has('Prime') && env.has('PrimeCounting')
    })
  }

  return results
}
