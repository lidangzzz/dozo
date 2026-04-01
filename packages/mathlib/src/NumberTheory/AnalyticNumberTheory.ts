/**
 * Analytic Number Theory: prime counting, Chebyshev functions, Mobius/Mertens,
 * Euler totient sums, Riemann zeta, Dirichlet characters and L-functions,
 * sieve of Eratosthenes, Goldbach verification, twin primes, primorial, Li(x).
 * Inspired by mathlib4's NumberTheory.*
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

export function createAnalyticNumberTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PrimeDistribution', eSort(lvlSucc(lvlZero)))
  env.axiom('RiemannZeta', eSort(lvlSucc(lvlZero)))
  env.axiom('DirichletCharacter', eSort(lvlSucc(lvlZero)))
  env.axiom('LFunction', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Helpers
// ============================================================================

const EPS = 1e-10

function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

function gcd(a: number, b: number): number {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b !== 0) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

function binomial(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < Math.min(k, n - k); i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

// ============================================================================
// Sieve of Eratosthenes
// ============================================================================

/**
 * Sieve of Eratosthenes: returns a boolean array where sieve[i] = true iff i is prime.
 * Index 0..limit inclusive.
 */
export function sieveOfEratosthenes(limit: number): boolean[] {
  if (limit < 0) limit = 0
  const sieve = new Array<boolean>(limit + 1).fill(true)
  sieve[0] = false
  if (limit >= 1) sieve[1] = false
  for (let p = 2; p * p <= limit; p++) {
    if (sieve[p]) {
      for (let multiple = p * p; multiple <= limit; multiple += p) {
        sieve[multiple] = false
      }
    }
  }
  return sieve
}

// ============================================================================
// Prime counting function pi(x)
// ============================================================================

/**
 * Compute pi(x) = #{p <= x : p is prime} using the sieve of Eratosthenes.
 */
export function primeCounting(x: number): number {
  if (x < 2) return 0
  const size = Math.floor(x) + 1
  const sieve = sieveOfEratosthenes(Math.floor(x))
  let count = 0
  for (let i = 2; i < size; i++) {
    if (sieve[i]) count++
  }
  return count
}

// ============================================================================
// Chebyshev functions: theta(x) and psi(x)
// ============================================================================

/**
 * Chebyshev theta function: theta(x) = sum_{p <= x, p prime} ln(p)
 */
export function chebyshevTheta(x: number): number {
  let sum = 0
  for (let p = 2; p <= x; p++) {
    if (isPrime(p)) {
      sum += Math.log(p)
    }
  }
  return sum
}

/**
 * Chebyshev psi function: psi(x) = sum_{p^k <= x, p prime, k >= 1} ln(p)
 * Equivalently, sum_{n <= x} Lambda(n) where Lambda is the von Mangoldt function.
 */
export function chebyshevPsi(x: number): number {
  let sum = 0
  for (let p = 2; p <= x; p++) {
    if (!isPrime(p)) continue
    const logP = Math.log(p)
    let pk = p
    while (pk <= x) {
      sum += logP
      pk *= p
    }
  }
  return sum
}

// ============================================================================
// Mobius function mu(n)
// ============================================================================

/**
 * Compute the Mobius function mu(n):
 *   mu(n) = 1   if n is squarefree with an even number of prime factors
 *   mu(n) = -1  if n is squarefree with an odd number of prime factors
 *   mu(n) = 0   if n has a squared prime factor
 */
export function mobiusFunction(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1
  let count = 0
  let remaining = n
  for (let p = 2; p * p <= remaining; p++) {
    if (remaining % p === 0) {
      remaining = remaining / p
      if (remaining % p === 0) return 0 // squared factor
      count++
    }
  }
  if (remaining > 1) count++
  return count % 2 === 0 ? 1 : -1
}

// ============================================================================
// Mertens function M(x)
// ============================================================================

/**
 * Compute the Mertens function M(x) = sum_{n <= x} mu(n).
 */
export function mertensFunction(x: number): number {
  let sum = 0
  for (let n = 1; n <= x; n++) {
    sum += mobiusFunction(n)
  }
  return sum
}

// ============================================================================
// Euler totient phi(n) and sum Sigma phi(n)
// ============================================================================

/**
 * Compute Euler's totient function phi(n).
 */
export function eulerTotient(n: number): number {
  if (n <= 0) return 0
  let result = n
  let remaining = n
  for (let p = 2; p * p <= remaining; p++) {
    if (remaining % p === 0) {
      while (remaining % p === 0) {
        remaining = remaining / p
      }
      result -= result / p
    }
  }
  if (remaining > 1) {
    result -= result / remaining
  }
  return result
}

/**
 * Compute sum_{n=1}^{N} phi(n).
 */
export function eulerTotientSum(N: number): number {
  let sum = 0
  for (let n = 1; n <= N; n++) {
    sum += eulerTotient(n)
  }
  return sum
}

// ============================================================================
// Prime number theorem approximation: pi(x) ~ x/ln(x)
// ============================================================================

/**
 * Verify the prime number theorem approximation pi(x) ~ x/ln(x).
 * Returns the relative error |pi(x) - x/ln(x)| / pi(x).
 */
export function primeNumberTheoremCheck(x: number): number {
  if (x < 2) return 0
  const piX = primeCounting(x)
  const approx = x / Math.log(x)
  if (piX === 0) return 0
  return Math.abs(piX - approx) / piX
}

// ============================================================================
// Riemann zeta function
// ============================================================================

/**
 * Compute the Riemann zeta function zeta(s) for real s > 1.
 * Uses the Dirichlet series: zeta(s) = sum_{n=1}^{infinity} 1/n^s
 * truncated to `terms` terms.
 */
export function riemannZeta(s: number, terms: number = 10000): number {
  if (s <= 1) return Infinity
  let sum = 0
  for (let n = 1; n <= terms; n++) {
    sum += 1 / Math.pow(n, s)
  }
  return sum
}

// ============================================================================
// Dirichlet characters mod k
// ============================================================================

/**
 * Compute the principal Dirichlet character chi_0 mod k:
 *   chi_0(n) = 1 if gcd(n, k) = 1, else 0.
 * Returns an array of chi_0(1), chi_0(2), ..., chi_0(k).
 */
export function dirichletCharacters(k: number): number[] {
  if (k <= 0) return []
  const chars: number[] = []
  for (let n = 1; n <= k; n++) {
    chars.push(gcd(n, k) === 1 ? 1 : 0)
  }
  return chars
}

/**
 * Evaluate the principal Dirichlet character chi_0 mod k at n.
 */
export function dirichletCharacter(n: number, k: number): number {
  if (k <= 0) return 0
  const nMod = ((n % k) + k) % k
  if (nMod === 0) return 0
  return gcd(nMod, k) === 1 ? 1 : 0
}

// ============================================================================
// Dirichlet L-functions (approximate)
// ============================================================================

/**
 * Approximate the Dirichlet L-function L(s, chi_0) for the principal character mod k.
 * L(s, chi_0) = zeta(s) * product_{p | k} (1 - p^{-s})
 * For s > 1.
 */
export function dirichletLFunction(s: number, k: number, terms: number = 10000): number {
  if (s <= 1 || k <= 0) return Infinity
  // Compute the product over primes dividing k
  let product = 1
  for (let p = 2; p <= k; p++) {
    if (isPrime(p) && k % p === 0) {
      product *= (1 - Math.pow(p, -s))
    }
  }
  return riemannZeta(s, terms) * product
}

// ============================================================================
// Goldbach conjecture verification
// ============================================================================

/**
 * Verify Goldbach's conjecture for all even numbers up to `limit`.
 * Returns true if every even number 4, 6, ..., limit can be written as p + q
 * for primes p and q.
 */
export function goldbachCheck(limit: number): boolean {
  if (limit < 4) return true
  const sieve = sieveOfEratosthenes(limit)
  for (let n = 4; n <= limit; n += 2) {
    let found = false
    for (let p = 2; p <= n / 2; p++) {
      if (sieve[p] && sieve[n - p]) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

// ============================================================================
// Twin prime counting
// ============================================================================

/**
 * Count twin prime pairs (p, p+2) with p+2 <= x.
 */
export function twinPrimeCount(x: number): number {
  if (x < 3) return 0
  const sieve = sieveOfEratosthenes(Math.floor(x))
  let count = 0
  for (let p = 2; p <= x - 2; p++) {
    if (sieve[p] && sieve[p + 2]) count++
  }
  return count
}

// ============================================================================
// Primorial computation
// ============================================================================

/**
 * Compute the primorial p# = product of all primes <= n.
 */
export function primorial(n: number): number {
  let product = 1
  for (let p = 2; p <= n; p++) {
    if (isPrime(p)) {
      product *= p
    }
  }
  return product
}

// ============================================================================
// Logarithmic integral Li(x)
// ============================================================================

/**
 * Compute the logarithmic integral Li(x) = integral from 2 to x of dt/ln(t).
 * Approximated numerically using the trapezoidal rule.
 */
export function logIntegral(x: number): number {
  if (x <= 2) return 0
  const steps = Math.max(1000, Math.floor(x * 10))
  const dx = (x - 2) / steps
  let sum = 0
  for (let i = 0; i <= steps; i++) {
    const t = 2 + i * dx
    const w = (i === 0 || i === steps) ? 0.5 : 1.0
    sum += w / Math.log(t)
  }
  return sum * dx
}

// ============================================================================
// Theorems
// ============================================================================

function theoremPrimeCountingKnown(): boolean {
  return (
    primeCounting(2) === 1 &&
    primeCounting(10) === 4 &&
    primeCounting(20) === 8 &&
    primeCounting(100) === 25 &&
    primeCounting(1000) === 168
  )
}

function theoremChebyshevThetaMonotone(): boolean {
  // theta(x) should be non-decreasing
  let prev = 0
  for (let x = 2; x <= 100; x += 5) {
    const theta = chebyshevTheta(x)
    if (theta < prev - EPS) return false
    prev = theta
  }
  return true
}

function theoremChebyshevPsiBound(): boolean {
  // psi(x) should be close to x (bounded by constant * x)
  for (const x of [50, 100, 200, 500]) {
    const psi = chebyshevPsi(x)
    if (psi < 0.5 * x || psi > 1.5 * x) return false
  }
  return true
}

function theoremMobiusInversion(): boolean {
  // sum_{d|n} mu(d) = [n=1]
  for (let n = 1; n <= 50; n++) {
    let sum = 0
    for (let d = 1; d <= n; d++) {
      if (n % d === 0) sum += mobiusFunction(d)
    }
    if (n === 1 && sum !== 1) return false
    if (n !== 1 && sum !== 0) return false
  }
  return true
}

function theoremMobiusMultiplicative(): boolean {
  // mu is multiplicative: if gcd(a,b)=1 then mu(ab) = mu(a)*mu(b)
  for (let a = 1; a <= 30; a++) {
    for (let b = 1; b <= 30; b++) {
      if (gcd(a, b) === 1) {
        if (mobiusFunction(a * b) !== mobiusFunction(a) * mobiusFunction(b)) return false
      }
    }
  }
  return true
}

function theoremMertensKnownValues(): boolean {
  // M(1)=1, M(2)=0, M(3)=-1, M(4)=-1, M(5)=-2, M(6)=-1, M(10)=-1
  return (
    mertensFunction(1) === 1 &&
    mertensFunction(2) === 0 &&
    mertensFunction(3) === -1 &&
    mertensFunction(4) === -1 &&
    mertensFunction(5) === -2 &&
    mertensFunction(6) === -1 &&
    mertensFunction(10) === -1
  )
}

function theoremEulerTotientSum(): boolean {
  // sum_{n=1}^{N} phi(n) = 3N^2/pi^2 + O(N log N)
  // For N=100, sum should be close to 3*10000/pi^2 ≈ 3039.6
  const N = 100
  const s = eulerTotientSum(N)
  const expected = (3 * N * N) / (Math.PI * Math.PI)
  // Allow 15% relative error
  return Math.abs(s - expected) / expected < 0.15
}

function theoremEulerTotientForPrimes(): boolean {
  // phi(p) = p-1 for primes p
  for (const p of [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]) {
    if (eulerTotient(p) !== p - 1) return false
  }
  return true
}

function theoremPNT(): boolean {
  // pi(x) ~ x/ln(x), relative error should decrease with x
  const tests = [100, 1000, 10000]
  for (const x of tests) {
    const err = primeNumberTheoremCheck(x)
    if (err > 0.2) return false
  }
  return true
}

function theoremZetaKnownValues(): boolean {
  const z2 = riemannZeta(2, 10000)
  if (Math.abs(z2 - Math.PI * Math.PI / 6) > 0.01) return false
  const z4 = riemannZeta(4, 10000)
  if (Math.abs(z4 - Math.pow(Math.PI, 4) / 90) > 0.001) return false
  const z6 = riemannZeta(6, 10000)
  if (Math.abs(z6 - Math.pow(Math.PI, 6) / 945) > 0.001) return false
  return true
}

function theoremDirichletCharacterMultiplicative(): boolean {
  const k = 7
  for (let a = 1; a <= 20; a++) {
    for (let b = 1; b <= 20; b++) {
      const chiA = dirichletCharacter(a, k)
      const chiB = dirichletCharacter(b, k)
      const chiAB = dirichletCharacter(a * b, k)
      if (chiAB !== chiA * chiB) return false
    }
  }
  return true
}

function theoremDirichletLFunction(): boolean {
  // For k=1 (no primes dividing k), L(s, chi_0) = zeta(s)
  const z2 = riemannZeta(2, 10000)
  const l2 = dirichletLFunction(2, 1, 10000)
  if (Math.abs(z2 - l2) > 0.01) return false

  // For k > 1, L(s, chi_0) < zeta(s)
  const l2k2 = dirichletLFunction(2, 2, 10000)
  if (l2k2 >= z2) return false
  return true
}

function theoremGoldbachSmall(): boolean {
  return goldbachCheck(100)
}

function theoremTwinPrimesKnown(): boolean {
  // Twin prime pairs up to 20: (3,5), (5,7), (11,13), (17,19) => 4
  return twinPrimeCount(20) === 4
}

function theoremPrimorialKnown(): boolean {
  // 2#=2, 3#=6, 5#=30, 7#=210, 11#=2310
  return (
    primorial(2) === 2 &&
    primorial(3) === 6 &&
    primorial(5) === 30 &&
    primorial(7) === 210 &&
    primorial(11) === 2310
  )
}

function theoremLogIntegral(): boolean {
  // Li(x) should approximate pi(x) better than x/ln(x) for moderate x
  const x = 1000
  const piX = primeCounting(x)
  const liX = logIntegral(x)
  const xOverLnx = x / Math.log(x)
  const errLi = Math.abs(liX - piX)
  const errApprox = Math.abs(xOverLnx - piX)
  // Li(x) should be at least as good as x/ln(x) (within a small tolerance)
  return errLi <= errApprox + 5
}

function theoremSieveCorrectness(): boolean {
  // Sieve should match primality test
  const sieve = sieveOfEratosthenes(200)
  for (let i = 0; i <= 200; i++) {
    if (sieve[i] !== isPrime(i)) return false
  }
  return true
}

function theoremChebyshevPsiTheta(): boolean {
  // psi(x) >= theta(x) always
  for (const x of [10, 50, 100, 500]) {
    if (chebyshevPsi(x) < chebyshevTheta(x) - EPS) return false
  }
  return true
}

export function runAnalyticNumberTheoryTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'prime_counting_known', result: theoremPrimeCountingKnown() },
    { name: 'chebyshev_theta_monotone', result: theoremChebyshevThetaMonotone() },
    { name: 'chebyshev_psi_bound', result: theoremChebyshevPsiBound() },
    { name: 'mobius_inversion', result: theoremMobiusInversion() },
    { name: 'mobius_multiplicative', result: theoremMobiusMultiplicative() },
    { name: 'mertens_known_values', result: theoremMertensKnownValues() },
    { name: 'euler_totient_sum', result: theoremEulerTotientSum() },
    { name: 'euler_totient_for_primes', result: theoremEulerTotientForPrimes() },
    { name: 'pnt_approximation', result: theoremPNT() },
    { name: 'zeta_known_values', result: theoremZetaKnownValues() },
    { name: 'dirichlet_character_multiplicative', result: theoremDirichletCharacterMultiplicative() },
    { name: 'dirichlet_L_function', result: theoremDirichletLFunction() },
    { name: 'goldbach_small', result: theoremGoldbachSmall() },
    { name: 'twin_primes_known', result: theoremTwinPrimesKnown() },
    { name: 'primorial_known', result: theoremPrimorialKnown() },
    { name: 'log_integral', result: theoremLogIntegral() },
    { name: 'sieve_correctness', result: theoremSieveCorrectness() },
    { name: 'chebyshev_psi_ge_theta', result: theoremChebyshevPsiTheta() },
  ]
}
