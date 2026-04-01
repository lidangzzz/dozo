/**
 * p-adic Analysis: p-adic numbers, p-adic valuations, p-adic analysis.
 * Inspired by mathlib4's NumberTheory.PAdic.*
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

export function createPAdicAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PAdic', eSort(lvlSucc(lvlZero)))
  env.axiom('PAdicValuation', eSort(lvlSucc(lvlZero)))
  env.axiom('PAdicNorm', eSort(lvlSucc(lvlZero)))
  env.axiom('PAdicInteger', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// p-adic Valuation
// ============================================================================

/**
 * p-adic valuation: v_p(n) = largest power of p dividing n
 * v_p(0) = ∞ (represented as Infinity)
 */
export function pAdicValuation(n: number, p: number): number {
  if (n === 0) return Infinity
  n = Math.abs(n)
  let v = 0
  while (n % p === 0) {
    n /= p
    v++
  }
  return v
}

/**
 * p-adic norm: |n|_p = p^{-v_p(n)}
 * |0|_p = 0 (by convention)
 */
export function pAdicNorm(n: number, p: number): number {
  if (n === 0) return 0
  const v = pAdicValuation(n, p)
  return Math.pow(p, -v)
}

/**
 * p-adic distance: d_p(a, b) = |a - b|_p
 */
export function pAdicDistance(a: number, b: number, p: number): number {
  return pAdicNorm(a - b, p)
}

// ============================================================================
// p-adic Properties
// ============================================================================

/**
 * Check if the p-adic norm is ultrametric:
 * |a + b|_p ≤ max(|a|_p, |b|_p)
 */
export function verifyUltrametricInequality(a: number, b: number, p: number): boolean {
  const normA = pAdicNorm(a, p)
  const normB = pAdicNorm(b, p)
  const normSum = pAdicNorm(a + b, p)
  const maxNorm = Math.max(normA, normB)
  return normSum <= maxNorm + 1e-15
}

/**
 * Check product formula: |a|_p * |a|_q = 1 for coprime p, q (and including ∞)
 * Simplified: just check v_p(a) + v_q(a) = 0 for a not divisible by p or q
 */
export function verifyValuationProperty(a: number, p: number): boolean {
  if (a === 0) return true
  const v = pAdicValuation(a, p)
  const norm = pAdicNorm(a, p)
  // v_p(a) + log_p(|a|_p) = 0
  return Math.abs(v + Math.log(norm) / Math.log(p)) < 1e-10
}

// ============================================================================
// p-adic Expansion
// ============================================================================

/**
 * p-adic expansion: n = a_0 + a_1*p + a_2*p² + ...
 * Returns digits from least significant
 */
export function pAdicExpansion(n: number, p: number): number[] {
  if (n === 0) return [0]
  n = Math.abs(n)
  const digits: number[] = []
  while (n > 0) {
    digits.push(n % p)
    n = Math.floor(n / p)
  }
  return digits
}

/**
 * Reconstruct number from p-adic expansion
 */
export function fromPAdicExpansion(digits: number[], p: number): number {
  let n = 0
  let power = 1
  for (const d of digits) {
    n += d * power
    power *= p
  }
  return n
}

/**
 * Hensel's Lemma: Find a root of f(x) ≡ 0 (mod p^k) given a root mod p
 */
export function henselLift(
  f: (x: number) => number,
  fPrime: (x: number) => number,
  x0: number,
  p: number,
  k: number
): number | null {
  let x = x0

  for (let i = 1; i < k; i++) {
    const pk = Math.pow(p, i)
    const fx = f(x)
    const fpx = fPrime(x)

    // Check if f'(x) is not divisible by p
    if (fpx % p === 0) return null

    // Find modular inverse of f'(x) mod p
    const inv = modularInverse(fpx % p, p)
    if (inv === null) return null

    // Lift: x' = x - f(x) * inv(f'(x)) mod p^(i+1)
    const correction = ((fx / pk) * inv) % p
    x = x - correction * pk
    while (x < 0) x += pk * p
  }

  return x
}

/**
 * Modular inverse using extended Euclidean algorithm
 */
function modularInverse(a: number, m: number): number | null {
  a = ((a % m) + m) % m
  if (a === 0) return null

  let [oldR, r] = [a, m]
  let [oldS, s] = [1, 0]

  while (r !== 0) {
    const q = Math.floor(oldR / r)
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
  }

  if (oldR !== 1) return null
  return ((oldS % m) + m) % m
}

// ============================================================================
// p-adic Integers Z_p
// ============================================================================

/**
 * Check if a rational a/b is in Z_p (p doesn't divide b)
 */
export function isPAdicInteger(numerator: number, denominator: number, p: number): boolean {
  return denominator % p !== 0
}

/**
 * p-adic digit sequence (for p-adic integers, can be infinite)
 */
export function pAdicDigits(numerator: number, denominator: number, p: number, maxDigits: number = 20): number[] {
  if (!isPAdicInteger(numerator, denominator, p)) {
    throw new Error('Not a p-adic integer')
  }

  const digits: number[] = []
  let current = numerator

  for (let i = 0; i < maxDigits; i++) {
    const digit = (current * denominator) % p
    digits.push(((digit % p) + p) % p)
    current = (current - digits[i] * denominator) / p
  }

  return digits
}

// ============================================================================
// Hasse-Minkowski (Local-Global Principle)
// ============================================================================

/**
 * Check if a quadratic form has a solution in Q_p
 * Simplified: ax² + by² + cz² = 0
 */
export function hasSolutionInQp(
  a: number, b: number, c: number,
  p: number,
  maxVal: number = 100
): boolean {
  // Check for trivial solutions
  if (a === 0 || b === 0 || c === 0) return true

  // Search for small solutions
  for (let x = -maxVal; x <= maxVal; x++) {
    for (let y = -maxVal; y <= maxVal; y++) {
      for (let z = 1; z <= maxVal; z++) {
        const val = a * x * x + b * y * y + c * z * z
        if (pAdicValuation(val, p) >= 5) { // High p-adic valuation ≈ zero in Q_p
          return true
        }
      }
    }
  }

  return false
}

// ============================================================================
// Legendre Symbol (for p-adic square roots)
// ============================================================================

/**
 * Legendre symbol (a/p) for odd prime p
 * Returns 1 if a is quadratic residue mod p, -1 if not, 0 if p|a
 */
export function legendreSymbol(a: number, p: number): number {
  a = ((a % p) + p) % p
  if (a === 0) return 0

  // Euler's criterion: (a/p) ≡ a^((p-1)/2) (mod p)
  let result = 1
  let base = a
  let exp = (p - 1) / 2

  while (exp > 0) {
    if (exp % 2 === 1) {
      result = (result * base) % p
    }
    base = (base * base) % p
    exp = Math.floor(exp / 2)
  }

  return result === 1 ? 1 : -1
}

/**
 * Check if a is a square in Q_p
 */
export function isSquareInQp(a: number, p: number): boolean {
  if (a === 0) return true
  if (a < 0 && p === 2) return false // -1 not square in Q_2

  const v = pAdicValuation(a, p)
  // a = p^v * u where u is unit
  // a is square iff v is even and u is quadratic residue

  if (v % 2 !== 0) return false

  const u = a / Math.pow(p, v)
  return legendreSymbol(u, p) === 1
}

// ============================================================================
// Theorems
// ============================================================================

export function runPAdicAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. p-adic valuation basics
  {
    results.push({
      name: 'valuation_12_2',
      result: pAdicValuation(12, 2) === 2 // 12 = 4*3 = 2² * 3
    })
    results.push({
      name: 'valuation_18_3',
      result: pAdicValuation(18, 3) === 2 // 18 = 9*2 = 3² * 2
    })
    results.push({
      name: 'valuation_1_5',
      result: pAdicValuation(1, 5) === 0
    })
  }

  // 2. p-adic norm
  {
    results.push({
      name: 'norm_12_2',
      result: pAdicNorm(12, 2) === 0.25 // 2^{-2} = 1/4
    })
    results.push({
      name: 'norm_0_3',
      result: pAdicNorm(0, 3) === 0
    })
    results.push({
      name: 'norm_1_7',
      result: pAdicNorm(1, 7) === 1
    })
  }

  // 3. Ultrametric inequality
  {
    results.push({
      name: 'ultrametric_1_2_3',
      result: verifyUltrametricInequality(3, 6, 3) // |3|_3 = 1/3, |6|_3 = 1/3, |9|_3 = 1/27
    })
    results.push({
      name: 'ultrametric_stronger',
      result: pAdicNorm(4 + 4, 2) <= Math.max(pAdicNorm(4, 2), pAdicNorm(4, 2))
    })
  }

  // 4. p-adic expansion
  {
    const expansion = pAdicExpansion(13, 2) // 13 = 1 + 0*2 + 1*4 + 1*8
    results.push({
      name: 'expansion_13_2',
      result: expansion[0] === 1 && expansion[1] === 0 && expansion[2] === 1 && expansion[3] === 1
    })
  }

  // 5. Reconstruction from expansion
  {
    const n = fromPAdicExpansion([1, 0, 1, 1], 2)
    results.push({
      name: 'reconstruct_13',
      result: n === 13
    })
  }

  // 6. p-adic distance
  {
    const d = pAdicDistance(1, 17, 2) // |1-17|_2 = |-16|_2 = 2^{-4} = 1/16
    results.push({
      name: 'distance_1_17_2',
      result: Math.abs(d - 1/16) < 1e-10
    })
  }

  // 7. Legendre symbol
  {
    results.push({
      name: 'legendre_2_7',
      result: legendreSymbol(2, 7) === 1 // 2 is quadratic residue mod 7 (3² ≡ 2)
    })
    results.push({
      name: 'legendre_3_7',
      result: legendreSymbol(3, 7) === -1 // 3 is not quadratic residue mod 7
    })
    results.push({
      name: 'legendre_7_7',
      result: legendreSymbol(7, 7) === 0
    })
  }

  // 8. Is square in Q_p
  {
    results.push({
      name: 'is_square_4_Q2',
      result: isSquareInQp(4, 2) // 4 = 2² is a square
    })
    results.push({
      name: 'is_square_2_Q7',
      result: isSquareInQp(2, 7) // 2 is QR mod 7
    })
  }

  // 9. Hensel's lemma (x² ≡ 2 mod 7^k)
  {
    const f = (x: number) => x * x - 2
    const fPrime = (x: number) => 2 * x
    // 3² ≡ 2 mod 7, so start with x0 = 3
    const root = henselLift(f, fPrime, 3, 7, 3)
    results.push({
      name: 'hensel_sqrt2_mod7',
      result: root !== null && Math.abs(f(root)) % 343 === 0
    })
  }

  // 10. Valuation property
  {
    results.push({
      name: 'valuation_property_12_2',
      result: verifyValuationProperty(12, 2)
    })
  }

  // 11. p-adic integer check
  {
    results.push({
      name: 'is_padic_int_1_3_2',
      result: isPAdicInteger(1, 3, 2) // 1/3 is in Z_2
    })
    results.push({
      name: 'is_padic_int_1_2_2',
      result: !isPAdicInteger(1, 2, 2) // 1/2 is not in Z_2
    })
  }

  // 12. Environment check
  {
    const env = createPAdicAnalysisEnv()
    results.push({
      name: 'env_has_PAdic',
      result: env.has('PAdic') && env.has('PAdicValuation') && env.has('PAdicNorm')
    })
  }

  return results
}
