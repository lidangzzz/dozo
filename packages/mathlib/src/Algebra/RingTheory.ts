/**
 * Ring Theory: Rings, ideals, quotient rings, polynomial rings.
 * Inspired by mathlib4's Algebra.Ring.*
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

export function createRingTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Ring', eSort(lvlSucc(lvlZero)))
  env.axiom('Ideal', eSort(lvlSucc(lvlZero)))
  env.axiom('QuotientRing', eSort(lvlSucc(lvlZero)))
  env.axiom('PolynomialRing', eSort(lvlSucc(lvlZero)))
  env.axiom('PrimeIdeal', eSort(lvlSucc(lvlZero)))
  env.axiom('MaximalIdeal', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Ring Interface
// ============================================================================

/**
 * A ring with operations (simplified for finite rings)
 */
export interface Ring<T> {
  zero: T
  one: T
  add: (a: T, b: T) => T
  mul: (a: T, b: T) => T
  neg: (a: T) => T
  eq: (a: T, b: T) => boolean
  elements: () => T[]
}

// ============================================================================
// Integers mod n
// ============================================================================

/**
 * Create the ring Z/nZ
 */
export function integersModN(n: number): Ring<number> {
  return {
    zero: 0,
    one: 1 % n,
    add: (a, b) => ((a % n) + (b % n)) % n,
    mul: (a, b) => ((a % n) * (b % n)) % n,
    neg: (a) => ((-a) % n + n) % n,
    eq: (a, b) => ((a - b) % n + n) % n === 0,
    elements: () => Array.from({ length: n }, (_, i) => i)
  }
}

// ============================================================================
// Ideals
// ============================================================================

/**
 * An ideal in a ring
 */
export interface Ideal<T> {
  generator?: T // For principal ideals
  contains: (r: T) => boolean
  elements: () => T[]
}

/**
 * Principal ideal (a) in Z/nZ
 */
export function principalIdeal(ring: Ring<number>, a: number): Ideal<number> {
  const n = (ring as any).elements().length
  const g = gcd(a, n)
  return {
    generator: a % n,
    contains: (r) => (r % g) === 0,
    elements: () => {
      const result: number[] = []
      for (let i = 0; i < n; i++) {
        if ((i % g) === 0) result.push(i)
      }
      return result
    }
  }
}

/**
 * GCD helper
 */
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

/**
 * Sum of ideals: I + J = {i + j : i ∈ I, j ∈ J}
 */
export function idealSum(I: Ideal<number>, J: Ideal<number>, ring: Ring<number>): Ideal<number> {
  const n = (ring as any).elements().length
  const IElts = I.elements()
  const JElts = J.elements()
  const sumElts = new Set<number>()
  for (const i of IElts) {
    for (const j of JElts) {
      sumElts.add(ring.add(i, j))
    }
  }
  // Find GCD of all elements
  let g = 0
  for (const e of sumElts) {
    g = gcd(g, e)
  }
  return principalIdeal(ring, g)
}

/**
 * Product of ideals: IJ = {Σ i_k j_k : i_k ∈ I, j_k ∈ J}
 */
export function idealProduct(I: Ideal<number>, J: Ideal<number>, ring: Ring<number>): Ideal<number> {
  const n = (ring as any).elements().length
  const IElts = I.elements()
  const JElts = J.elements()
  // For principal ideals in Z/nZ, (a)(b) = (ab mod n)
  const genI = I.generator ?? 0
  const genJ = J.generator ?? 0
  return principalIdeal(ring, ring.mul(genI, genJ))
}

/**
 * Intersection of ideals
 */
export function idealIntersection(I: Ideal<number>, J: Ideal<number>, ring: Ring<number>): Ideal<number> {
  const n = (ring as any).elements().length
  const IElts = new Set(I.elements())
  const JElts = J.elements()
  const intersection: number[] = []
  for (const j of JElts) {
    if (IElts.has(j)) intersection.push(j)
  }
  // Find GCD of intersection
  let g = 0
  for (const e of intersection) {
    g = gcd(g, e)
  }
  return principalIdeal(ring, g)
}

// ============================================================================
// Prime and Maximal Ideals
// ============================================================================

/**
 * Check if an ideal is prime: ab ∈ I ⇒ a ∈ I or b ∈ I
 * For Z/nZ: (p) is prime iff p is prime (and divides n)
 */
export function isPrimeIdeal(I: Ideal<number>, ring: Ring<number>): boolean {
  const n = (ring as any).elements().length
  const g = I.generator ?? 0
  if (g === 0) return false
  // In Z/nZ, (d) is prime iff n/d is prime
  const quotient = n / gcd(g, n)
  return isPrime(quotient)
}

/**
 * Check if an ideal is maximal: R/I is a field
 * For Z/nZ: (d) is maximal iff n/d is prime
 */
export function isMaximalIdeal(I: Ideal<number>, ring: Ring<number>): boolean {
  return isPrimeIdeal(I, ring)
}

/**
 * Check if a number is prime
 */
function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i * i <= n; i += 2) {
    if (n % i === 0) return false
  }
  return true
}

// ============================================================================
// Quotient Rings
// ============================================================================

/**
 * Create the quotient ring R/I
 */
export function quotientRing(ring: Ring<number>, I: Ideal<number>): Ring<number> {
  const n = (ring as any).elements().length
  const g = gcd(I.generator ?? 0, n)
  const quotientSize = n / g

  return {
    zero: 0,
    one: 1 % quotientSize,
    add: (a, b) => ((a % quotientSize) + (b % quotientSize)) % quotientSize,
    mul: (a, b) => ((a % quotientSize) * (b % quotientSize)) % quotientSize,
    neg: (a) => ((-a) % quotientSize + quotientSize) % quotientSize,
    eq: (a, b) => ((a - b) % quotientSize + quotientSize) % quotientSize === 0,
    elements: () => Array.from({ length: quotientSize }, (_, i) => i)
  }
}

// ============================================================================
// Polynomial Rings
// ============================================================================

/**
 * Polynomial represented as coefficients array (low to high degree)
 */
export type Polynomial = number[]

/**
 * Polynomial ring over Z/nZ
 */
export interface PolynomialRing {
  baseRing: Ring<number>
  zero: Polynomial
  one: Polynomial
  add: (p: Polynomial, q: Polynomial) => Polynomial
  mul: (p: Polynomial, q: Polynomial) => Polynomial
  neg: (p: Polynomial) => Polynomial
  eval: (p: Polynomial, x: number) => number
  degree: (p: Polynomial) => number
}

/**
 * Create a polynomial ring over Z/nZ
 */
export function polynomialRing(baseRing: Ring<number>): PolynomialRing {
  const mod = (a: number) => {
    const n = (baseRing as any).elements().length
    return ((a % n) + n) % n
  }

  const normalize = (p: Polynomial): Polynomial => {
    while (p.length > 0 && p[p.length - 1] === 0) p.pop()
    return p
  }

  return {
    baseRing,
    zero: [],
    one: [1],
    add: (p, q) => {
      const result: Polynomial = []
      const maxLen = Math.max(p.length, q.length)
      for (let i = 0; i < maxLen; i++) {
        result.push(mod((p[i] ?? 0) + (q[i] ?? 0)))
      }
      return normalize(result)
    },
    mul: (p, q) => {
      if (p.length === 0 || q.length === 0) return []
      const result: Polynomial = Array(p.length + q.length - 1).fill(0)
      for (let i = 0; i < p.length; i++) {
        for (let j = 0; j < q.length; j++) {
          result[i + j] = mod(result[i + j] + p[i] * q[j])
        }
      }
      return normalize(result)
    },
    neg: (p) => p.map(c => mod(-c)),
    eval: (p, x) => {
      let result = 0
      let xPow = 1
      for (const c of p) {
        result = mod(result + c * xPow)
        xPow = mod(xPow * x)
      }
      return result
    },
    degree: (p) => p.length - 1
  }
}

// ============================================================================
// Chinese Remainder Theorem
// ============================================================================

/**
 * Extended GCD: returns (g, x, y) such that ax + by = g = gcd(a, b)
 */
function extendedGcd(a: number, b: number): [number, number, number] {
  if (b === 0) return [a, 1, 0]
  const [g, x1, y1] = extendedGcd(b, a % b)
  return [g, y1, x1 - Math.floor(a / b) * y1]
}

/**
 * Chinese Remainder Theorem: find x ≡ a (mod m), x ≡ b (mod n)
 * Returns x mod lcm(m, n), or null if no solution
 */
export function crt(a: number, m: number, b: number, n: number): number | null {
  const [g, x, _] = extendedGcd(m, n)
  if ((b - a) % g !== 0) return null
  const lcm = (m * n) / g
  const result = (a + ((b - a) / g) * x * m) % lcm
  return ((result % lcm) + lcm) % lcm
}

// ============================================================================
// Nilradical and Jacobson Radical
// ============================================================================

/**
 * Nilradical: intersection of all prime ideals
 * For Z/nZ: nilradical = {x : x^k = 0 for some k}
 */
export function nilradical(ring: Ring<number>): Ideal<number> {
  const n = (ring as any).elements().length
  // In Z/nZ, nilradical consists of multiples of rad(n)
  let rad = 1
  let temp = n
  for (let p = 2; p * p <= temp; p++) {
    if (temp % p === 0) {
      rad *= p
      while (temp % p === 0) temp /= p
    }
  }
  if (temp > 1) rad *= temp
  return principalIdeal(ring, rad)
}

/**
 * Check if an element is nilpotent
 */
export function isNilpotent(ring: Ring<number>, a: number): boolean {
  const nil = nilradical(ring)
  return nil.contains(a)
}

// ============================================================================
// Theorems
// ============================================================================

export function runRingTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Z/6Z operations
  {
    const Z6 = integersModN(6)
    results.push({
      name: 'Z6_add',
      result: Z6.add(2, 5) === 1
    })
    results.push({
      name: 'Z6_mul',
      result: Z6.mul(2, 4) === 2
    })
  }

  // 2. Z/7Z is a field (prime)
  {
    const Z7 = integersModN(7)
    results.push({
      name: 'Z7_field_mul',
      result: Z7.mul(3, 5) === 1 // 3*5 = 15 ≡ 1 (mod 7)
    })
  }

  // 3. Principal ideal in Z/12Z
  {
    const Z12 = integersModN(12)
    const I = principalIdeal(Z12, 4) // (4) = {0, 4, 8}
    results.push({
      name: 'ideal_contains',
      result: I.contains(4) && I.contains(8) && !I.contains(2)
    })
  }

  // 4. Ideal sum
  {
    const Z12 = integersModN(12)
    const I = principalIdeal(Z12, 4) // (4) = {0, 4, 8}
    const J = principalIdeal(Z12, 6) // (6) = {0, 6}
    const sum = idealSum(I, J, Z12) // (4) + (6) = (2)
    results.push({
      name: 'ideal_sum',
      result: sum.contains(2) && sum.contains(10)
    })
  }

  // 5. Ideal product
  {
    const Z12 = integersModN(12)
    const I = principalIdeal(Z12, 4)
    const J = principalIdeal(Z12, 6)
    const prod = idealProduct(I, J, Z12) // (4)(6) = (24 mod 12) = (0)
    results.push({
      name: 'ideal_product',
      result: prod.generator === 0
    })
  }

  // 6. Quotient ring size
  {
    const Z12 = integersModN(12)
    const I = principalIdeal(Z12, 4)
    const RmodI = quotientRing(Z12, I)
    results.push({
      name: 'quotient_size',
      result: RmodI.elements().length === 3 // Z/12Z / (4) ≅ Z/3Z
    })
  }

  // 7. Prime ideal in Z/12Z
  {
    const Z12 = integersModN(12)
    const I = principalIdeal(Z12, 4) // (4), quotient is Z/3Z which is a field
    results.push({
      name: 'prime_ideal',
      result: isPrimeIdeal(I, Z12) // 12/4 = 3 is prime
    })
  }

  // 8. CRT
  {
    const x = crt(2, 3, 3, 5) // x ≡ 2 (mod 3), x ≡ 3 (mod 5)
    results.push({
      name: 'crt_solution',
      result: x !== null && x % 3 === 2 && x % 5 === 3
    })
  }

  // 9. CRT with no solution
  {
    const x = crt(0, 4, 1, 6) // gcd(4,6) = 2, 1 - 0 = 1 not divisible by 2
    results.push({
      name: 'crt_no_solution',
      result: x === null
    })
  }

  // 10. Polynomial ring
  {
    const Z5 = integersModN(5)
    const R = polynomialRing(Z5)
    const p: Polynomial = [1, 2] // 1 + 2x
    const q: Polynomial = [2, 1] // 2 + x
    const prod = R.mul(p, q) // (1 + 2x)(2 + x) = 2 + 5x + 2x² = 2 + 2x² (mod 5)
    results.push({
      name: 'poly_mul',
      result: prod[0] === 2 && prod[1] === 0 && prod[2] === 2
    })
  }

  // 11. Polynomial evaluation
  {
    const Z5 = integersModN(5)
    const R = polynomialRing(Z5)
    const p: Polynomial = [1, 2, 1] // 1 + 2x + x²
    const val = R.eval(p, 2) // 1 + 4 + 4 = 9 ≡ 4 (mod 5)
    results.push({
      name: 'poly_eval',
      result: val === 4
    })
  }

  // 12. Nilradical in Z/12Z
  {
    const Z12 = integersModN(12)
    const nil = nilradical(Z12)
    // rad(12) = rad(4*3) = 2*3 = 6, so nilradical = (6)
    results.push({
      name: 'nilradical',
      result: nil.contains(6)
    })
  }

  // 13. Nilpotent element
  {
    const Z12 = integersModN(12)
    results.push({
      name: 'nilpotent',
      result: isNilpotent(Z12, 6)
    })
  }

  // 14. Environment check
  {
    const env = createRingTheoryEnv()
    results.push({
      name: 'env_has_Ring',
      result: env.has('Ring') && env.has('Ideal') && env.has('PrimeIdeal')
    })
  }

  return results
}
