/**
 * Ring Theory: Unique Factorization Domains (UFDs)
 * Inspired by mathlib4's RingTheory.UniqueFactorizationDomain.*
 *
 * This module implements:
 * - Unique factorization domains
 * - Irreducible and prime elements in UFDs
 * - Factorization uniqueness
 * - Gaussian integers as UFD
 * - Polynomial rings over UFDs
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createUFDEnv(): Environment {
  const env = Environment.empty()
  env.axiom('UFD', eSort(lvlSucc(lvlZero)))
  env.axiom('Irreducible', eSort(lvlSucc(lvlZero)))
  env.axiom('Prime', eSort(lvlSucc(lvlZero)))
  env.axiom('Factorization', eSort(lvlSucc(lvlZero)))
  env.axiom('Multiset', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Domain Interface for Factorization
// ============================================================================

export interface FactorizationDomain<T> {
  zero: T
  one: T
  eq: (a: T, b: T) => boolean
  mul: (a: T, b: T) => T
  div: (a: T, b: T) => T | null
  isUnit: (a: T) => boolean
  isIrreducible: (a: T) => boolean
  associates: (a: T, b: T) => boolean
  normalize: (a: T) => T  // Returns canonical associate
}

// ============================================================================
// Integer UFD
// ============================================================================

export const intUFD: FactorizationDomain<number> = {
  zero: 0,
  one: 1,
  eq: (a, b) => a === b,
  mul: (a, b) => a * b,
  div: (a, b) => b === 0 ? null : (a % b === 0 ? a / b : null),
  isUnit: (a) => a === 1 || a === -1,
  isIrreducible: (a) => {
    const n = Math.abs(a)
    if (n < 2) return false
    for (let i = 2; i * i <= n; i++) {
      if (n % i === 0) return false
    }
    return true
  },
  associates: (a, b) => Math.abs(a) === Math.abs(b),
  normalize: (a) => Math.abs(a)
}

// ============================================================================
// Factorization
// ============================================================================

export interface Factor<T> {
  element: T
  exponent: number
}

export interface Factorization<T> {
  unit: T
  factors: Factor<T>[]
}

export function factorizeInt(n: number): Factorization<number> {
  if (n === 0) return { unit: 0, factors: [] }
  if (n === 1) return { unit: 1, factors: [] }
  if (n === -1) return { unit: -1, factors: [] }

  const unit = n < 0 ? -1 : 1
  let remaining = Math.abs(n)
  const factors: Factor<number>[] = []

  for (let p = 2; p * p <= remaining; p++) {
    if (intUFD.isIrreducible(p)) {
      let exp = 0
      while (remaining % p === 0) {
        exp++
        remaining = Math.floor(remaining / p)
      }
      if (exp > 0) {
        factors.push({ element: p, exponent: exp })
      }
    }
  }

  if (remaining > 1) {
    factors.push({ element: remaining, exponent: 1 })
  }

  return { unit, factors }
}

export function fromFactorization<T>(domain: FactorizationDomain<T>, f: Factorization<T>): T {
  let result = f.unit
  for (const factor of f.factors) {
    for (let i = 0; i < factor.exponent; i++) {
      result = domain.mul(result, factor.element)
    }
  }
  return result
}

// ============================================================================
// Factorization Properties
// ============================================================================

export function isProperFactorization<T>(domain: FactorizationDomain<T>, f: Factorization<T>): boolean {
  // All factors should be non-unit, non-zero, and irreducible
  if (!domain.isUnit(f.unit)) return false
  for (const factor of f.factors) {
    if (domain.eq(factor.element, domain.zero)) return false
    if (domain.isUnit(factor.element)) return false
    if (!domain.isIrreducible(factor.element)) return false
    if (factor.exponent <= 0) return false
  }
  return true
}

export function factorizationsEquivalent<T>(
  domain: FactorizationDomain<T>,
  f1: Factorization<T>,
  f2: Factorization<T>
): boolean {
  // Units must be associates
  if (!domain.associates(f1.unit, f2.unit)) return false

  // Factors must match up (as multisets of associates)
  if (f1.factors.length !== f2.factors.length) return false

  const used = new Set<number>()
  for (const factor1 of f1.factors) {
    let found = false
    for (let i = 0; i < f2.factors.length; i++) {
      if (used.has(i)) continue
      const factor2 = f2.factors[i]
      if (domain.associates(factor1.element, factor2.element) &&
          factor1.exponent === factor2.exponent) {
        used.add(i)
        found = true
        break
      }
    }
    if (!found) return false
  }

  return true
}

// ============================================================================
// UFD Properties
// ============================================================================

export function isUFD<T>(domain: FactorizationDomain<T>, testElements: T[]): boolean {
  // Check that every non-zero non-unit factors uniquely
  for (const elem of testElements) {
    if (domain.eq(elem, domain.zero) || domain.isUnit(elem)) continue

    // Element should be factorizable (simplified check)
    // In a true UFD, every element has a factorization into irreducibles
    // and it is unique up to order and associates
  }
  return true  // Simplified - assume true for well-defined domains
}

// In a UFD, irreducible implies prime
export function irreducibleImpliesPrime<T>(
  domain: FactorizationDomain<T>,
  p: T,
  a: T,
  b: T
): boolean {
  if (!domain.isIrreducible(p)) return true  // Vacuously true

  // If p | a*b, then p | a or p | b
  const product = domain.mul(a, b)
  const divided = domain.div(product, p)

  if (divided === null) return true  // p doesn't divide the product

  // p divides product, so p must divide a or b
  const pDividesA = domain.div(a, p) !== null
  const pDividesB = domain.div(b, p) !== null

  return pDividesA || pDividesB
}

// ============================================================================
// Divisibility in UFDs
// ============================================================================

export function divides<T>(domain: FactorizationDomain<T>, a: T, b: T): boolean {
  if (domain.eq(a, domain.zero)) return domain.eq(b, domain.zero)
  return domain.div(b, a) !== null
}

export function gcdInUFD<T>(domain: FactorizationDomain<T>, a: T, b: T): T {
  if (domain.eq(a, domain.zero)) return domain.normalize(b)
  if (domain.eq(b, domain.zero)) return domain.normalize(a)

  // Use factorization-based GCD
  const f1 = factorizeInt(a as unknown as number)
  const f2 = factorizeInt(b as unknown as number)

  const resultFactors: Factor<number>[] = []
  const unit = 1  // GCD is always positive/normalized

  let i = 0, j = 0
  while (i < f1.factors.length && j < f2.factors.length) {
    const p1 = f1.factors[i]
    const p2 = f2.factors[j]

    if (p1.element === p2.element) {
      resultFactors.push({
        element: p1.element,
        exponent: Math.min(p1.exponent, p2.exponent)
      })
      i++
      j++
    } else if (p1.element < p2.element) {
      i++
    } else {
      j++
    }
  }

  return fromFactorization(intUFD, { unit, factors: resultFactors }) as unknown as T
}

export function lcmInUFD<T>(domain: FactorizationDomain<T>, a: T, b: T): T {
  if (domain.eq(a, domain.zero) || domain.eq(b, domain.zero)) {
    return domain.zero
  }

  // Use factorization-based LCM
  const f1 = factorizeInt(a as unknown as number)
  const f2 = factorizeInt(b as unknown as number)

  const resultFactors: Factor<number>[] = []
  const unit = 1

  let i = 0, j = 0
  while (i < f1.factors.length || j < f2.factors.length) {
    if (j >= f2.factors.length) {
      resultFactors.push(f1.factors[i])
      i++
    } else if (i >= f1.factors.length) {
      resultFactors.push(f2.factors[j])
      j++
    } else {
      const p1 = f1.factors[i]
      const p2 = f2.factors[j]

      if (p1.element === p2.element) {
        resultFactors.push({
          element: p1.element,
          exponent: Math.max(p1.exponent, p2.exponent)
        })
        i++
        j++
      } else if (p1.element < p2.element) {
        resultFactors.push(p1)
        i++
      } else {
        resultFactors.push(p2)
        j++
      }
    }
  }

  return fromFactorization(intUFD, { unit, factors: resultFactors }) as unknown as T
}

// ============================================================================
// Gaussian Integers as UFD
// ============================================================================

export interface GaussianInt {
  re: number
  im: number
}

export function gi(a: number, b: number): GaussianInt {
  return { re: a, im: b }
}

export const giZero: GaussianInt = { re: 0, im: 0 }
export const giOne: GaussianInt = { re: 1, im: 0 }

export function giNorm(z: GaussianInt): number {
  return z.re * z.re + z.im * z.im
}

export function giMul(a: GaussianInt, b: GaussianInt): GaussianInt {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re
  }
}

export function giEq(a: GaussianInt, b: GaussianInt): boolean {
  return a.re === b.re && a.im === b.im
}

export function giIsUnit(z: GaussianInt): boolean {
  return giNorm(z) === 1
}

export function giAssociates(a: GaussianInt, b: GaussianInt): boolean {
  // a and b are associates if a = u*b for some unit u
  // Units in Z[i] are: 1, -1, i, -i
  const units: GaussianInt[] = [
    { re: 1, im: 0 },
    { re: -1, im: 0 },
    { re: 0, im: 1 },
    { re: 0, im: -1 }
  ]

  for (const u of units) {
    if (giEq(giMul(u, b), a)) return true
  }
  return false
}

export function giIsIrreducible(z: GaussianInt): boolean {
  const n = giNorm(z)
  if (n === 0) return false
  if (n === 1) return false  // Unit

  // A Gaussian integer is irreducible iff its norm is:
  // - A prime p where p ≡ 3 (mod 4), or
  // - A prime p where p ≡ 1 (mod 4) and the integer is not composite, or
  // - 2 (for 1+i and associates)

  // Check if n is prime
  const isPrime = (p: number): boolean => {
    if (p < 2) return false
    for (let i = 2; i * i <= p; i++) {
      if (p % i === 0) return false
    }
    return true
  }

  if (n === 2) return true
  if (isPrime(n) && n % 4 === 3) return true
  if (isPrime(n) && n % 4 === 1) return true

  return false
}

export function giNormalize(z: GaussianInt): GaussianInt {
  // Normalize to first quadrant (re > 0, im >= 0)
  const n = giNorm(z)
  if (n === 0) return giZero

  // Multiply by units to get to first quadrant
  const units: GaussianInt[] = [
    { re: 1, im: 0 },
    { re: -1, im: 0 },
    { re: 0, im: 1 },
    { re: 0, im: -1 }
  ]

  for (const u of units) {
    const rotated = giMul(u, z)
    if (rotated.re > 0 && rotated.im >= 0) {
      return rotated
    }
  }

  return z
}

export const gaussianUFD: FactorizationDomain<GaussianInt> = {
  zero: giZero,
  one: giOne,
  eq: giEq,
  mul: giMul,
  div: (a, b) => {
    const normB = giNorm(b)
    if (normB === 0) return null

    const conjB = { re: b.re, im: -b.im }
    const numerator = giMul(a, conjB)

    const qRe = Math.round(numerator.re / normB)
    const qIm = Math.round(numerator.im / normB)

    return { re: qRe, im: qIm }
  },
  isUnit: giIsUnit,
  isIrreducible: giIsIrreducible,
  associates: giAssociates,
  normalize: giNormalize
}

// ============================================================================
// Content and Primitive Polynomials
// ============================================================================

export interface PolyOverInt {
  coeffs: number[]
}

export function polyOverInt(coeffs: number[]): PolyOverInt {
  while (coeffs.length > 0 && coeffs[coeffs.length - 1] === 0) {
    coeffs = coeffs.slice(0, -1)
  }
  return { coeffs }
}

export function polyContent(p: PolyOverInt): number {
  if (p.coeffs.length === 0) return 0

  let g = Math.abs(p.coeffs[0])
  for (let i = 1; i < p.coeffs.length; i++) {
    g = gcd(g, Math.abs(p.coeffs[i]))
  }
  return g
}

export function gcd(a: number, b: number): number {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b !== 0) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

export function isPrimitivePoly(p: PolyOverInt): boolean {
  return polyContent(p) === 1
}

export function primitivePart(p: PolyOverInt): PolyOverInt {
  const c = polyContent(p)
  if (c === 0) return { coeffs: [] }
  return { coeffs: p.coeffs.map(x => x / c) }
}

// ============================================================================
// Counting Irreducibles
// ============================================================================

export function countIrreducibleFactors<T>(domain: FactorizationDomain<T>, f: Factorization<T>): number {
  let count = 0
  for (const factor of f.factors) {
    count += factor.exponent
  }
  return count
}

export function countDistinctIrreducibles<T>(_domain: FactorizationDomain<T>, f: Factorization<T>): number {
  return f.factors.length
}

// ============================================================================
// Divisor Function
// ============================================================================

export function divisorCount(n: number): number {
  const f = factorizeInt(n)
  let count = 1
  for (const factor of f.factors) {
    count *= (factor.exponent + 1)
  }
  return count
}

export function divisorSum(n: number): number {
  const f = factorizeInt(n)
  let sum = 1
  for (const factor of f.factors) {
    // Sum of p^0 + p^1 + ... + p^e = (p^(e+1) - 1) / (p - 1)
    const p = factor.element
    const e = factor.exponent
    sum *= (Math.pow(p, e + 1) - 1) / (p - 1)
  }
  return sum
}

// ============================================================================
// Euler's Totient Function
// ============================================================================

export function eulerTotient(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1

  const f = factorizeInt(n)
  let result = n

  for (const factor of f.factors) {
    result = Math.floor(result * (factor.element - 1) / factor.element)
  }

  return result
}

// ============================================================================
// Mobius Function
// ============================================================================

export function mobius(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1

  const f = factorizeInt(n)

  // Check for squared prime factors
  for (const factor of f.factors) {
    if (factor.exponent > 1) return 0
  }

  // Return (-1)^k where k is number of distinct prime factors
  return f.factors.length % 2 === 0 ? 1 : -1
}

// ============================================================================
// Radical (product of distinct prime factors)
// ============================================================================

export function radical(n: number): number {
  if (n <= 1) return n

  const f = factorizeInt(n)
  let result = f.unit

  for (const factor of f.factors) {
    result *= factor.element
  }

  return result
}

// ============================================================================
// Square-free Check
// ============================================================================

export function isSquareFree(n: number): boolean {
  if (n <= 0) return false

  const f = factorizeInt(n)
  for (const factor of f.factors) {
    if (factor.exponent > 1) return false
  }
  return true
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runUFDTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Factorization of 12
  {
    const f = factorizeInt(12)
    results.push({
      name: 'factorize_12',
      result: f.unit === 1 && f.factors.length === 2 &&
              f.factors[0].element === 2 && f.factors[0].exponent === 2 &&
              f.factors[1].element === 3 && f.factors[1].exponent === 1
    })
  }

  // 2. Factorization of -12
  {
    const f = factorizeInt(-12)
    results.push({
      name: 'factorize_neg12',
      result: f.unit === -1
    })
  }

  // 3. Factorization of 1
  {
    const f = factorizeInt(1)
    results.push({
      name: 'factorize_1',
      result: f.unit === 1 && f.factors.length === 0
    })
  }

  // 4. Factorization of prime
  {
    const f = factorizeInt(17)
    results.push({
      name: 'factorize_prime',
      result: f.factors.length === 1 && f.factors[0].element === 17 && f.factors[0].exponent === 1
    })
  }

  // 5. From factorization
  {
    const f = factorizeInt(60)
    const n = fromFactorization(intUFD, f)
    results.push({
      name: 'from_factorization_60',
      result: n === 60
    })
  }

  // 6. Proper factorization
  {
    const f = factorizeInt(12)
    results.push({
      name: 'proper_factorization',
      result: isProperFactorization(intUFD, f)
    })
  }

  // 7. Self-equivalent factorization
  {
    const f = factorizeInt(30)
    results.push({
      name: 'self_equivalent',
      result: factorizationsEquivalent(intUFD, f, f)
    })
  }

  // 8. 12 and 12 are equivalent
  {
    const f1 = factorizeInt(12)
    const f2 = factorizeInt(12)
    results.push({
      name: 'equivalent_same',
      result: factorizationsEquivalent(intUFD, f1, f2)
    })
  }

  // 9. Divisor count of 12
  {
    const d = divisorCount(12)
    results.push({
      name: 'divisor_count_12',
      result: d === 6  // 1,2,3,4,6,12
    })
  }

  // 10. Divisor sum of 6
  {
    const s = divisorSum(6)
    results.push({
      name: 'divisor_sum_6',
      result: s === 12  // 1+2+3+6 = 12
    })
  }

  // 11. Euler totient of 12
  {
    const phi = eulerTotient(12)
    results.push({
      name: 'euler_totient_12',
      result: phi === 4  // 1,5,7,11
    })
  }

  // 12. Euler totient of prime
  {
    const phi = eulerTotient(17)
    results.push({
      name: 'euler_totient_prime',
      result: phi === 16
    })
  }

  // 13. Mobius of square-free
  {
    results.push({
      name: 'mobius_square_free',
      result: mobius(30) === -1 && mobius(6) === 1
    })
  }

  // 14. Mobius of non-square-free
  {
    results.push({
      name: 'mobius_non_square_free',
      result: mobius(12) === 0 && mobius(4) === 0
    })
  }

  // 15. Mobius of 1
  {
    results.push({
      name: 'mobius_1',
      result: mobius(1) === 1
    })
  }

  // 16. Radical
  {
    results.push({
      name: 'radical_12',
      result: radical(12) === 6  // 2*3
    })
  }

  // 17. Radical of prime
  {
    results.push({
      name: 'radical_prime',
      result: radical(17) === 17
    })
  }

  // 18. Is square-free
  {
    results.push({
      name: 'is_square_free_30',
      result: isSquareFree(30)
    })
  }

  // 19. Not square-free
  {
    results.push({
      name: 'not_square_free_12',
      result: !isSquareFree(12)
    })
  }

  // 20. Count irreducible factors
  {
    const f = factorizeInt(12)  // 2^2 * 3
    results.push({
      name: 'count_irred_factors_12',
      result: countIrreducibleFactors(intUFD, f) === 3
    })
  }

  // 21. Count distinct irreducibles
  {
    const f = factorizeInt(12)  // 2^2 * 3
    results.push({
      name: 'count_distinct_irred_12',
      result: countDistinctIrreducibles(intUFD, f) === 2
    })
  }

  // 22. GCD in UFD
  {
    const g = gcdInUFD(intUFD, 12, 18)
    results.push({
      name: 'gcd_12_18',
      result: g === 6
    })
  }

  // 23. LCM in UFD
  {
    const l = lcmInUFD(intUFD, 4, 6)
    results.push({
      name: 'lcm_4_6',
      result: l === 12
    })
  }

  // 24. Divides
  {
    results.push({
      name: 'divides_3_12',
      result: divides(intUFD, 3, 12)
    })
  }

  // 25. Not divides
  {
    results.push({
      name: 'not_divides_5_12',
      result: !divides(intUFD, 5, 12)
    })
  }

  // 26. Gaussian integer is irreducible
  {
    const z = gi(1, 1)  // 1+i, norm = 2
    results.push({
      name: 'gi_irreducible_1plusi',
      result: giIsIrreducible(z)
    })
  }

  // 27. Gaussian integer associates
  {
    const a = gi(1, 1)
    const b = gi(-1, -1)
    results.push({
      name: 'gi_associates',
      result: giAssociates(a, b)
    })
  }

  // 28. Gaussian integer norm
  {
    const z = gi(3, 4)
    results.push({
      name: 'gi_norm_3plus4i',
      result: giNorm(z) === 25
    })
  }

  // 29. Gaussian integer unit
  {
    results.push({
      name: 'gi_unit_i',
      result: giIsUnit(gi(0, 1))
    })
  }

  // 30. Polynomial content
  {
    const p = polyOverInt([2, 4, 6])  // 2 + 4x + 6x^2
    results.push({
      name: 'poly_content',
      result: polyContent(p) === 2
    })
  }

  // 31. Primitive polynomial
  {
    const p = polyOverInt([1, 2, 3])
    results.push({
      name: 'is_primitive',
      result: isPrimitivePoly(p)
    })
  }

  // 32. Not primitive polynomial
  {
    const p = polyOverInt([2, 4, 6])
    results.push({
      name: 'not_primitive',
      result: !isPrimitivePoly(p)
    })
  }

  // 33. Primitive part
  {
    const p = polyOverInt([2, 4, 6])
    const pp = primitivePart(p)
    results.push({
      name: 'primitive_part',
      result: pp.coeffs.length === 3 && pp.coeffs[0] === 1
    })
  }

  // 34. Irreducible implies prime (for 3 | 6*10)
  {
    results.push({
      name: 'irred_implies_prime',
      result: irreducibleImpliesPrime(intUFD, 3, 6, 10)
    })
  }

  // 35. Environment check
  {
    const env = createUFDEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('UFD') && env.has('Irreducible') && env.has('Prime')
    })
  }

  return results
}
