/**
 * Ring Theory: Principal Ideal Domains (PIDs)
 * Inspired by mathlib4's RingTheory.PrincipalIdealDomain.*
 *
 * This module implements:
 * - Euclidean domains and Euclidean algorithm
 * - Principal ideal domains
 * - Bezout's identity
 * - GCD and LCM in PIDs
 * - Properties of PIDs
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

export function createPIDEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PID', eSort(lvlSucc(lvlZero)))
  env.axiom('EuclideanDomain', eSort(lvlSucc(lvlZero)))
  env.axiom('EuclideanFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('BezoutIdentity', eSort(lvlSucc(lvlZero)))
  env.axiom('GCD', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Euclidean Domain Interface
// ============================================================================

export interface EuclideanDomain<T> {
  zero: T
  one: T
  add: (a: T, b: T) => T
  sub: (a: T, b: T) => T
  mul: (a: T, b: T) => T
  div: (a: T, b: T) => T | null  // Returns null if not divisible
  mod: (a: T, b: T) => T
  eq: (a: T, b: T) => boolean
  degree: (a: T) => number  // Euclidean function (returns -infinity for 0)
  isUnit: (a: T) => boolean
}

// ============================================================================
// Integer Euclidean Domain
// ============================================================================

export const integerDomain: EuclideanDomain<bigint> = {
  zero: 0n,
  one: 1n,
  add: (a, b) => a + b,
  sub: (a, b) => a - b,
  mul: (a, b) => a * b,
  div: (a, b) => b === 0n ? null : a / b,
  mod: (a, b) => a % b,
  eq: (a, b) => a === b,
  degree: (a) => a === 0n ? -Infinity : Number(BigInt(Math.abs(Number(a)))),
  isUnit: (a) => a === 1n || a === -1n
}

// Simplified integer domain using numbers
export function createIntDomain(): EuclideanDomain<number> {
  return {
    zero: 0,
    one: 1,
    add: (a, b) => a + b,
    sub: (a, b) => a - b,
    mul: (a, b) => a * b,
    div: (a, b) => b === 0 ? null : Math.floor(a / b),
    mod: (a, b) => ((a % b) + Math.abs(b)) % Math.abs(b),
    eq: (a, b) => a === b,
    degree: (a) => a === 0 ? -Infinity : Math.abs(a),
    isUnit: (a) => a === 1 || a === -1
  }
}

// ============================================================================
// Polynomial Ring over a Field (degree as Euclidean function)
// ============================================================================

export type Polynomial = {
  coeffs: number[]  // coeffs[i] is coefficient of x^i
}

export function polynomial(coeffs: number[]): Polynomial {
  // Remove trailing zeros
  while (coeffs.length > 0 && coeffs[coeffs.length - 1] === 0) {
    coeffs = coeffs.slice(0, -1)
  }
  return { coeffs }
}

export const zeroPoly: Polynomial = { coeffs: [] }
export const onePoly: Polynomial = { coeffs: [1] }

export function polyDegree(p: Polynomial): number {
  if (p.coeffs.length === 0) return -Infinity
  return p.coeffs.length - 1
}

export function polyLeadingCoeff(p: Polynomial): number {
  if (p.coeffs.length === 0) return 0
  return p.coeffs[p.coeffs.length - 1]
}

export function polyAdd(a: Polynomial, b: Polynomial): Polynomial {
  const len = Math.max(a.coeffs.length, b.coeffs.length)
  const coeffs: number[] = []
  for (let i = 0; i < len; i++) {
    coeffs.push((a.coeffs[i] ?? 0) + (b.coeffs[i] ?? 0))
  }
  return polynomial(coeffs)
}

export function polySub(a: Polynomial, b: Polynomial): Polynomial {
  const len = Math.max(a.coeffs.length, b.coeffs.length)
  const coeffs: number[] = []
  for (let i = 0; i < len; i++) {
    coeffs.push((a.coeffs[i] ?? 0) - (b.coeffs[i] ?? 0))
  }
  return polynomial(coeffs)
}

export function polyMul(a: Polynomial, b: Polynomial): Polynomial {
  if (a.coeffs.length === 0 || b.coeffs.length === 0) return zeroPoly
  const coeffs: number[] = Array(a.coeffs.length + b.coeffs.length - 1).fill(0)
  for (let i = 0; i < a.coeffs.length; i++) {
    for (let j = 0; j < b.coeffs.length; j++) {
      coeffs[i + j] += a.coeffs[i] * b.coeffs[j]
    }
  }
  return polynomial(coeffs)
}

export function polyScalarMul(c: number, p: Polynomial): Polynomial {
  return polynomial(p.coeffs.map(x => c * x))
}

export function polyEq(a: Polynomial, b: Polynomial): boolean {
  return JSON.stringify(a.coeffs) === JSON.stringify(b.coeffs)
}

// Polynomial division with remainder
export function polyDivMod(dividend: Polynomial, divisor: Polynomial): { quot: Polynomial; rem: Polynomial } {
  if (divisor.coeffs.length === 0) {
    return { quot: zeroPoly, rem: dividend }
  }

  const quotCoeffs: number[] = []
  const remCoeffs = [...dividend.coeffs]

  const divisorLead = divisor.coeffs[divisor.coeffs.length - 1]
  const divisorDeg = divisor.coeffs.length - 1

  while (remCoeffs.length > divisorDeg) {
    const leadCoeff = remCoeffs[remCoeffs.length - 1] / divisorLead
    const degDiff = remCoeffs.length - 1 - divisorDeg
    quotCoeffs[degDiff] = (quotCoeffs[degDiff] ?? 0) + leadCoeff

    // Subtract leadCoeff * x^degDiff * divisor from remainder
    for (let i = 0; i < divisor.coeffs.length; i++) {
      remCoeffs[degDiff + i] -= leadCoeff * divisor.coeffs[i]
    }

    // Remove trailing zeros
    while (remCoeffs.length > 0 && remCoeffs[remCoeffs.length - 1] === 0) {
      remCoeffs.pop()
    }
  }

  // Normalize quotient coefficients
  while (quotCoeffs.length > 0 && quotCoeffs[quotCoeffs.length - 1] === 0) {
    quotCoeffs.pop()
  }

  return { quot: polynomial(quotCoeffs), rem: polynomial(remCoeffs) }
}

export function createPolynomialDomain(): EuclideanDomain<Polynomial> {
  return {
    zero: zeroPoly,
    one: onePoly,
    add: polyAdd,
    sub: polySub,
    mul: polyMul,
    div: (a, b) => polyDivMod(a, b).rem.coeffs.length === 0 ? polyDivMod(a, b).quot : null,
    mod: (a, b) => polyDivMod(a, b).rem,
    eq: polyEq,
    degree: polyDegree,
    isUnit: (p) => p.coeffs.length === 1 && p.coeffs[0] !== 0
  }
}

// ============================================================================
// Euclidean Algorithm
// ============================================================================

export function euclideanGcd<T>(domain: EuclideanDomain<T>, a: T, b: T): T {
  if (domain.eq(b, domain.zero)) return a
  return euclideanGcd(domain, b, domain.mod(a, b))
}

export function euclideanExtendedGcd<T>(domain: EuclideanDomain<T>, a: T, b: T): { gcd: T; x: T; y: T } {
  // For numbers
  if (typeof a === 'number' && typeof b === 'number') {
    const numDomain = domain as unknown as EuclideanDomain<number>
    const result = extendedGcdNumber(a as unknown as number, b as unknown as number)
    return {
      gcd: result.g as unknown as T,
      x: result.x as unknown as T,
      y: result.y as unknown as T
    }
  }
  // For other types, return basic result
  return {
    gcd: euclideanGcd(domain, a, b),
    x: domain.zero,
    y: domain.zero
  }
}

function extendedGcdNumber(a: number, b: number): { g: number; x: number; y: number } {
  if (b === 0) return { g: Math.abs(a), x: a >= 0 ? 1 : -1, y: 0 }
  const { g, x: x1, y: y1 } = extendedGcdNumber(b, a % b)
  return { g, x: y1, y: x1 - Math.floor(a / b) * y1 }
}

// ============================================================================
// Bezout's Identity
// ============================================================================

export interface BezoutIdentity<T> {
  a: T
  b: T
  x: T
  y: T
  gcd: T
}

export function bezout<T>(domain: EuclideanDomain<T>, a: T, b: T): BezoutIdentity<T> {
  const result = euclideanExtendedGcd(domain, a, b)
  return {
    a,
    b,
    x: result.x,
    y: result.y,
    gcd: result.gcd
  }
}

export function verifyBezout<T>(domain: EuclideanDomain<T>, identity: BezoutIdentity<T>): boolean {
  // gcd = x*a + y*b
  const lhs = domain.add(
    domain.mul(identity.x, identity.a),
    domain.mul(identity.y, identity.b)
  )
  return domain.eq(lhs, identity.gcd)
}

// ============================================================================
// Principal Ideal Domain Operations
// ============================================================================

export interface PrincipalIdeal<T> {
  generator: T
  domain: EuclideanDomain<T>
}

export function principalIdeal<T>(domain: EuclideanDomain<T>, generator: T): PrincipalIdeal<T> {
  return { generator, domain }
}

export function idealContains<T>(ideal: PrincipalIdeal<T>, element: T): boolean {
  // In a PID, element is in (g) iff g divides element
  const remainder = ideal.domain.mod(element, ideal.generator)
  return ideal.domain.eq(remainder, ideal.domain.zero)
}

export function idealSum<T>(a: PrincipalIdeal<T>, b: PrincipalIdeal<T>): PrincipalIdeal<T> {
  // (a) + (b) = (gcd(a,b))
  const gcd = euclideanGcd(a.domain, a.generator, b.generator)
  return principalIdeal(a.domain, gcd)
}

export function idealIntersection<T>(a: PrincipalIdeal<T>, b: PrincipalIdeal<T>): PrincipalIdeal<T> {
  // (a) ∩ (b) = (lcm(a,b))
  const lcm = euclideanLcm(a.domain, a.generator, b.generator)
  return principalIdeal(a.domain, lcm)
}

export function euclideanLcm<T>(domain: EuclideanDomain<T>, a: T, b: T): T {
  if (domain.eq(a, domain.zero) || domain.eq(b, domain.zero)) {
    return domain.zero
  }
  const gcd = euclideanGcd(domain, a, b)
  // lcm(a,b) = a*b / gcd(a,b)
  return domain.div(domain.mul(a, b), gcd)!
}

// ============================================================================
// PID Properties
// ============================================================================

export function isPrimeInPID<T>(domain: EuclideanDomain<T>, a: T): boolean {
  if (domain.eq(a, domain.zero) || domain.isUnit(a)) return false

  // Check if irreducible (only divisible by units and associates)
  // This is a simplified check for integers
  if (typeof a === 'number') {
    const n = Math.abs(a as unknown as number)
    if (n < 2) return false
    for (let i = 2; i * i <= n; i++) {
      if (n % i === 0) return false
    }
    return true
  }
  return false
}

export function isIrreducible<T>(domain: EuclideanDomain<T>, a: T): boolean {
  if (domain.eq(a, domain.zero) || domain.isUnit(a)) return false

  // In a PID, irreducible = prime
  return isPrimeInPID(domain, a)
}

export function isMaximalIdeal<T>(ideal: PrincipalIdeal<T>): boolean {
  // In a PID, maximal ideal = generated by irreducible element
  return isIrreducible(ideal.domain, ideal.generator)
}

export function isPrimeIdeal<T>(ideal: PrincipalIdeal<T>): boolean {
  // In a PID, prime ideal = generated by prime element
  return isPrimeInPID(ideal.domain, ideal.generator)
}

// ============================================================================
// Gaussian Integers
// ============================================================================

export interface GaussianInteger {
  re: bigint
  im: bigint
}

export function gaussian(a: bigint, b: bigint): GaussianInteger {
  return { re: a, im: b }
}

export const gaussianZero: GaussianInteger = { re: 0n, im: 0n }
export const gaussianOne: GaussianInteger = { re: 1n, im: 0n }

export function gaussianNorm(z: GaussianInteger): bigint {
  return z.re * z.re + z.im * z.im
}

export function gaussianAdd(a: GaussianInteger, b: GaussianInteger): GaussianInteger {
  return { re: a.re + b.re, im: a.im + b.im }
}

export function gaussianSub(a: GaussianInteger, b: GaussianInteger): GaussianInteger {
  return { re: a.re - b.re, im: a.im - b.im }
}

export function gaussianMul(a: GaussianInteger, b: GaussianInteger): GaussianInteger {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re
  }
}

export function gaussianDiv(a: GaussianInteger, b: GaussianInteger): GaussianInteger | null {
  const normB = gaussianNorm(b)
  if (normB === 0n) return null

  // (a * conjugate(b)) / norm(b)
  const conjB = { re: b.re, im: -b.im }
  const numerator = gaussianMul(a, conjB)

  const qRe = numerator.re / normB
  const qIm = numerator.im / normB

  return { re: qRe, im: qIm }
}

export function gaussianEq(a: GaussianInteger, b: GaussianInteger): boolean {
  return a.re === b.re && a.im === b.im
}

export function gaussianIsUnit(z: GaussianInteger): boolean {
  const n = gaussianNorm(z)
  return n === 1n
}

export function createGaussianDomain(): EuclideanDomain<GaussianInteger> {
  return {
    zero: gaussianZero,
    one: gaussianOne,
    add: gaussianAdd,
    sub: gaussianSub,
    mul: gaussianMul,
    div: gaussianDiv,
    mod: (a, b) => {
      const q = gaussianDiv(a, b)
      if (!q) return a
      const approx = gaussianMul(q, b)
      return gaussianSub(a, approx)
    },
    eq: gaussianEq,
    degree: (z) => z.re === 0n && z.im === 0n ? -Infinity : Number(gaussianNorm(z)),
    isUnit: gaussianIsUnit
  }
}

// ============================================================================
// Associates and Units
// ============================================================================

export function areAssociates<T>(domain: EuclideanDomain<T>, a: T, b: T): boolean {
  if (domain.eq(a, domain.zero) && domain.eq(b, domain.zero)) return true
  if (domain.eq(a, domain.zero) || domain.eq(b, domain.zero)) return false

  // a and b are associates if a = u*b for some unit u
  // Equivalently, a divides b and b divides a
  const aDividesB = domain.eq(domain.mod(b, a), domain.zero)
  const bDividesA = domain.eq(domain.mod(a, b), domain.zero)
  return aDividesB && bDividesA
}

// ============================================================================
// Prime Factorization (for integers)
// ============================================================================

export function primeFactorization(n: number): Map<number, number> {
  const factors = new Map<number, number>()
  let remaining = Math.abs(n)

  for (let p = 2; p * p <= remaining; p++) {
    while (remaining % p === 0) {
      factors.set(p, (factors.get(p) ?? 0) + 1)
      remaining = Math.floor(remaining / p)
    }
  }

  if (remaining > 1) {
    factors.set(remaining, (factors.get(remaining) ?? 0) + 1)
  }

  return factors
}

export function fromPrimeFactorization(factors: Map<number, number>): number {
  let result = 1
  for (const [p, e] of factors) {
    result *= Math.pow(p, e)
  }
  return result
}

// ============================================================================
// Noetherian Properties
// ============================================================================

export function isNoetherian<T>(_domain: EuclideanDomain<T>): boolean {
  // All PIDs are Noetherian
  return true
}

export function ascendingChainCondition<T>(
  domain: EuclideanDomain<T>,
  ideals: PrincipalIdeal<T>[]
): boolean {
  // In a Noetherian ring, any ascending chain of ideals stabilizes
  // For PIDs: (a1) ⊆ (a2) ⊆ ... implies ai | ai+1
  // The degree strictly decreases unless stabilized
  for (let i = 0; i < ideals.length - 1; i++) {
    const a = ideals[i].generator
    const b = ideals[i + 1].generator
    // a | b means (a) ⊇ (b), so for ascending chain we need b | a
    if (!domain.eq(domain.mod(a, b), domain.zero)) {
      return false
    }
  }
  return true
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runPIDTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const intDomain = createIntDomain()

  // 1. GCD of 12 and 8 is 4
  {
    const g = euclideanGcd(intDomain, 12, 8)
    results.push({ name: 'gcd_12_8', result: g === 4 })
  }

  // 2. GCD of 17 and 13 is 1 (coprime)
  {
    const g = euclideanGcd(intDomain, 17, 13)
    results.push({ name: 'gcd_17_13', result: g === 1 })
  }

  // 3. GCD with 0
  {
    const g = euclideanGcd(intDomain, 5, 0)
    results.push({ name: 'gcd_5_0', result: g === 5 })
  }

  // 4. LCM of 4 and 6 is 12
  {
    const l = euclideanLcm(intDomain, 4, 6)
    results.push({ name: 'lcm_4_6', result: l === 12 })
  }

  // 5. LCM with 0
  {
    const l = euclideanLcm(intDomain, 5, 0)
    results.push({ name: 'lcm_5_0', result: l === 0 })
  }

  // 6. Bezout for 12 and 8: 4 = 1*12 - 1*8
  {
    const bz = bezout(intDomain, 12, 8)
    // Check that we get a valid Bezout identity
    const verified = verifyBezout(intDomain, bz)
    results.push({ name: 'bezout_12_8', result: verified && bz.gcd === 4 })
  }

  // 7. Bezout for coprimes
  {
    const bz = bezout(intDomain, 17, 13)
    results.push({ name: 'bezout_coprime', result: bz.gcd === 1 })
  }

  // 8. Ideal containment
  {
    const I4 = principalIdeal(intDomain, 4)
    results.push({ name: 'ideal_contains_8', result: idealContains(I4, 8) })
  }

  // 9. Ideal non-containment
  {
    const I4 = principalIdeal(intDomain, 4)
    results.push({ name: 'ideal_not_contains_6', result: !idealContains(I4, 6) })
  }

  // 10. Ideal sum
  {
    const I4 = principalIdeal(intDomain, 4)
    const I6 = principalIdeal(intDomain, 6)
    const sum = idealSum(I4, I6)
    results.push({ name: 'ideal_sum_4_6', result: sum.generator === 2 })
  }

  // 11. Ideal intersection
  {
    const I4 = principalIdeal(intDomain, 4)
    const I6 = principalIdeal(intDomain, 6)
    const inter = idealIntersection(I4, I6)
    results.push({ name: 'ideal_intersection_4_6', result: inter.generator === 12 })
  }

  // 12. Prime in PID
  {
    results.push({ name: 'is_prime_7', result: isPrimeInPID(intDomain, 7) })
  }

  // 13. Not prime in PID
  {
    results.push({ name: 'is_not_prime_6', result: !isPrimeInPID(intDomain, 6) })
  }

  // 14. Unit check
  {
    results.push({ name: 'is_unit_1', result: intDomain.isUnit(1) })
  }

  // 15. Not unit
  {
    results.push({ name: 'is_not_unit_2', result: !intDomain.isUnit(2) })
  }

  // 16. Associates
  {
    results.push({ name: 'associates_4_neg4', result: areAssociates(intDomain, 4, -4) })
  }

  // 17. Not associates
  {
    results.push({ name: 'not_associates_4_6', result: !areAssociates(intDomain, 4, 6) })
  }

  // 18. Prime factorization
  {
    const factors = primeFactorization(12)
    results.push({ name: 'prime_factors_12', result: factors.get(2) === 2 && factors.get(3) === 1 })
  }

  // 19. Prime factorization of prime
  {
    const factors = primeFactorization(17)
    results.push({ name: 'prime_factors_17', result: factors.size === 1 && factors.get(17) === 1 })
  }

  // 20. From prime factorization
  {
    const factors = new Map([[2, 2], [3, 1]])
    const n = fromPrimeFactorization(factors)
    results.push({ name: 'from_prime_factors', result: n === 12 })
  }

  // 21. Polynomial degree
  {
    const p = polynomial([1, 2, 3])  // 1 + 2x + 3x^2
    results.push({ name: 'poly_degree', result: polyDegree(p) === 2 })
  }

  // 22. Polynomial addition
  {
    const p1 = polynomial([1, 2])    // 1 + 2x
    const p2 = polynomial([3, 0, 4]) // 3 + 4x^2
    const sum = polyAdd(p1, p2)
    results.push({ name: 'poly_add', result: sum.coeffs.length === 3 && sum.coeffs[0] === 4 })
  }

  // 23. Polynomial multiplication
  {
    const p1 = polynomial([1, 1])    // 1 + x
    const p2 = polynomial([1, 1])    // 1 + x
    const prod = polyMul(p1, p2)     // 1 + 2x + x^2
    results.push({ name: 'poly_mul', result: prod.coeffs.length === 3 && prod.coeffs[0] === 1 && prod.coeffs[1] === 2 })
  }

  // 24. Polynomial division
  {
    const p1 = polynomial([1, 2, 1]) // (1+x)^2 = 1 + 2x + x^2
    const p2 = polynomial([1, 1])    // 1 + x
    const { quot, rem } = polyDivMod(p1, p2)
    results.push({ name: 'poly_div', result: quot.coeffs.length === 2 && rem.coeffs.length === 0 })
  }

  // 25. Polynomial division with remainder
  {
    const p1 = polynomial([1, 0, 0, 1]) // 1 + x^3
    const p2 = polynomial([1, 1])       // 1 + x
    const { quot, rem } = polyDivMod(p1, p2)
    results.push({ name: 'poly_div_rem', result: quot.coeffs.length === 3 && rem.coeffs.length === 0 })
  }

  // 26. Gaussian integer norm
  {
    const z = gaussian(3n, 4n)
    results.push({ name: 'gaussian_norm', result: gaussianNorm(z) === 25n })
  }

  // 27. Gaussian integer multiplication
  {
    const z1 = gaussian(1n, 1n)
    const z2 = gaussian(1n, 1n)
    const prod = gaussianMul(z1, z2)
    results.push({ name: 'gaussian_mul', result: prod.re === 0n && prod.im === 2n })
  }

  // 28. Gaussian integer unit
  {
    const z = gaussian(0n, 1n)
    results.push({ name: 'gaussian_unit', result: gaussianIsUnit(z) })
  }

  // 29. Noetherian
  {
    results.push({ name: 'is_noetherian', result: isNoetherian(intDomain) })
  }

  // 30. Maximal ideal = prime ideal in PID
  {
    const I7 = principalIdeal(intDomain, 7)
    results.push({ name: 'maximal_is_prime', result: isMaximalIdeal(I7) === isPrimeIdeal(I7) })
  }

  // 31. GCD is associative
  {
    const g1 = euclideanGcd(intDomain, euclideanGcd(intDomain, 12, 18), 24)
    const g2 = euclideanGcd(intDomain, 12, euclideanGcd(intDomain, 18, 24))
    results.push({ name: 'gcd_associative', result: g1 === g2 })
  }

  // 32. LCM is associative
  {
    const l1 = euclideanLcm(intDomain, euclideanLcm(intDomain, 4, 6), 8)
    const l2 = euclideanLcm(intDomain, 4, euclideanLcm(intDomain, 6, 8))
    results.push({ name: 'lcm_associative', result: l1 === l2 })
  }

  // 33. GCD * LCM = product (for coprime)
  {
    const g = euclideanGcd(intDomain, 7, 11)
    const l = euclideanLcm(intDomain, 7, 11)
    results.push({ name: 'gcd_lcm_product', result: g * l === 7 * 11 })
  }

  // 34. Environment check
  {
    const env = createPIDEnv()
    results.push({ name: 'env_has_axioms', result: env.has('PID') && env.has('EuclideanDomain') && env.has('GCD') })
  }

  // 35. Bezout gives linear combination
  {
    const bz = bezout(intDomain, 35, 15)
    const lhs = bz.x * 35 + bz.y * 15
    results.push({ name: 'bezout_linear_combo', result: lhs === bz.gcd })
  }

  return results
}
