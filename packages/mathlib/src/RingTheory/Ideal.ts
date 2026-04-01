/**
 * Ring Theory: Ideals
 * Inspired by mathlib4's RingTheory.Ideal.*
 *
 * This module implements:
 * - Principal ideals and ideal operations
 * - Prime ideals and maximal ideals
 * - Radical of an ideal
 * - Nilradical and Jacobson radical
 * - Noetherian ring properties
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

import type { Expr } from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createIdealEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Ring', eSort(lvlSucc(lvlZero)))
  env.axiom('Ideal', eSort(lvlSucc(lvlZero)))
  env.axiom('PrincipalIdeal', eSort(lvlSucc(lvlZero)))
  env.axiom('PrimeIdeal', eSort(lvlSucc(lvlZero)))
  env.axiom('MaximalIdeal', eSort(lvlSucc(lvlZero)))
  env.axiom('Nilradical', eSort(lvlSucc(lvlZero)))
  env.axiom('JacobsonRadical', eSort(lvlSucc(lvlZero)))
  env.axiom('NoetherianRing', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Ring Interface
// ============================================================================

export interface Ring<T> {
  zero: T
  one: T
  add: (a: T, b: T) => T
  mul: (a: T, b: T) => T
  neg: (a: T) => T
  eq: (a: T, b: T) => boolean
  elements: () => T[]
}

/**
 * Create the ring Z/nZ
 */
export function integersModN(n: number): Ring<number> {
  const mod = (a: number) => ((a % n) + n) % n
  return {
    zero: 0,
    one: 1 % n,
    add: (a, b) => mod(a + b),
    mul: (a, b) => mod(a * b),
    neg: (a) => mod(-a),
    eq: (a, b) => mod(a - b) === 0,
    elements: () => Array.from({ length: n }, (_, i) => i)
  }
}

// ============================================================================
// Helper Functions
// ============================================================================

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

export function lcm(a: number, b: number): number {
  if (a === 0 || b === 0) return 0
  return Math.abs(a * b) / gcd(a, b)
}

export function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i * i <= n; i += 2) {
    if (n % i === 0) return false
  }
  return true
}
export function extendedGcd(a: number, b: number): [number, number, number] {
  if (b === 0) return [a, 1, 0]
  const [g, x1, y1] = extendedGcd(b, a % b)
  return [g, y1, x1 - Math.floor(a / b) * y1]
}
export function primeFactors(n: number): Map<number, number> {
  const factors = new Map<number, number>()
  let d = 2
  let remaining = Math.abs(n)
  while (d * d <= remaining) {
    while (remaining % d === 0) {
      factors.set(d, (factors.get(d) || 0) + 1)
      remaining = Math.floor(remaining / d)
    }
    d++
  }
  if (remaining > 1) {
    factors.set(remaining, (factors.get(remaining) || 0) + 1)
  }
  return factors
}

// ============================================================================
// Ideal Interface
// ============================================================================

export interface Ideal<T> {
  generator?: T
  contains: (r: T) => boolean
  elements: () => T[]
  ring: Ring<T>
}

export function zeroIdeal(ring: Ring<number>): Ideal<number> {
  return {
    generator: 0,
    contains: (r) => ring.eq(r, ring.zero),
    elements: () => [0],
    ring
  }
}

export function unitIdeal(ring: Ring<number>): Ideal<number> {
  return {
    generator: 1,
    contains: (_r) => true,
    elements: () => ring.elements(),
    ring
  }
}

export function principalIdeal(ring: Ring<number>, generator: number): Ideal<number> {
  const n = ring.elements().length
  const g = gcd(generator, n)

  const normalizedGen = ((generator % n) + n) % n

  return {
    generator: normalizedGen,
    contains: (r) => r % g === 0,
    elements: () => {
    const result: number[] = []
    for (let i = 0; i < n; i++) {
      if (i % g === 0) result.push(i)
    }
    return result
  },
    ring
  }
}

export function idealFromGenerators(ring: Ring<number>, generators: number[]): Ideal<number> {
  if (generators.length === 0) return zeroIdeal(ring)
  const n = ring.elements().length
  let g = 0
  for (const gen of generators) {
    g = gcd(g, gcd(gen, n))
  }
  return principalIdeal(ring, g)
}

// ============================================================================
// Ideal Properties
// ============================================================================

export function isProper<T>(I: Ideal<T>): boolean {
  const elts = I.elements()
  const ringElts = I.ring.elements()
  return elts.length < ringElts.length
}
export function idealContains<T>(outer: Ideal<T>, inner: Ideal<T>): boolean {
  for (const a of inner.elements()) {
    if (!outer.contains(a)) return false
  }
  return true
}
export function idealEq<T>(I: Ideal<T>, J: Ideal<T>): boolean {
  return idealContains(I, J) && idealContains(J, I)
}
// ============================================================================
// Ideal Operations
// ============================================================================

export function idealSum(I: Ideal<number>, J: Ideal<number>): Ideal<number> {
  const ring = I.ring
  const n = ring.elements().length
  const genI = I.generator ?? 0
  const genJ = J.generator ?? 0
  const g = gcd(gcd(genI, genJ), n)
  return principalIdeal(ring, g)
}
export function idealProduct(I: Ideal<number>, J: Ideal<number>): Ideal<number> {
  const ring = I.ring
  const genI = I.generator ?? 0
  const genJ = J.generator ?? 0
  const prod = ring.mul(genI, genJ)
  return principalIdeal(ring, prod)
}
export function idealIntersection(I: Ideal<number>, J: Ideal<number>): Ideal<number> {
  const ring = I.ring
  const n = ring.elements().length
  const IElts = new Set(I.elements())
  const JElts = J.elements()
  const intersection: number[] = []
  for (const j of JElts) {
    if (IElts.has(j)) intersection.push(j)
  }
  let g = 0
  for (const e of intersection) {
    g = gcd(g, e)
  }
  return principalIdeal(ring, g)
}
export function idealPower(I: Ideal<number>, n: number): Ideal<number> {
  if (n === 0) return unitIdeal(I.ring)
  if (n === 1) return I
  const ring = I.ring
  const gen = I.generator ?? 0
  let result = gen
  for (let i = 1; i < n; i++) {
    result = ring.mul(result, gen)
  }
  return principalIdeal(ring, result)
}
// ============================================================================
// Prime Ideals
// ============================================================================

export function isPrimeIdeal(I: Ideal<number>): boolean {
  if (!isProper(I)) return false
  const ring = I.ring
  const n = ring.elements().length
  const gen = I.generator ?? 0
  if (gen === 0) return false
  const g = gcd(gen, n)
  return isPrime(g)
}
export function primeIdeals(ring: Ring<number>): Ideal<number>[] {
  const n = ring.elements().length
  const primes: Ideal<number>[] = []
  const seen = new Set<number>()
  for (let d = 0; d < n; d++) {
    const g = gcd(d, n)
    if (isPrime(g) && !seen.has(g)) {
      seen.add(g)
      primes.push(principalIdeal(ring, d))
    }
  }
  return primes
}
// ============================================================================
// Maximal Ideals
// ============================================================================

export function isMaximalIdeal(I: Ideal<number>): boolean {
  return isPrimeIdeal(I)
}
export function maximalIdeals(ring: Ring<number>): Ideal<number>[] {
  return primeIdeals(ring)
}
export function quotientIsField(I: Ideal<number>): boolean {
  return isMaximalIdeal(I)
}
export function quotientIsDomain(I: Ideal<number>): boolean {
  return isPrimeIdeal(I)
}
// ============================================================================
// Radical of an Ideal
// ============================================================================

export function radicalIdeal(I: Ideal<number>): Ideal<number> {
  const ring = I.ring
  const n = ring.elements().length
  const gen = I.generator ?? 0
  const g = gcd(gen, n)
  if (g === 0) return nilradical(ring)
  const factors = primeFactors(g)
  let rad = 1
  for (const p of factors.keys()) {
    rad *= p
  }
  return principalIdeal(ring, rad)
}
export function isRadicalIdeal(I: Ideal<number>): boolean {
  const rad = radicalIdeal(I)
  return idealEq(I, rad)
}
// ============================================================================
// Nilradical
// ============================================================================

export function nilradical(ring: Ring<number>): Ideal<number> {
  const n = ring.elements().length
  const factors = primeFactors(n)
  let rad = 1
  for (const p of factors.keys()) {
    rad *= p
  }
  return principalIdeal(ring, rad)
}
export function isNilpotent(ring: Ring<number>, r: number): boolean {
  const nil = nilradical(ring)
  return nil.contains(r)
}
export function nilpotencyIndex(ring: Ring<number>, r: number): number | null {
  if (!isNilpotent(ring, r)) return null
  const n = ring.elements().length
  let power = r
  for (let i = 1; i <= n; i++) {
    if (ring.eq(power, ring.zero)) return i
    power = ring.mul(power, r)
  }
  return null
}
// ============================================================================
// Jacobson Radical
// ============================================================================

export function jacobsonRadical(ring: Ring<number>): Ideal<number> {
  const maximals = maximalIdeals(ring)
  if (maximals.length === 0) return zeroIdeal(ring)
  let result = maximals[0]
  for (let i = 1; i < maximals.length; i++) {
    result = idealIntersection(result, maximals[i])
  }
  return result
}
export function inJacobsonRadical(ring: Ring<number>, r: number): boolean {
  const J = jacobsonRadical(ring)
  return J.contains(r)
}
// ============================================================================
// Quotient Ring
// ============================================================================

export function quotientRing(ring: Ring<number>, I: Ideal<number>): Ring<number> {
  const n = ring.elements().length
  const gen = I.generator ?? 0
  const g = gcd(gen, n)
  const quotientSize = Math.floor(n / g)
  return integersModN(quotientSize)
}
export function quotientProjection(ring: Ring<number>, I: Ideal<number>): (r: number) => number {
  const n = ring.elements().length
  const gen = I.generator ?? 0
  const g = gcd(gen, n)
  const mod = (a: number) => ((a % g) + g) % g
  return (r: number) => mod(r)
}
// ============================================================================
// Coprime Ideals and CRT
// ============================================================================

export function areCoprime(I: Ideal<number>, J: Ideal<number>): boolean {
  const sum = idealSum(I, J)
  return !isProper(sum)
}
export function crtIdeals(
  I: Ideal<number>,
  J: Ideal<number>,
  a: number,
  b: number
): number | null {
  if (!areCoprime(I, J)) return null
  const ring = I.ring
  const n = ring.elements().length
  const g1 = gcd(I.generator ?? 0, n)
  const g2 = gcd(J.generator ?? 0, n)
  const m1 = Math.floor(n / g1)
  const m2 = Math.floor(n / g2)
  return crt(a, m1, b, m2)
}
export function crt(a: number, m: number, b: number, n: number): number | null {
  const [g, x, _] = extendedGcd(m, n)
  if ((b - a) % g !== 0) return null
  const lcmVal = (m * n) / g
  const result = (a + ((b - a) / g) * x * m) % lcmVal
  return ((result % lcmVal) + lcmVal) % lcmVal
}
// ============================================================================
// Noetherian Ring Properties
// ============================================================================

export function ascendingChainStabilizes(ideals: Ideal<number>[]): boolean {
  if (ideals.length <= 1) return true
  for (let i = 0; i < ideals.length - 1; i++) {
    if (!idealContains(ideals[i + 1], ideals[i])) return false
  }
  return true
}
export function chainStabilizationIndex(ideals: Ideal<number>[]): number {
  for (let i = 0; i < ideals.length - 1; i++) {
    if (idealEq(ideals[i], ideals[i + 1])) return i
  }
  return -1
}
export function allIdealsFinitelyGenerated(ring: Ring<number>): boolean {
  return true
}
export function countIdeals(ring: Ring<number>): number {
  const n = ring.elements().length
  let count = 0
  for (let d = 1; d <= n; d++) {
    if (n % d === 0) count++
  }
  return count
}
export function allIdeals(ring: Ring<number>): Ideal<number>[] {
  const n = ring.elements().length
  const ideals: Ideal<number>[] = []
  const seen = new Set<number>()
  for (let d = 0; d < n; d++) {
    const g = gcd(d, n)
    if (!seen.has(g)) {
      seen.add(g)
      ideals.push(principalIdeal(ring, d))
    }
  }
  ideals.sort((a, b) => (a.generator ?? 0) - (b.generator ?? 0))
  return ideals
}
// ============================================================================
// Additional Theorems
// ============================================================================

export function principalIdealInclusion(ring: Ring<number>, a: number, b: number): boolean {
  const Ia = principalIdeal(ring, a)
  const Ib = principalIdeal(ring, b)
  return idealContains(Ib, Ia)
}
export function idealSumCommutative(I: Ideal<number>, J: Ideal<number>): boolean {
  const sum1 = idealSum(I, J)
  const sum2 = idealSum(J, I)
  return idealEq(sum1, sum2)
}
export function idealProductCommutative(I: Ideal<number>, J: Ideal<number>): boolean {
  const prod1 = idealProduct(I, J)
  const prod2 = idealProduct(J, I)
  return idealEq(prod1, prod2)
}
export function productInIntersection(I: Ideal<number>, J: Ideal<number>): boolean {
  const prod = idealProduct(I, J)
  const inter = idealIntersection(I, J)
  return idealContains(inter, prod)
}
export function radicalIdempotent(I: Ideal<number>): boolean {
  const rad1 = radicalIdeal(I)
  const rad2 = radicalIdeal(rad1)
  return idealEq(rad1, rad2)
}
export function radicalIntersection(I: Ideal<number>, J: Ideal<number>): boolean {
  const radInter = radicalIdeal(idealIntersection(I, J))
  const interRad = idealIntersection(radicalIdeal(I), radicalIdeal(J))
  return idealEq(radInter, interRad)
}
// ============================================================================
// Theorem Runner
// ============================================================================

export function runIdealTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const Z12 = integersModN(12)

  // 1. Principal ideal containment: (4) ⊆ (2)
  {
    const I4 = principalIdeal(Z12, 4)
    const I2 = principalIdeal(Z12, 2)
    results.push({
      name: 'principal_ideal_containment',
      result: idealContains(I2, I4)
    })
  }

  // 2. Ideal sum: (4) + (6) = (2)
  {
    const I4 = principalIdeal(Z12, 4)
    const I6 = principalIdeal(Z12, 6)
    const sum = idealSum(I4, I6)
    results.push({
      name: 'ideal_sum_4_6',
      result: sum.generator === 2
    })
  }

  // 3. Ideal product: (4)(3) = (0)
  {
    const I4 = principalIdeal(Z12, 4)
    const I3 = principalIdeal(Z12, 3)
    const prod = idealProduct(I4, I3)
    results.push({
      name: 'ideal_product_4_3',
      result: prod.generator === 0
    })
  }

  // 4. Ideal intersection: (2) ∩ (3) = (6)
  {
    const I2 = principalIdeal(Z12, 2)
    const I3 = principalIdeal(Z12, 3)
    const inter = idealIntersection(I2, I3)
    results.push({
      name: 'ideal_intersection_2_3',
      result: inter.generator === 6
    })
  }

  // 5. Prime ideal: (2) IS prime (gcd(2,12)=2)
  {
    const I2 = principalIdeal(Z12, 2)
    results.push({
      name: 'is_prime_ideal_2',
      result: isPrimeIdeal(I2)
    })
  }

  // 6. NOT prime ideal: (4) is NOT prime (gcd(4,12)=4)
  {
    const I4 = principalIdeal(Z12, 4)
    results.push({
      name: 'is_not_prime_ideal_4',
      result: !isPrimeIdeal(I4)
    })
  }

  // 7. Maximal ideal: (3) IS maximal (gcd(3,12)=3)
  {
    const I3 = principalIdeal(Z12, 3)
    results.push({
      name: 'is_maximal_ideal_3',
      result: isMaximalIdeal(I3)
    })
  }

  // 8. Nilradical of Z/12Z = (6)
  {
    const nil = nilradical(Z12)
    results.push({
      name: 'nilradical_Z12',
      result: nil.generator === 6
    })
  }

  // 9. Jacobson radical = nilradical for Z/nZ
  {
    const nil = nilradical(Z12)
    const jac = jacobsonRadical(Z12)
    results.push({
      name: 'jacobson_equals_nilradical',
      result: idealEq(nil, jac)
    })
  }

  // 10. Radical of ideal: rad((4)) = (2)
  {
    const I4 = principalIdeal(Z12, 4)
    const rad = radicalIdeal(I4)
    results.push({
      name: 'radical_ideal_4',
      result: rad.generator === 2
    })
  }

  // 11. Coprime ideals: (3) and (4)
  {
    const I3 = principalIdeal(Z12, 3)
    const I4 = principalIdeal(Z12, 4)
    results.push({
      name: 'coprime_ideals_3_4',
      result: areCoprime(I3, I4)
    })
  }

  // 12. CRT solution
  {
    const I3 = principalIdeal(Z12, 3)
    const I4 = principalIdeal(Z12, 4)
    const x = crtIdeals(I3, I4, 0, 1)
    // m1 = 12/gcd(3,12) = 4, m2 = 12/gcd(4,12) = 3
    results.push({
      name: 'crt_solution',
      result: x !== null && x % 4 === 0 && x % 3 === 1
    })
  }

  // 13. Count ideals in Z/12Z = 6
  {
    results.push({
      name: 'count_ideals_Z12',
      result: countIdeals(Z12) === 6
    })
  }

  // 14. Product contained in intersection
  {
    const I2 = principalIdeal(Z12, 2)
    const I3 = principalIdeal(Z12, 3)
    results.push({
      name: 'product_in_intersection',
      result: productInIntersection(I2, I3)
    })
  }

  // 15. Radical idempotent
  {
    const I4 = principalIdeal(Z12, 4)
    results.push({
      name: 'radical_idempotent',
      result: radicalIdempotent(I4)
    })
  }

  // 16. Prime ideals in Z/30Z: 3 (gcd(2,30)=2, gcd(3,30)=3, gcd(5,30)=5)
  {
    const Z30 = integersModN(30)
    const primes = primeIdeals(Z30)
    results.push({
      name: 'prime_ideals_Z30_count',
      result: primes.length === 3
    })
  }

  // 17. Nilradical of Z/30Z = (0)
  {
    const Z30 = integersModN(30)
    const nil = nilradical(Z30)
    results.push({
      name: 'nilradical_Z30',
      result: nil.generator === 0
    })
  }

  // 18. Nilpotent element: 6 in Z/12Z
  {
    results.push({
      name: 'is_nilpotent_6_Z12',
      result: isNilpotent(Z12, 6)
    })
  }

  // 19. Not nilpotent: 2 in Z/12Z
  {
    results.push({
      name: 'is_not_nilpotent_2_Z12',
      result: !isNilpotent(Z12, 2)
    })
  }

  // 20. Ideal sum commutative
  {
    const I2 = principalIdeal(Z12, 2)
    const I3 = principalIdeal(Z12, 3)
    results.push({
      name: 'ideal_sum_commutative',
      result: idealSumCommutative(I2, I3)
    })
  }

  // 21. Ideal product commutative
  {
    const I2 = principalIdeal(Z12, 2)
    const I3 = principalIdeal(Z12, 3)
    results.push({
      name: 'ideal_product_commutative',
      result: idealProductCommutative(I2, I3)
    })
  }

  // 22. Proper ideal
  {
    const I2 = principalIdeal(Z12, 2)
    results.push({
      name: 'is_proper_ideal',
      result: isProper(I2)
    })
  }

  // 23. Unit ideal is not proper
  {
    const I1 = principalIdeal(Z12, 1)
    results.push({
      name: 'unit_ideal_not_proper',
      result: !isProper(I1)
    })
  }

  // 24. All ideals finitely generated
  {
    results.push({
      name: 'all_ideals_finitely_generated',
      result: allIdealsFinitelyGenerated(Z12)
    })
  }

  // 25. Environment check
  {
    const env = createIdealEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('Ring') && env.has('Ideal') && env.has('PrimeIdeal') &&
              env.has('MaximalIdeal') && env.has('Nilradical') && env.has('JacobsonRadical')
    })
  }

  // 26. Radical of intersection = intersection of radicals
  {
    const I2 = principalIdeal(Z12, 2)
    const I3 = principalIdeal(Z12, 3)
    results.push({
      name: 'radical_intersection',
      result: radicalIntersection(I2, I3)
    })
  }

  // 27. Ideal power: (2)^2 = (4)
  {
    const I2 = principalIdeal(Z12, 2)
    const I2sq = idealPower(I2, 2)
    results.push({
      name: 'ideal_power',
      result: I2sq.generator === 4
    })
  }

  // 28. Ideal power zero: I^0 = R
  {
    const I2 = principalIdeal(Z12, 2)
    const I2_0 = idealPower(I2, 0)
    results.push({
      name: 'ideal_power_0',
      result: !isProper(I2_0)
    })
  }

  // 29. Count all ideals
  {
    const allIdealList = allIdeals(Z12)
    results.push({
      name: 'all_ideals_Z12',
      result: allIdealList.length === 6
    })
  }

  // 30. Ascending chain stabilizes
  {
    const I6 = principalIdeal(Z12, 6)
    const I2 = principalIdeal(Z12, 2)
    const I1 = unitIdeal(Z12)
    results.push({
      name: 'ascending_chain_stabilizes',
      result: ascendingChainStabilizes([I6, I2, I1])
    })
  }

  return results
}
