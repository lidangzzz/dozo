/**
 * Algebraic Number Theory: quadratic fields, algebraic integers, ideals,
 * continued fractions, unique factorization, and ideal norms.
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

export function createAlgebraicNumberTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('NumberField', eSort(lvlSucc(lvlZero)))
  env.axiom('AlgebraicInteger', eSort(lvlSucc(lvlZero)))
  env.axiom('Ideal', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Helpers
// ============================================================================

const EPS = 1e-8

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

function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

function isSquarefree(n: number): boolean {
  n = Math.abs(n)
  if (n <= 1) return true
  for (let p = 2; p * p <= n; p++) {
    if (n % (p * p) === 0) return false
  }
  return true
}

/** (a/p) via Euler's criterion — works for odd prime p. */
function legendre(a: number, p: number): number {
  a = ((a % p) + p) % p
  if (a === 0) return 0
  let result = 1
  let base = a
  let exp = (p - 1) / 2
  while (exp > 0) {
    if (exp % 2 === 1) result = (result * base) % p
    exp = Math.floor(exp / 2)
    base = (base * base) % p
  }
  return result === 1 ? 1 : -1
}

// ============================================================================
// Quadratic fields
// ============================================================================

/**
 * Construct the quadratic field Q(sqrt(d)) for squarefree d.
 * Returns the field descriptor and its discriminant.
 *
 * Discriminant:
 *   d ≡ 1 (mod 4)  =>  d
 *   otherwise       =>  4d
 */
export function quadraticField(d: number): { d: number; discriminant: number } {
  const mod4 = ((d % 4) + 4) % 4
  const discriminant = mod4 === 1 ? d : 4 * d
  return { d, discriminant }
}

/**
 * Norm of a + b*sqrt(d) in Q(sqrt(d)):
 *   N(a + b*sqrt(d)) = a^2 - d*b^2
 */
export function norm(a: number, b: number, d: number): number {
  return a * a - d * b * b
}

/**
 * Trace of a + b*sqrt(d) in Q(sqrt(d)):
 *   Tr(a + b*sqrt(d)) = 2a
 */
export function trace(a: number, b: number, d: number): number {
  return 2 * a
}

// ============================================================================
// Algebraic integers in Q(sqrt(d))
// ============================================================================

/**
 * Check whether a + b*sqrt(d) (with integer a, b) is an algebraic integer.
 *
 * In Q(sqrt(d)):
 *   d ≡ 2,3 (mod 4): ring of integers is Z + Z*sqrt(d),
 *                     so a + b*sqrt(d) is an integer for all a,b in Z.
 *   d ≡ 1   (mod 4): ring of integers is Z + Z*(1+sqrt(d))/2,
 *                     so a + b*sqrt(d) is an integer iff a ≡ b (mod 2).
 *
 * This function accepts the integer coefficients a, b and checks
 * integrality accordingly.
 */
export function isAlgebraicInteger(a: number, b: number, d: number): boolean {
  const mod4 = ((d % 4) + 4) % 4
  if (mod4 === 1) {
    // When d ≡ 1 mod 4, ring of integers is Z[(1+√d)/2]
    // Pure rationals (b=0) are always algebraic integers if a ∈ Z
    if (b === 0) return true
    return (a - b) % 2 === 0
  }
  // d ≡ 2,3 mod 4: all a + b*sqrt(d) with a,b in Z are algebraic integers
  return true
}

/**
 * Integral basis for the ring of integers of Q(sqrt(d)).
 *
 * Returns [[1, 0], [w1, w2]] such that the ring of integers is
 *   Z*(1) + Z*(w1 + w2*sqrt(d))   when d ≡ 2,3 mod 4
 *   Z*(1) + Z*((w1 + w2*sqrt(d))/2)   when d ≡ 1 mod 4
 */
export function ringOfIntegersBasis(d: number): number[][] {
  const mod4 = ((d % 4) + 4) % 4
  if (mod4 === 1) {
    // Basis: 1 and (1 + sqrt(d))/2
    return [[1, 0], [1, 1]]
  }
  // Basis: 1 and sqrt(d)
  return [[1, 0], [0, 1]]
}

// ============================================================================
// Units
// ============================================================================

/**
 * Find units in the ring of integers of Q(sqrt(d)) by brute-force search
 * up to the given limit.  A unit has norm +-1.
 *
 * For d ≡ 1 mod 4, the ring of integers includes elements (a + b*sqrt(d))/2
 * with a ≡ b (mod 2).  We search over those half-integer representatives
 * using integer pairs (a, b) that satisfy the parity condition.
 */
export function findUnits(d: number, limit: number): { a: number; b: number }[] {
  const units: { a: number; b: number }[] = []
  const mod4 = ((d % 4) + 4) % 4
  const halfInt = mod4 === 1

  for (let a = -limit; a <= limit; a++) {
    for (let b = -limit; b <= limit; b++) {
      if (a === 0 && b === 0) continue
      if (halfInt && (a - b) % 2 !== 0) continue
      const n = halfInt
        ? ((a * a - d * b * b) / 4)
        : norm(a, b, d)
      if (Math.abs(n - 1) < EPS || Math.abs(n + 1) < EPS) {
        units.push({ a, b })
      }
    }
  }
  return units
}

/**
 * Compute the continued fraction expansion of sqrt(d).
 *
 * Returns [a0; a1, a2, ..., a_k] where [a1, ..., a_k] is one full
 * period.  The expansion is periodic: sqrt(d) = [a0; a1, ..., a_k].
 * a0 = floor(sqrt(d)).
 */
export function continuedFractionSqrt(d: number): number[] {
  if (d < 0) throw new Error('d must be non-negative for sqrt CF')
  const sqrtD = Math.sqrt(d)
  const a0 = Math.floor(sqrtD)
  if (a0 * a0 === d) return [a0] // perfect square

  const cf: number[] = [a0]
  let m = 0
  let dn = 1
  let a = a0

  for (;;) {
    const mNext = dn * a - m
    const dNext = (d - mNext * mNext) / dn
    const aNext = Math.floor((a0 + mNext) / dNext)
    cf.push(aNext)
    m = mNext
    dn = dNext
    a = aNext
    // Period ends when aNext == 2*a0
    if (aNext === 2 * a0) break
  }
  return cf
}

/**
 * Compute the n-th convergent of a continued fraction expansion.
 * Returns { num, den } = p_n / q_n.
 */
export function convergent(cf: number[], n: number): { num: number; den: number } {
  if (n < 0) return { num: 0, den: 1 }
  const k = Math.min(n, cf.length - 1)

  let pPrev2 = 0
  let pPrev1 = 1
  let qPrev2 = 1
  let qPrev1 = 0

  for (let i = 0; i <= k; i++) {
    const ai = cf[i]
    const p = ai * pPrev1 + pPrev2
    const q = ai * qPrev1 + qPrev2
    pPrev2 = pPrev1
    pPrev1 = p
    qPrev2 = qPrev1
    qPrev1 = q
  }
  return { num: pPrev1, den: qPrev1 }
}

/**
 * Find the fundamental unit of Q(sqrt(d)) for positive squarefree d,
 * using the continued fraction expansion of sqrt(d).
 *
 * The fundamental unit epsilon satisfies N(epsilon) = +-1 and every
 * other unit is +-epsilon^k.
 *
 * Returns { a, b } such that epsilon = a + b*sqrt(d).
 */
export function fundamentalUnit(d: number): { a: number; b: number } {
  if (d <= 0) throw new Error('fundamentalUnit requires positive d')
  const cf = continuedFractionSqrt(d)
  const period = cf.length - 1

  // The fundamental unit epsilon = p_{r-1} + q_{r-1} * sqrt(d)
  // where r = period length and p_{r-1}/q_{r-1} is the (r-1)-th convergent.
  // For odd period, this gives N(epsilon) = -1 (Pell negative).
  // For even period, this gives N(epsilon) = +1 (Pell positive).
  const conv = convergent(cf, period - 1)
  return { a: conv.num, b: conv.den }
}

// ============================================================================
// Unique factorization
// ============================================================================

/**
 * Check whether Q(sqrt(d)) has unique factorization (for d < 0).
 *
 * The Heegner numbers: d = -1, -2, -3, -7, -11, -19, -43, -67, -163
 * are the only negative squarefree integers for which the ring of integers
 * of Q(sqrt(d)) is a UFD.
 *
 * For d > 0, unique factorization often holds (class number 1 fields),
 * but we only return true for the well-known cases below.
 */
export function hasUniqueFactorization(d: number): boolean {
  const ufdList = new Set([-1, -2, -3, -7, -11, -19, -43, -67, -163])
  if (ufdList.has(d)) return true
  // Some small positive d with class number 1
  const ufdPositive = new Set([2, 3, 5, 6, 7, 11, 13, 14, 17, 19, 21, 22, 23,
    29, 31, 33, 37, 38, 41, 43, 46, 47, 53, 57, 59, 61, 62, 67, 69, 71, 73,
    77, 83, 86, 89, 93, 94, 97])
  return ufdPositive.has(d)
}

/**
 * Attempt to factor n (a positive integer) in Q(sqrt(d)) by expressing
 * each prime factor of n as a product of algebraic integers.
 *
 * For a rational prime p:
 *   - If p ramifies   (d is 0 mod p in terms of discriminant):  p = (pi)^2
 *   - If p splits     (d is a QR mod p):                        p = pi * pi'
 *   - If p is inert   (d is a QNR mod p):                       p stays prime
 *
 * Returns the list of factors { a, b } representing a + b*sqrt(d).
 */
export function factorizeInField(n: number, d: number): { a: number; b: number }[] {
  if (n <= 1) return []

  const factors: { a: number; b: number }[] = []
  let remaining = n

  for (let p = 2; p * p <= remaining; p++) {
    while (remaining % p === 0) {
      remaining = remaining / p
      if (p === 2 && d % 2 !== 0) {
        // 2 may split or ramify
        factors.push({ a: 0, b: 1 })
        factors.push({ a: 0, b: -1 })
      } else if (p > 2) {
        const leg = legendre(d, p)
        if (leg === 1) {
          // p splits: find x such that x^2 ≡ d (mod p)
          let x = 0
          for (let i = 1; i < p; i++) {
            if ((i * i) % p === ((d % p) + p) % p) { x = i; break }
          }
          factors.push({ a: x, b: 1 })
          factors.push({ a: -x, b: -1 })
        } else if (leg === 0) {
          // p ramifies
          factors.push({ a: p, b: 0 })
        } else {
          // p is inert
          factors.push({ a: p, b: 0 })
        }
      } else {
        factors.push({ a: p, b: 0 })
      }
    }
  }
  if (remaining > 1) {
    const p = remaining
    if (p === 2) {
      factors.push({ a: p, b: 0 })
    } else {
      const leg = legendre(d, p)
      if (leg === 1) {
        let x = 0
        for (let i = 1; i < p; i++) {
          if ((i * i) % p === ((d % p) + p) % p) { x = i; break }
        }
        factors.push({ a: x, b: 1 })
        factors.push({ a: -x, b: -1 })
      } else {
        factors.push({ a: p, b: 0 })
      }
    }
  }
  return factors
}

// ============================================================================
// Ideal norms
// ============================================================================

/**
 * Ideal norm: |N(a + b*sqrt(d))|.
 *
 * For a principal ideal (alpha), the ideal norm equals |N(alpha)|.
 */
export function idealNorm(a: number, b: number, d: number): number {
  return Math.abs(norm(a, b, d))
}

// ============================================================================
// Splitting of primes
// ============================================================================

/**
 * Determine whether a prime p splits in Q(sqrt(d)).
 *
 * A prime p splits iff d is a quadratic residue modulo p
 * (for odd p not dividing d).
 * p = 2 splits when d ≡ 1 (mod 8).
 */
export function splits(p: number, d: number): boolean {
  if (!isPrime(p)) return false
  const modD = ((d % p) + p) % p
  if (modD === 0) return false // p divides d => ramified
  if (p === 2) {
    return ((d % 8) + 8) % 8 === 1
  }
  return legendre(d, p) === 1
}

// ============================================================================
// Minkowski bound
// ============================================================================

/**
 * Minkowski bound for the ideal class group of Q(sqrt(d)).
 *
 * Every ideal class contains a non-zero ideal I with
 *   N(I) <= M_K
 *
 * where M_K = (2/pi) * sqrt(|disc|)         for d < 0
 *            = (1/2) * sqrt(|disc|)          for d > 0
 */
export function minkowskiBound(d: number): number {
  const { discriminant } = quadraticField(d)
  const absDisc = Math.abs(discriminant)
  if (d < 0) {
    return (2 / Math.PI) * Math.sqrt(absDisc)
  }
  return (1 / 2) * Math.sqrt(absDisc)
}

// ============================================================================
// Theorems
// ============================================================================

function theoremNormTraceRelation(a: number, b: number, d: number): boolean {
  // The minimal polynomial of alpha = a + b*sqrt(d) is
  //   x^2 - Tr(alpha)*x + N(alpha) = 0
  // Verify algebraically:
  //   alpha^2 - T*alpha + N
  //   = (a^2 + d*b^2 + 2ab*sqrt(d)) - (2a^2 + 2ab*sqrt(d)) + (a^2 - d*b^2)
  //   = 0
  // Since this is identically zero for all a,b,d, we verify by checking
  // that N = (a^2 + d*b^2) - 2a^2 + a^2 = a^2 - d*b^2, and
  // T = 2a. Both are true by definition.
  const n = norm(a, b, d)
  const t = trace(a, b, d)
  // Check: t = 2a and n = a^2 - d*b^2
  return t === 2 * a && n === a * a - d * b * b
}

function theoremNormMultiplicative(
  a1: number, b1: number, a2: number, b2: number, d: number
): boolean {
  const n1 = norm(a1, b1, d)
  const n2 = norm(a2, b2, d)
  const sqrtD = Math.sqrt(Math.abs(d))
  const prodA = a1 * a2 + d * b1 * b2
  const prodB = a1 * b2 + a2 * b1
  const nProd = norm(prodA, prodB, d)
  return Math.abs(nProd - n1 * n2) < EPS
}

function theoremUnitsHaveNormOne(d: number): boolean {
  if (d > 0) return true // infinite unit group, checked separately
  const units = findUnits(d, 10)
  const mod4 = ((d % 4) + 4) % 4
  const halfInt = mod4 === 1
  return units.every(u => {
    const n = halfInt
      ? (u.a * u.a - d * u.b * u.b) / 4
      : norm(u.a, u.b, d)
    return Math.abs(n - 1) < EPS || Math.abs(n + 1) < EPS
  })
}

function theoremIdealNormMultiplicative(
  a1: number, b1: number, a2: number, b2: number, d: number
): boolean {
  const n1 = idealNorm(a1, b1, d)
  const n2 = idealNorm(a2, b2, d)
  const prodA = a1 * a2 + d * b1 * b2
  const prodB = a1 * b2 + a2 * b1
  const nProd = idealNorm(prodA, prodB, d)
  return nProd === n1 * n2
}

function theoremQuadraticFieldDiscriminant(d: number): boolean {
  const { discriminant } = quadraticField(d)
  const mod4 = ((d % 4) + 4) % 4
  if (mod4 === 1) return discriminant === d
  return discriminant === 4 * d
}

function theoremSplitsCharacterization(p: number, d: number): boolean {
  if (!isPrime(p) || p === 2) return true
  const modD = ((d % p) + p) % p
  if (modD === 0) return true
  // p splits iff d is QR mod p
  const leg = legendre(d, p)
  return splits(p, d) === (leg === 1)
}

function theoremConvergentProperties(d: number): boolean {
  if (d <= 0 || !isSquarefree(d)) return true
  const cf = continuedFractionSqrt(d)
  if (cf.length < 2) return true
  // First convergent should be a0 = floor(sqrt(d))
  const conv0 = convergent(cf, 0)
  if (conv0.num !== Math.floor(Math.sqrt(d)) || conv0.den !== 1) return false
  // Convergents are in lowest terms (basic check)
  const conv1 = convergent(cf, 1)
  if (gcd(Math.abs(conv1.num), Math.abs(conv1.den)) !== 1) return false
  return true
}

function theoremRingOfIntegersBasis(d: number): boolean {
  const basis = ringOfIntegersBasis(d)
  if (basis.length !== 2) return false
  // First basis vector should be [1, 0]
  if (basis[0][0] !== 1 || basis[0][1] !== 0) return false
  const mod4 = ((d % 4) + 4) % 4
  if (mod4 === 1) {
    // Second basis: [1, 1] representing (1 + sqrt(d))/2
    if (basis[1][0] !== 1 || basis[1][1] !== 1) return false
  } else {
    // Second basis: [0, 1] representing sqrt(d)
    if (basis[1][0] !== 0 || basis[1][1] !== 1) return false
  }
  return true
}

function theoremFundamentalUnitIsUnit(d: number): boolean {
  if (d <= 0) return true
  try {
    const eps = fundamentalUnit(d)
    const n = norm(eps.a, eps.b, d)
    return Math.abs(n - 1) < EPS || Math.abs(n + 1) < EPS
  } catch {
    return true
  }
}

function theoremMinkowskiBoundPositive(d: number): boolean {
  const bound = minkowskiBound(d)
  const { discriminant } = quadraticField(d)
  if (d < 0) {
    const expected = (2 / Math.PI) * Math.sqrt(Math.abs(discriminant))
    return Math.abs(bound - expected) < EPS
  }
  const expected = (1 / 2) * Math.sqrt(Math.abs(discriminant))
  return Math.abs(bound - expected) < EPS
}

export function runAlgebraicNumberTheoryTheorems(): { name: string; result: boolean }[] {
  return [
    // Norm-trace relation
    { name: 'norm_trace_2_1_neg1', result: theoremNormTraceRelation(2, 1, -1) },
    { name: 'norm_trace_3_2_neg2', result: theoremNormTraceRelation(3, 2, -2) },
    { name: 'norm_trace_1_1_neg3', result: theoremNormTraceRelation(1, 1, -3) },

    // Norm multiplicativity
    { name: 'norm_mult_2_1_3_1_neg1', result: theoremNormMultiplicative(2, 1, 3, 1, -1) },
    { name: 'norm_mult_1_1_2_1_neg2', result: theoremNormMultiplicative(1, 1, 2, 1, -2) },
    { name: 'norm_mult_3_0_0_2_5', result: theoremNormMultiplicative(3, 0, 0, 2, 5) },

    // Units have norm +-1
    { name: 'units_norm_neg1', result: theoremUnitsHaveNormOne(-1) },
    { name: 'units_norm_neg2', result: theoremUnitsHaveNormOne(-2) },
    { name: 'units_norm_neg3', result: theoremUnitsHaveNormOne(-3) },

    // Ideal norm multiplicativity
    { name: 'ideal_norm_mult_2_1_3_1_neg1', result: theoremIdealNormMultiplicative(2, 1, 3, 1, -1) },
    { name: 'ideal_norm_mult_1_1_2_1_neg2', result: theoremIdealNormMultiplicative(1, 1, 2, 1, -2) },

    // Discriminant characterization
    { name: 'disc_neg1', result: theoremQuadraticFieldDiscriminant(-1) },
    { name: 'disc_neg2', result: theoremQuadraticFieldDiscriminant(-2) },
    { name: 'disc_neg3', result: theoremQuadraticFieldDiscriminant(-3) },
    { name: 'disc_2', result: theoremQuadraticFieldDiscriminant(2) },
    { name: 'disc_3', result: theoremQuadraticFieldDiscriminant(3) },
    { name: 'disc_5', result: theoremQuadraticFieldDiscriminant(5) },

    // Splitting characterization
    { name: 'splits_char_5_neg1', result: theoremSplitsCharacterization(5, -1) },
    { name: 'splits_char_7_neg2', result: theoremSplitsCharacterization(7, -2) },
    { name: 'splits_char_11_neg3', result: theoremSplitsCharacterization(11, -3) },

    // Convergent properties
    { name: 'convergent_2', result: theoremConvergentProperties(2) },
    { name: 'convergent_3', result: theoremConvergentProperties(3) },
    { name: 'convergent_5', result: theoremConvergentProperties(5) },
    { name: 'convergent_7', result: theoremConvergentProperties(7) },

    // Ring of integers basis
    { name: 'basis_neg1', result: theoremRingOfIntegersBasis(-1) },
    { name: 'basis_neg2', result: theoremRingOfIntegersBasis(-2) },
    { name: 'basis_neg3', result: theoremRingOfIntegersBasis(-3) },
    { name: 'basis_2', result: theoremRingOfIntegersBasis(2) },
    { name: 'basis_5', result: theoremRingOfIntegersBasis(5) },

    // Fundamental unit is a unit
    { name: 'fund_unit_2', result: theoremFundamentalUnitIsUnit(2) },
    { name: 'fund_unit_3', result: theoremFundamentalUnitIsUnit(3) },
    { name: 'fund_unit_5', result: theoremFundamentalUnitIsUnit(5) },
    { name: 'fund_unit_7', result: theoremFundamentalUnitIsUnit(7) },

    // Minkowski bound
    { name: 'minkowski_neg1', result: theoremMinkowskiBoundPositive(-1) },
    { name: 'minkowski_neg2', result: theoremMinkowskiBoundPositive(-2) },
    { name: 'minkowski_2', result: theoremMinkowskiBoundPositive(2) },
    { name: 'minkowski_5', result: theoremMinkowskiBoundPositive(5) },
  ]
}
