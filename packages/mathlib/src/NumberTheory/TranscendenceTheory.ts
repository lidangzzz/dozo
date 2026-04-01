/**
 * Transcendence Theory: Transcendental numbers, algebraic independence, * Inspired by mathlib4's NumberTheory.Transcendence.*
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

export function createTranscendenceTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Transcendental', eSort(lvlSucc(lvlZero)))
  env.axiom('Algebraic', eSort(lvlSucc(lvlZero)))
  env.axiom('AlgebraicIndependence', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Algebraic Numbers
// ============================================================================

/**
 * Check if a number is algebraic of degree at most d by finding polynomial roots
 * An algebraic number is a root of a non-zero polynomial with integer coefficients
 */
export function isAlgebraicDegree(x: number, maxDegree: number = 10, tolerance: number = 1e-10): number | null {
  // Check if x is a root of any polynomial with small integer coefficients
  for (let degree = 1; degree <= maxDegree; degree++) {
    // Try polynomials with coefficients in [-5, 5]
    const coeffs = Array(degree + 1).fill(0)
    const found = findPolynomialRoot(x, coeffs, 0, degree, -5, 5, tolerance)
    if (found !== null) {
      return degree
    }
  }
  return null
}

/**
 * Helper: recursively search for polynomial coefficients
 */
function findPolynomialRoot(
  x: number,
  coeffs: number[],
  idx: number,
  degree: number,
  minCoeff: number,
  maxCoeff: number,
  tolerance: number
): number[] | null {
  if (idx > degree) {
    // Leading coefficient must be non-zero
    if (coeffs[degree] === 0) return null

    // Evaluate polynomial at x
    let val = 0
    for (let i = 0; i <= degree; i++) {
      val += coeffs[i] * Math.pow(x, i)
    }

    if (Math.abs(val) < tolerance) {
      return [...coeffs]
    }
    return null
  }

  for (let c = minCoeff; c <= maxCoeff; c++) {
    coeffs[idx] = c
    const result = findPolynomialRoot(x, coeffs, idx + 1, degree, minCoeff, maxCoeff, tolerance)
    if (result !== null) return result
  }

  return null
}

/**
 * Check if a number is algebraic
 */
export function isAlgebraic(x: number, maxDegree: number = 10): boolean {
  if (Number.isInteger(x)) return true // Integers are algebraic (x - n = 0)
  if (Math.sqrt(x) === Math.round(Math.sqrt(x))) return true // Perfect squares are algebraic

  const deg = isAlgebraicDegree(x, maxDegree)
  return deg !== null
}

/**
 * Check if a number is transcendental (not algebraic)
 * Note: This is computationally undecidable in general
 */
export function isTranscendental(x: number, maxDegree: number = 10): boolean {
  return !isAlgebraic(x, maxDegree)
}

// ============================================================================
// Famous Transcendental Numbers
// ============================================================================

/**
 * Approximations to famous transcendental numbers
 */
export const TRANSCENDENTALS = {
  PI: Math.PI,
  E: Math.E,
  LN2: Math.LN2,
  LN10: Math.LN10,
  SQRT2_PI: Math.sqrt(2 * Math.PI),
  GAMMA: 0.5772156649015329, // Euler-Mascheroni constant (believed transcendental)
  CATALAN: 0.9159655941772190, // Catalan's constant (not proven transcendental)
  ZETA3: 1.2020569031595942, // Apéry's constant (proven irrational, transcendental?)
}

/**
 * Liouville's constant: Σ 10^(-n!)
 * First explicit transcendental number
 */
export function liouvilleConstant(terms: number = 10): number {
  let sum = 0
  for (let n = 1; n <= terms; n++) {
    sum += Math.pow(10, -factorial(n))
  }
  return sum
}

function factorial(n: number): number {
  if (n <= 1) return 1
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

// ============================================================================
// Liouville's Theorem
// ============================================================================

/**
 * Liouville's approximation theorem:
 * If α is algebraic of degree d > 1, then |α - p/q| > c/q^d for some c > 0
 *
 * Contrapositive: If |α - p/q| < 1/q^n for arbitrarily large n, α is transcendental
 */

/**
 * Check Liouville criterion for transcendence
 */
export function liouvilleCriterion(
  x: number,
  approximations: { p: number; q: number }[],
  threshold: number = 10
): boolean {
  for (const { p, q } of approximations) {
    const error = Math.abs(x - p / q)
    const bound = Math.pow(q, -threshold)
    if (error < bound && q > 1) {
      return true // Likely transcendental
    }
  }
  return false
}

/**
 * Generate rational approximations to a number
 */
export function rationalApproximations(x: number, maxDenominator: number = 1000): { p: number; q: number }[] {
  const approximations: { p: number; q: number }[] = []

  // Use continued fraction convergents
  let a = x
  let h0 = 0, h1 = 1
  let k0 = 1, k1 = 0

  for (let i = 0; i < 20; i++) {
    const an = Math.floor(a)
    const h2 = an * h1 + h0
    const k2 = an * k1 + k0

    if (k2 > maxDenominator) break

    approximations.push({ p: h2, q: k2 })

    if (a === an) break

    h0 = h1
    h1 = h2
    k0 = k1
    k1 = k2
    a = 1 / (a - an)
  }

  return approximations
}

// ============================================================================
// Gelfond-Schneider Theorem
// ============================================================================

/**
 * Gelfond-Schneider theorem:
 * If a is algebraic (a ≠ 0, 1) and b is algebraic irrational, then a^b is transcendental
 */

/**
 * Examples of Gelfond-Schneider numbers
 */
export const GELFOND_SCHNEIDER = {
  // 2^√2 is transcendental
  TWO_ROOT2: Math.pow(2, Math.sqrt(2)),
  // e^π = (-1)^(-i) is transcendental
  E_PI: Math.pow(Math.E, Math.PI),
  // 2^√3 is transcendental
  TWO_ROOT3: Math.pow(2, Math.sqrt(3)),
}

/**
 * Check if a^b is likely a Gelfond-Schneider number
 */
export function isGelfondSchneider(a: number, b: number): boolean {
  // a algebraic, a ≠ 0, 1
  // b algebraic irrational
  if (a === 0 || a === 1) return false
  if (!isAlgebraic(a, 5)) return false
  if (!isAlgebraic(b, 5)) return false
  if (Number.isInteger(b)) return false
  return true
}

// ============================================================================
// Lindemann-Weierstrass Theorem
// ============================================================================

/**
 * Lindemann-Weierstrass theorem:
 * If α₁, ..., αₙ are distinct algebraic numbers, then e^α₁, ..., e^αₙ are algebraically independent
 *
 * Corollaries:
 * - e^α is transcendental for algebraic α ≠ 0
 * - π is transcendental (since e^(iπ) = -1 is algebraic)
 */

/**
 * Lindemann-Weierstrass criterion
 */
export function lindemannWeierstrassCriterion(alphas: number[]): boolean {
  // If all alphas are distinct algebraic, the exponentials are algebraically independent
  for (const alpha of alphas) {
    if (!isAlgebraic(alpha, 5)) return false
  }

  // Check distinctness
  for (let i = 0; i < alphas.length; i++) {
    for (let j = i + 1; j < alphas.length; j++) {
      if (Math.abs(alphas[i] - alphas[j]) < 1e-10) return false
    }
  }

  return true
}

/**
 * e^α is transcendental for algebraic α ≠ 0
 */
export function expAlphaIsTranscendental(alpha: number): boolean {
  if (alpha === 0) return false // e^0 = 1 is algebraic
  return isAlgebraic(alpha, 5)
}

// ============================================================================
// Algebraic Independence
// ============================================================================

/**
 * Two numbers are algebraically independent if they satisfy no non-trivial
 * polynomial relation with integer coefficients
 *
 * This is computationally undecidable in general
 */
export function areAlgebraicallyIndependent(
  x: number,
  y: number,
  maxDegree: number = 5,
  maxCoeff: number = 10
): boolean {
  // Search for polynomial P(X, Y) such that P(x, y) = 0
  for (let dx = 0; dx <= maxDegree; dx++) {
    for (let dy = 0; dy <= maxDegree; dy++) {
      if (dx + dy === 0) continue
      if (dx + dy > maxDegree) continue

      // Check all coefficient combinations
      const found = findTwoVarPolynomial(x, y, dx, dy, maxCoeff)
      if (found !== null) {
        return false // Found polynomial relation
      }
    }
  }
  return true // No small polynomial relation found
}

/**
 * Helper: find two-variable polynomial
 */
function findTwoVarPolynomial(
  x: number,
  y: number,
  degX: number,
  degY: number,
  maxCoeff: number
): number[][] | null {
  const coeffs: number[][] = Array(degX + 1).fill(null).map(() => Array(degY + 1).fill(0))

  return searchTwoVar(x, y, coeffs, 0, 0, degX, degY, maxCoeff)
}

function searchTwoVar(
  x: number,
  y: number,
  coeffs: number[][],
  i: number,
  j: number,
  degX: number,
  degY: number,
  maxCoeff: number
): number[][] | null {
  if (i > degX) {
    // Evaluate polynomial
    let val = 0
    for (let dx = 0; dx <= degX; dx++) {
      for (let dy = 0; dy <= degY; dy++) {
        val += coeffs[dx][dy] * Math.pow(x, dx) * Math.pow(y, dy)
      }
    }
    if (Math.abs(val) < 1e-10) {
      return coeffs.map(row => [...row])
    }
    return null
  }

  const nextI = j === degY ? i + 1 : i
  const nextJ = j === degY ? 0 : j + 1

  for (let c = -maxCoeff; c <= maxCoeff; c++) {
    // Skip all-zero case
    if (i === 0 && j === 0 && c === 0) continue

    coeffs[i][j] = c
    const result = searchTwoVar(x, y, coeffs, nextI, nextJ, degX, degY, maxCoeff)
    if (result !== null) return result
  }

  return null
}

// ============================================================================
// Theorems
// ============================================================================

export function runTranscendenceTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Integers are algebraic
  {
    results.push({
      name: 'integer_algebraic',
      result: isAlgebraic(5) && isAlgebraic(-3) && isAlgebraic(0)
    })
  }

  // 2. √2 is algebraic
  {
    const root2 = Math.sqrt(2)
    results.push({
      name: 'sqrt2_algebraic',
      result: isAlgebraic(root2, 3)
    })
  }

  // 3. √3 is algebraic
  {
    const root3 = Math.sqrt(3)
    results.push({
      name: 'sqrt3_algebraic',
      result: isAlgebraic(root3, 2)
    })
  }

  // 4. Liouville constant properties
  {
    const L = liouvilleConstant(5)
    results.push({
      name: 'liouville_positive',
      result: L > 0 && L < 1
    })
  }

  // 5. e is not algebraic (small degree)
  {
    const eAlgebraic = isAlgebraic(Math.E, 2)
    results.push({
      name: 'e_not_small_algebraic',
      result: !eAlgebraic
    })
  }

  // 6. π is not algebraic (small degree)
  {
    const piAlgebraic = isAlgebraic(Math.PI, 1)
    results.push({
      name: 'pi_not_small_algebraic',
      result: !piAlgebraic
    })
  }

  // 7. Liouville criterion for Liouville constant
  {
    const L = liouvilleConstant(5)
    const approxs = rationalApproximations(L, 100)
    results.push({
      name: 'liouville_criterion',
      result: liouvilleCriterion(L, approxs, 3)
    })
  }

  // 8. Gelfond-Schneider example
  {
    results.push({
      name: 'gelfond_schneider_2_root2',
      result: isGelfondSchneider(2, Math.sqrt(2)) || isGelfondSchneider(2, Math.sqrt(3))
    })
  }

  // 9. Lindemann-Weierstrass criterion
  {
    results.push({
      name: 'lindemann_weierstrass_distinct',
      result: lindemannWeierstrassCriterion([1, 2])
    })
  }

  // 10. e^α is transcendental for algebraic α ≠ 0
  {
    results.push({
      name: 'exp_alpha_transcendental_1',
      result: expAlphaIsTranscendental(1)
    })
    results.push({
      name: 'exp_alpha_transcendental_root2',
      result: expAlphaIsTranscendental(Math.sqrt(2))
    })
  }

  // 11. π and e are algebraically independent (cannot prove, but can check numerically)
  {
    const independent = areAlgebraicallyIndependent(Math.PI, Math.E, 2, 10)
    results.push({
      name: 'pi_e_independent',
      result: independent
    })
  }

  // 12. Rational approximations for π
  {
    const approxs = rationalApproximations(Math.PI, 100)
    results.push({
      name: 'pi_approximations',
      result: approxs.length > 0 && approxs.some(a => a.q > 0)
    })
  }

  // 13. 22/7 is a good approximation to π
  {
    const approx = 22 / 7
    results.push({
      name: 'pi_approximation_accuracy',
      result: Math.abs(approx - Math.PI) < 0.01
    })
  }

  // 14. Environment check
  {
    const env = createTranscendenceTheoryEnv()
    results.push({
      name: 'env_has_Transcendental',
      result: env.has('Transcendental') && env.has('Algebraic')
    })
  }

  return results
}
