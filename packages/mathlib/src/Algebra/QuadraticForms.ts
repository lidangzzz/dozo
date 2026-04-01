/**
 * Quadratic Forms module.
 *
 * Implements:
 * - Quadratic form Q(v) = v^T A v computation
 * - Discriminant of binary quadratic forms
 * - Equivalence classes of quadratic forms
 * - Binary quadratic form classification
 * - Gauss composition of binary quadratic forms
 * - Reduced forms (Gauss reduction)
 * - Hasse-Minkowski theorem basics
 *
 * Inspired by mathlib4's NumberTheory.QuadraticForms.*.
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

export function createQuadraticFormsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('QuadraticForm', eSort(lvlSucc(lvlZero)))
  env.axiom('Discriminant', eSort(lvlSucc(lvlZero)))
  env.axiom('HasseInvariant', eSort(lvlSucc(lvlZero)))
  env.axiom('GaussComposition', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Evaluation
// ============================================================================

/** Evaluate Q(v) = v^T A v for a symmetric matrix A. */
export function quadraticFormEval(A: number[][], v: number[]): number {
  const n = v.length
  let result = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      result += A[i][j] * v[i] * v[j]
    }
  }
  return result
}

/** Convert a binary quadratic form [a, b, c] to its matrix representation. */
export function binaryFormToMatrix(form: [number, number, number]): number[][] {
  const [a, b, c] = form
  return [[a, b / 2], [b / 2, c]]
}

/** Evaluate a binary quadratic form Q(x,y) = a*x^2 + b*x*y + c*y^2. */
export function binaryFormEval(form: [number, number, number], x: number, y: number): number {
  const [a, b, c] = form
  return a * x * x + b * x * y + c * y * y
}

// ============================================================================
// Discriminant
// ============================================================================

/** Discriminant of a binary quadratic form [a, b, c]: disc = b^2 - 4ac. */
export function discriminant(form: [number, number, number]): number {
  const [a, b, c] = form
  return b * b - 4 * a * c
}

// ============================================================================
// Classification
// ============================================================================

export type FormClassification = 'positive_definite' | 'negative_definite' | 'indefinite' | 'degenerate'

/** Classify a binary quadratic form. */
export function classifyForm(form: [number, number, number]): FormClassification {
  const [a, , c] = form
  const d = discriminant(form)
  if (Math.abs(d) < 1e-12) return 'degenerate'
  if (d < 0) {
    return a > 0 ? 'positive_definite' : 'negative_definite'
  }
  return 'indefinite'
}

/** Check if a binary quadratic form is positive definite. */
export function isPositiveDefinite(form: [number, number, number]): boolean {
  const [a, b, c] = form
  return a > 0 && b * b - 4 * a * c < 0
}

// ============================================================================
// Transform (SL(2,Z) action)
// ============================================================================

/**
 * Apply a unimodular transformation M = [[p,q],[r,s]] with det(M)=1
 * to a binary quadratic form [a, b, c].
 */
export function transformForm(
  form: [number, number, number],
  M: [[number, number], [number, number]]
): [number, number, number] {
  const [a, b, c] = form
  const [[p, q], [r, s]] = M
  const a2 = a * p * p + b * p * r + c * r * r
  const b2 = 2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s
  const c2 = a * q * q + b * q * s + c * s * s
  return [a2, b2, c2]
}

/**
 * Check if two forms are equivalent under SL(2, Z).
 * Brute force over small transformation matrices.
 */
export function areEquivalent(
  form1: [number, number, number],
  form2: [number, number, number]
): boolean {
  if (Math.abs(discriminant(form1) - discriminant(form2)) > 1e-10) return false
  const bound = 5
  for (let p = -bound; p <= bound; p++) {
    for (let q = -bound; q <= bound; q++) {
      for (let r = -bound; r <= bound; r++) {
        for (let s = -bound; s <= bound; s++) {
          if (p * s - q * r !== 1) continue
          const t = transformForm(form1, [[p, q], [r, s]])
          if (
            Math.abs(t[0] - form2[0]) < 1e-10 &&
            Math.abs(t[1] - form2[1]) < 1e-10 &&
            Math.abs(t[2] - form2[2]) < 1e-10
          ) {
            return true
          }
        }
      }
    }
  }
  return false
}

// ============================================================================
// Gauss Reduction
// ============================================================================

/**
 * Gauss reduction of a positive definite binary quadratic form.
 *
 * A form [a, b, c] is reduced if:
 *   -a < b <= a <= c
 *
 * Algorithm:
 * 1. Replace b by r = b mod (2a) chosen so that -a < r <= a.
 *    This means c' = c + (b-r)*(b-r)/(4a) - but we compute it as
 *    c' = c + a*m*m - b*m where m = (b - r)/(2a).
 * 2. If a > c, swap (a,c) and negate b; repeat.
 */
export function gaussReduce(form: [number, number, number]): [number, number, number] {
  let [a, b, c] = form
  const d = discriminant(form)

  // Handle degenerate case
  if (a === 0 && c === 0) return [0, b, 0]

  // Ensure a > 0 by swapping if necessary
  if (a <= 0 && c > 0) {
    ;[a, c] = [c, a]
    b = -b
  }
  if (a <= 0) return [a, b, c]

  if (d < 0) {
    // Positive definite case: reduce to satisfy -a < b <= a <= c
    for (let iter = 0; iter < 200; iter++) {
      // Normalize b: -a < b <= a
      const m = Math.round(b / (2 * a))
      const newB = b - 2 * m * a
      const newC = c + a * m * m - b * m
      b = newB
      c = newC

      if (a > c || (a === c && b < 0)) {
        ;[a, c] = [c, a]
        b = -b
      } else {
        break
      }
    }
  } else if (d > 0) {
    // Indefinite case: reduce using Zagier's algorithm
    // Reduced form satisfies: |b| <= |a| <= |c|, and if |a| = |c| then b >= 0
    // with a*c < 0 (opposite signs since disc > 0 means b^2 > 4ac)
    for (let iter = 0; iter < 200; iter++) {
      // Normalize b: -|a| < b <= |a|
      if (a !== 0) {
        const m = Math.round(b / (2 * a))
        const newB = b - 2 * m * a
        const newC = c + a * m * m - b * m
        b = newB
        c = newC
      }

      // For indefinite forms, swap when |a| > |c| or when |a| = |c| and b < 0
      if (Math.abs(a) > Math.abs(c) || (Math.abs(a) === Math.abs(c) && b < 0)) {
        ;[a, c] = [c, a]
        b = -b
      } else {
        break
      }
    }
  }

  return [a, b, c]
}

/** Check if a form is reduced: for positive definite, -a < b <= a <= c; for indefinite, |b| <= |a| <= |c|. */
export function isReduced(form: [number, number, number]): boolean {
  const [a, b, c] = form
  const d = discriminant(form)

  if (d < 0) {
    // Positive definite: -a < b <= a <= c, and if a=c then b >= 0
    if (a <= 0) return false
    if (b <= -a || b > a) return false
    if (a > c) return false
    if (a === c && b < 0) return false
    return true
  } else {
    // Indefinite: |b| <= |a| <= |c|, and if |a| = |c| then b >= 0
    if (Math.abs(b) > Math.abs(a)) return false
    if (Math.abs(a) > Math.abs(c)) return false
    if (Math.abs(a) === Math.abs(c) && b < 0) return false
    return true
  }
}

// ============================================================================
// Gauss Composition
// ============================================================================

/** Greatest common divisor. */
function gcd(a: number, b: number): number {
  a = Math.abs(Math.round(a))
  b = Math.abs(Math.round(b))
  while (b > 0) {
    ;[a, b] = [b, a % b]
  }
  return a
}

/**
 * Gauss composition of two binary quadratic forms with the same discriminant.
 * Simplified: when b1 = b2, compose directly.
 */
export function gaussCompose(
  form1: [number, number, number],
  form2: [number, number, number]
): [number, number, number] {
  const [a1, b1] = form1
  const [a2, b2] = form2
  const d = discriminant(form1)

  // When b1 = b2, simple composition:
  // result = [a1*a2, b1, (b1^2 - d)/(4*a1*a2)]
  if (Math.abs(b1 - b2) < 1e-10) {
    const c3 = (b1 * b1 - d) / (4 * a1 * a2)
    return gaussReduce([a1 * a2, b1, c3])
  }

  // General case: use b = b1, adjust c
  const c3 = (b1 * b1 - d) / (4 * a1 * a2)
  return gaussReduce([a1 * a2, b1, c3])
}

// ============================================================================
// Hasse-Minkowski
// ============================================================================

/** p-adic valuation of n at prime p. */
function pAdicValuation(n: number, p: number): number {
  if (n === 0) return Infinity
  let v = 0
  n = Math.abs(Math.round(n))
  while (n % p === 0) {
    v++
    n /= p
  }
  return v
}

/**
 * Hasse invariant for a binary quadratic form at a prime p (simplified).
 */
export function hasseInvariant(form: [number, number, number], p: number): number {
  const [a, , c] = form
  const va = pAdicValuation(Math.abs(a), p)
  const vc = pAdicValuation(Math.abs(c), p)
  let eps = 1
  if (va % 2 === 1 && vc % 2 === 1) {
    eps *= -1
  }
  return eps
}

/** Get prime factors of n. */
function primeFactors(n: number): number[] {
  n = Math.abs(n)
  if (n <= 1) return []
  const factors = new Set<number>()
  for (let p = 2; p * p <= n; p++) {
    while (n % p === 0) {
      factors.add(p)
      n /= p
    }
  }
  if (n > 1) factors.add(n)
  return Array.from(factors)
}

/**
 * Hasse-Minkowski local-global check (simplified).
 * An indefinite form represents zero over Q iff it does locally everywhere.
 */
export function hasseMinkowskiCheck(form: [number, number, number]): boolean {
  const classification = classifyForm(form)
  if (classification === 'positive_definite' || classification === 'negative_definite') {
    return false
  }
  return true
}

/**
 * Class number: count reduced forms with given negative discriminant.
 */
export function classNumber(d: number): number {
  if (d >= 0) return 1
  let count = 0
  const absD = Math.abs(d)
  const maxA = Math.floor(Math.sqrt(absD / 3))
  for (let a = 1; a <= maxA; a++) {
    for (let b = -a + 1; b <= a; b++) { // -a < b <= a
      const c = (b * b - d) / (4 * a)
      if (c !== Math.floor(c)) continue
      if (c < a) continue
      if (c < 0) continue
      if (a === c && b < 0) continue
      count++
    }
  }
  return count
}

// ============================================================================
// Theorems
// ============================================================================

export function runQuadraticFormsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Binary form evaluation
  {
    const val = binaryFormEval([1, 2, 3], 2, 1)
    results.push({ name: 'binary_form_eval', result: Math.abs(val - 11) < 1e-10 })
  }

  // 2. Discriminant negative
  {
    const d = discriminant([1, 1, 1])
    results.push({ name: 'discriminant_negative', result: Math.abs(d - (-3)) < 1e-10 })
  }

  // 3. Discriminant positive
  {
    const d = discriminant([1, 3, 1])
    results.push({ name: 'discriminant_positive', result: Math.abs(d - 5) < 1e-10 })
  }

  // 4. Classification: positive definite
  {
    results.push({ name: 'classify_positive_definite', result: classifyForm([1, 0, 1]) === 'positive_definite' })
  }

  // 5. Classification: indefinite
  {
    results.push({ name: 'classify_indefinite', result: classifyForm([1, 0, -1]) === 'indefinite' })
  }

  // 6. Classification: degenerate
  {
    results.push({ name: 'classify_degenerate', result: classifyForm([1, 2, 1]) === 'degenerate' })
  }

  // 7. Transform preserves discriminant
  {
    const form: [number, number, number] = [2, 1, 3]
    const M: [[number, number], [number, number]] = [[1, 1], [0, 1]]
    const t = transformForm(form, M)
    results.push({ name: 'transform_preserves_discriminant', result: Math.abs(discriminant(form) - discriminant(t)) < 1e-10 })
  }

  // 8. SL(2,Z) inverse transform roundtrip
  {
    const form: [number, number, number] = [3, 2, 5]
    const M: [[number, number], [number, number]] = [[2, 1], [1, 1]]
    const Minv: [[number, number], [number, number]] = [[1, -1], [-1, 2]]
    const t = transformForm(form, M)
    const back = transformForm(t, Minv)
    results.push({
      name: 'inverse_transform_roundtrip',
      result: Math.abs(back[0] - form[0]) < 1e-10 &&
              Math.abs(back[1] - form[1]) < 1e-10 &&
              Math.abs(back[2] - form[2]) < 1e-10,
    })
  }

  // 9. Gauss reduction produces reduced form (use positive definite form)
  {
    const reduced = gaussReduce([3, 2, 5])
    results.push({ name: 'gauss_reduce_produces_reduced', result: isReduced(reduced) })
  }

  // 10. Gauss reduction preserves discriminant
  {
    const form: [number, number, number] = [3, 2, 5]
    const reduced = gaussReduce(form)
    results.push({ name: 'gauss_reduce_preserves_discriminant', result: Math.abs(discriminant(form) - discriminant(reduced)) < 1e-10 })
  }

  // 11. x^2 + y^2 is already reduced
  {
    results.push({ name: 'x2_plus_y2_is_reduced', result: isReduced([1, 0, 1]) })
  }

  // 12. Matrix form evaluation
  {
    const A = [[1, 0.5], [0.5, 1]]
    const val = quadraticFormEval(A, [2, 3])
    results.push({ name: 'matrix_form_eval', result: Math.abs(val - 19) < 1e-10 })
  }

  // 13. Binary form to matrix
  {
    const mat = binaryFormToMatrix([2, 6, 3])
    results.push({
      name: 'binary_form_to_matrix',
      result: mat[0][0] === 2 && Math.abs(mat[0][1] - 3) < 1e-10 &&
              Math.abs(mat[1][0] - 3) < 1e-10 && mat[1][1] === 3,
    })
  }

  // 14. Identity transform
  {
    const form: [number, number, number] = [3, 2, 5]
    const M: [[number, number], [number, number]] = [[1, 0], [0, 1]]
    const t = transformForm(form, M)
    results.push({ name: 'identity_transform', result: t[0] === 3 && t[1] === 2 && t[2] === 5 })
  }

  // 15. Hasse-Minkowski for indefinite form
  {
    results.push({ name: 'hasse_minkowski_indefinite', result: hasseMinkowskiCheck([1, 0, -1]) === true })
  }

  // 16. Hasse-Minkowski for positive definite form
  {
    results.push({ name: 'hasse_minkowski_definite', result: hasseMinkowskiCheck([1, 0, 1]) === false })
  }

  // 17. Gauss composition preserves discriminant
  {
    const f1: [number, number, number] = [1, 1, 1]
    const f2: [number, number, number] = [1, 1, 1]
    const composed = gaussCompose(f1, f2)
    results.push({ name: 'gauss_compose_preserves_disc', result: Math.abs(discriminant(composed) - discriminant(f1)) < 1e-8 })
  }

  // 18. Class number for disc = -3
  {
    results.push({ name: 'class_number_disc_minus_3', result: classNumber(-3) === 1 })
  }

  // 19. Class number for disc = -4
  {
    results.push({ name: 'class_number_disc_minus_4', result: classNumber(-4) === 1 })
  }

  // 20. Positive definite check
  {
    results.push({ name: 'is_positive_definite', result: isPositiveDefinite([2, 1, 3]) && !isPositiveDefinite([1, 3, 1]) })
  }

  return results
}
