/**
 * Polynomial Algebra: arithmetic, GCD, interpolation, irreducibility
 * Inspired by mathlib4's Algebra.Polynomial.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createPolynomialEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Polynomial', eSort(lvlSucc(lvlZero)))
  env.axiom('PolynomialRing', eSort(lvlSucc(lvlZero)))
  env.axiom('Irreducible', eSort(lvlSucc(lvlZero)))
  return env
}

// Polynomial = coefficient array, index = degree, lowest degree first
// e.g., [1, 2, 3] represents 1 + 2x + 3x^2

/** Remove trailing zeros */
export function polyTrim(p: number[]): number[] {
  let i = p.length - 1
  while (i >= 0 && Math.abs(p[i]) < 1e-12) i--
  return p.slice(0, i + 1)
}

/** Degree of polynomial (-Infinity for zero polynomial) */
export function polyDegree(p: number[]): number {
  const t = polyTrim(p)
  if (t.length === 0) return -Infinity
  return t.length - 1
}

/** Leading coefficient */
export function polyLeadingCoeff(p: number[]): number {
  const t = polyTrim(p)
  if (t.length === 0) return 0
  return t[t.length - 1]
}

/** Add two polynomials */
export function polyAdd(a: number[], b: number[]): number[] {
  const len = Math.max(a.length, b.length)
  const result: number[] = new Array(len).fill(0)
  for (let i = 0; i < len; i++) {
    result[i] = (a[i] || 0) + (b[i] || 0)
  }
  return polyTrim(result)
}

/** Subtract two polynomials */
export function polySub(a: number[], b: number[]): number[] {
  const len = Math.max(a.length, b.length)
  const result: number[] = new Array(len).fill(0)
  for (let i = 0; i < len; i++) {
    result[i] = (a[i] || 0) - (b[i] || 0)
  }
  return polyTrim(result)
}

/** Multiply two polynomials */
export function polyMul(a: number[], b: number[]): number[] {
  if (a.length === 0 || b.length === 0) return []
  const result: number[] = new Array(a.length + b.length - 1).fill(0)
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) {
      result[i + j] += a[i] * b[j]
    }
  }
  return polyTrim(result)
}

/** Scalar multiply */
export function polyScale(s: number, p: number[]): number[] {
  return polyTrim(p.map(c => c * s))
}

/** Evaluate polynomial at a point */
export function polyEval(p: number[], x: number): number {
  let result = 0
  for (let i = p.length - 1; i >= 0; i--) {
    result = result * x + p[i]
  }
  return result
}

/** Derivative of polynomial */
export function polyDerivative(p: number[]): number[] {
  if (p.length <= 1) return []
  const result: number[] = []
  for (let i = 1; i < p.length; i++) {
    result.push(i * p[i])
  }
  return polyTrim(result)
}

/** Integral of polynomial (constant term = 0) */
export function polyIntegrate(p: number[]): number[] {
  if (p.length === 0) return []
  const result: number[] = [0]
  for (let i = 0; i < p.length; i++) {
    result.push(p[i] / (i + 1))
  }
  return polyTrim(result)
}

/** Polynomial division: returns {quotient, remainder} */
export function polyDiv(a: number[], b: number[]): { quotient: number[]; remainder: number[] } {
  const bt = polyTrim(b)
  if (bt.length === 0) throw new Error('Division by zero polynomial')

  let rem = [...polyTrim(a)]
  const bDeg = bt.length - 1
  const bLead = bt[bDeg]
  const qLen = Math.max(0, rem.length - bDeg)
  const quotient: number[] = new Array(qLen).fill(0)

  for (let i = qLen - 1; i >= 0; i--) {
    if (rem.length <= bDeg + i) continue
    const coeff = rem[bDeg + i] / bLead
    quotient[i] = coeff
    for (let j = 0; j <= bDeg; j++) {
      rem[i + j] -= coeff * bt[j]
    }
  }

  return { quotient: polyTrim(quotient), remainder: polyTrim(rem) }
}

/** Polynomial modulo */
export function polyMod(a: number[], b: number[]): number[] {
  return polyDiv(a, b).remainder
}

/** GCD of polynomials (Euclidean algorithm) */
export function polyGCD(a: number[], b: number[]): number[] {
  let p = polyTrim(a)
  let q = polyTrim(b)
  while (q.length > 0) {
    const r = polyMod(p, q)
    p = q
    q = r
  }
  // Make monic
  if (p.length > 0) {
    const lead = p[p.length - 1]
    p = p.map(c => c / lead)
  }
  return polyTrim(p)
}

/** Compose polynomials: p(q(x)) */
export function polyCompose(p: number[], q: number[]): number[] {
  let result: number[] = []
  for (let i = p.length - 1; i >= 0; i--) {
    result = polyAdd(polyMul(result, q), [p[i]])
  }
  return result
}

/** Build polynomial from roots: (x - r1)(x - r2)...(x - rn) */
export function polyFromRoots(roots: number[]): number[] {
  let result: number[] = [1]
  for (const r of roots) {
    result = polyMul(result, [-r, 1])
  }
  return result
}

/** Lagrange interpolation: given points, find interpolating polynomial */
export function lagrangeInterpolation(points: [number, number][]): number[] {
  let result: number[] = []
  for (let i = 0; i < points.length; i++) {
    const [xi, yi] = points[i]
    let basis: number[] = [1]
    for (let j = 0; j < points.length; j++) {
      if (i === j) continue
      const xj = points[j][0]
      const denom = xi - xj
      basis = polyMul(basis, [-xj / denom, 1 / denom])
    }
    result = polyAdd(result, polyScale(yi, basis))
  }
  return result
}

/** Taylor series of e^x, sin(x), cos(x) around x=0 */
export function taylorExp(n: number): number[] {
  const result: number[] = []
  let fact = 1
  for (let i = 0; i <= n; i++) {
    if (i > 0) fact *= i
    result.push(1 / fact)
  }
  return result
}

export function taylorSin(n: number): number[] {
  const result: number[] = []
  for (let i = 0; i <= n; i++) {
    if (i % 2 === 0) {
      result.push(0)
    } else {
      const k = (i - 1) / 2
      let fact = 1
      for (let j = 1; j <= i; j++) fact *= j
      result.push((k % 2 === 0 ? 1 : -1) / fact)
    }
  }
  return polyTrim(result)
}

export function taylorCos(n: number): number[] {
  const result: number[] = []
  for (let i = 0; i <= n; i++) {
    if (i % 2 === 1) {
      result.push(0)
    } else {
      const k = i / 2
      let fact = 1
      for (let j = 1; j <= i; j++) fact *= j
      result.push((k % 2 === 0 ? 1 : -1) / fact)
    }
  }
  return polyTrim(result)
}

/** Check if polynomial is irreducible over rationals (basic test for small degrees) */
export function isIrreducibleOverQ(p: number[]): boolean {
  const t = polyTrim(p)
  if (t.length === 0) return false
  if (t.length === 1) return false // constant
  if (t.length === 2) return true // linear always irreducible

  // Rational root test: check if any rational root exists
  const a0 = Math.abs(t[0])
  const an = Math.abs(t[t.length - 1])

  // Possible rational roots are ±(divisor of a0)/(divisor of an)
  const divisorsA0 = getDivisors(Math.round(a0))
  const divisorsAn = getDivisors(Math.round(an))

  for (const d0 of divisorsA0) {
    for (const dn of divisorsAn) {
      const r = d0 / dn
      if (Math.abs(polyEval(t, r)) < 1e-10) return false
      if (Math.abs(polyEval(t, -r)) < 1e-10) return false
    }
  }

  // For degree 2 or 3, no rational root means irreducible over Q
  if (t.length <= 4) return true

  // For higher degrees, this is a simplification
  return true
}

function getDivisors(n: number): number[] {
  if (n === 0) return [0]
  n = Math.abs(n)
  const result: number[] = []
  for (let i = 1; i <= n; i++) {
    if (n % i === 0) result.push(i)
  }
  return result
}

/** Check approximate equality of coefficient arrays */
function polyApproxEqual(a: number[], b: number[], eps: number = 1e-8): boolean {
  const ta = polyTrim(a)
  const tb = polyTrim(b)
  if (ta.length !== tb.length) return false
  for (let i = 0; i < ta.length; i++) {
    if (Math.abs(ta[i] - tb[i]) > eps) return false
  }
  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runPolynomialTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Addition is commutative
  const p1 = [1, 2, 3] // 1 + 2x + 3x^2
  const p2 = [4, 5]    // 4 + 5x
  results.push({
    name: 'poly_add_commutative',
    result: polyApproxEqual(polyAdd(p1, p2), polyAdd(p2, p1))
  })

  // Addition is associative
  const p3 = [7, 0, 1]
  results.push({
    name: 'poly_add_associative',
    result: polyApproxEqual(polyAdd(polyAdd(p1, p2), p3), polyAdd(p1, polyAdd(p2, p3)))
  })

  // Multiplication is commutative
  results.push({
    name: 'poly_mul_commutative',
    result: polyApproxEqual(polyMul(p1, p2), polyMul(p2, p1))
  })

  // Multiplication is associative
  results.push({
    name: 'poly_mul_associative',
    result: polyApproxEqual(
      polyMul(polyMul(p1, p2), p3),
      polyMul(p1, polyMul(p2, p3))
    )
  })

  // Distributivity: a * (b + c) = a*b + a*c
  results.push({
    name: 'poly_distributive',
    result: polyApproxEqual(
      polyMul(p1, polyAdd(p2, p3)),
      polyAdd(polyMul(p1, p2), polyMul(p1, p3))
    )
  })

  // Degree of product
  results.push({
    name: 'poly_degree_of_product',
    result: polyDegree(polyMul([1, 2], [3, 4, 5])) === 3 // deg 1 + deg 2 = deg 3
  })

  // Evaluation homomorphism: (f+g)(x) = f(x) + g(x)
  const x = 3.0
  results.push({
    name: 'poly_eval_add_homomorphism',
    result: Math.abs(polyEval(polyAdd(p1, p2), x) - (polyEval(p1, x) + polyEval(p2, x))) < 1e-10
  })

  // Evaluation homomorphism: (f*g)(x) = f(x) * g(x)
  results.push({
    name: 'poly_eval_mul_homomorphism',
    result: Math.abs(polyEval(polyMul(p1, p2), x) - (polyEval(p1, x) * polyEval(p2, x))) < 1e-10
  })

  // Derivative of x^n = n*x^(n-1)
  // x^3 = [0, 0, 0, 1], derivative = 3x^2 = [0, 0, 3]
  const xCubed = [0, 0, 0, 1]
  const derivXCubed = polyDerivative(xCubed)
  results.push({
    name: 'poly_derivative_of_x_n',
    result: polyApproxEqual(derivXCubed, [0, 0, 3])
  })

  // Factor theorem: p(a)=0 iff (x-a) divides p
  // (x-2)(x-3) = x^2 - 5x + 6 = [6, -5, 1]
  const p = [6, -5, 1]
  results.push({
    name: 'poly_factor_theorem_root_2',
    result: Math.abs(polyEval(p, 2)) < 1e-10
  })
  results.push({
    name: 'poly_factor_theorem_root_3',
    result: Math.abs(polyEval(p, 3)) < 1e-10
  })
  const { remainder } = polyDiv(p, [-2, 1]) // divide by (x-2)
  results.push({
    name: 'poly_factor_theorem_divides',
    result: polyApproxEqual(remainder, [])
  })

  // Lagrange interpolation
  const points: [number, number][] = [[0, 1], [1, 3], [2, 7]]
  const interp = lagrangeInterpolation(points)
  results.push({
    name: 'poly_lagrange_interpolation',
    result: points.every(([x, y]) => Math.abs(polyEval(interp, x) - y) < 1e-8)
  })

  // GCD: gcd(x^2 - 1, x - 1) = x - 1
  const gcd = polyGCD([-1, 0, 1], [-1, 1])
  results.push({
    name: 'poly_gcd_correct',
    result: polyApproxEqual(gcd, [-1, 1])
  })

  // polyFromRoots
  const fromRoots = polyFromRoots([1, 2, 3])
  results.push({
    name: 'poly_from_roots',
    result: Math.abs(polyEval(fromRoots, 1)) < 1e-10 &&
            Math.abs(polyEval(fromRoots, 2)) < 1e-10 &&
            Math.abs(polyEval(fromRoots, 3)) < 1e-10
  })

  // Composition: p(q(x)) where p = 1 + x^2, q = 1 + x
  // (1 + (1+x)^2) = 1 + 1 + 2x + x^2 = 2 + 2x + x^2
  const compP = [1, 0, 1]
  const compQ = [1, 1]
  const composed = polyCompose(compP, compQ)
  results.push({
    name: 'poly_compose_correct',
    result: polyApproxEqual(composed, [2, 2, 1])
  })

  // Irreducibility: x^2 + 1 is irreducible over Q
  results.push({
    name: 'poly_irreducible_x_squared_plus_1',
    result: isIrreducibleOverQ([1, 0, 1])
  })

  // x^2 - 1 is NOT irreducible (has roots ±1)
  results.push({
    name: 'poly_reducible_x_squared_minus_1',
    result: !isIrreducibleOverQ([-1, 0, 1])
  })

  // Taylor series: sin(0) = 0, cos(0) = 1, exp(0) = 1
  const sinCoeffs = taylorSin(10)
  const cosCoeffs = taylorCos(10)
  const expCoeffs = taylorExp(10)
  results.push({
    name: 'poly_taylor_sin_near_zero',
    result: Math.abs(polyEval(sinCoeffs, 0.1) - Math.sin(0.1)) < 1e-10
  })
  results.push({
    name: 'poly_taylor_cos_near_zero',
    result: Math.abs(polyEval(cosCoeffs, 0.1) - Math.cos(0.1)) < 1e-10
  })
  results.push({
    name: 'poly_taylor_exp_near_zero',
    result: Math.abs(polyEval(expCoeffs, 0.1) - Math.exp(0.1)) < 1e-10
  })

  // Integration is inverse of differentiation
  const orig = [3, 2, 1] // 3 + 2x + x^2
  const integrated = polyIntegrate(orig)
  const reintegrated = polyDerivative(integrated)
  results.push({
    name: 'poly_derivative_integral_inverse',
    result: polyApproxEqual(reintegrated, orig)
  })

  return results
}
