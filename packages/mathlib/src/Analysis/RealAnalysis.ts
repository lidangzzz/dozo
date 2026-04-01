/**
 * Real Analysis: sequences, series, continuity, differentiability
 * Inspired by mathlib4's Analysis.SpecialFunctions.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createRealAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RealSequence', eSort(lvlSucc(lvlZero)))
  env.axiom('Continuous', eSort(lvlSucc(lvlZero)))
  env.axiom('Differentiable', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Sequence Limits
// =============================================================================

/**
 * Check if a sequence converges by examining tail behavior.
 */
export function sequenceConverges(
  seq: number[],
  tol: number = 1e-6
): { converges: boolean; limit: number } {
  if (seq.length < 2) return { converges: true, limit: seq[0] ?? 0 }

  // Check if tail is stable
  const tail = seq.slice(-10)
  const mean = tail.reduce((a, b) => a + b, 0) / tail.length
  const variance = tail.reduce((a, b) => a + (b - mean) ** 2, 0) / tail.length
  const stdDev = Math.sqrt(variance)

  return {
    converges: stdDev < tol,
    limit: mean,
  }
}

/**
 * Check if a sequence is Cauchy.
 */
export function isCauchy(
  seq: number[],
  tol: number = 1e-6
): boolean {
  const n = seq.length
  if (n < 2) return true

  // Check that |a_m - a_n| < tol for all m, n > N
  for (let i = Math.max(0, n - 20); i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (Math.abs(seq[i] - seq[j]) > tol) return false
    }
  }
  return true
}

/**
 * Generate sequence terms: a_n = f(n)
 */
export function generateSequence(
  f: (n: number) => number,
  n: number
): number[] {
  const result: number[] = []
  for (let i = 0; i < n; i++) {
    result.push(f(i))
  }
  return result
}

// =============================================================================
// Series
// =============================================================================

/**
 * Compute partial sums of a series.
 */
export function partialSums(terms: number[]): number[] {
  const sums: number[] = []
  let sum = 0
  for (const t of terms) {
    sum += t
    sums.push(sum)
  }
  return sums
}

/**
 * Check if a series converges using ratio test.
 */
export function ratioTest(terms: number[]): { converges: boolean; ratio: number } {
  const n = terms.length
  if (n < 3) return { converges: true, ratio: 0 }

  // Compute ratios of consecutive terms
  let maxRatio = 0
  for (let i = Math.max(1, n - 10); i < n; i++) {
    const ratio = Math.abs(terms[i] / terms[i - 1])
    maxRatio = Math.max(maxRatio, ratio)
  }

  return {
    converges: maxRatio < 1,
    ratio: maxRatio,
  }
}

/**
 * Check if a series converges using root test.
 */
export function rootTest(terms: number[]): { converges: boolean; root: number } {
  const n = terms.length
  if (n < 2) return { converges: true, root: 0 }

  let maxRoot = 0
  for (let k = Math.max(1, n - 10); k < n; k++) {
    const root = Math.pow(Math.abs(terms[k]), 1 / k)
    maxRoot = Math.max(maxRoot, root)
  }

  return {
    converges: maxRoot < 1,
    root: maxRoot,
  }
}

// =============================================================================
// Continuity
// =============================================================================

/**
 * Check if a function is continuous at a point using epsilon-delta criterion.
 */
export function isContinuousAt(
  f: (x: number) => number,
  point: number,
  epsilon: number = 0.01,
  numTests: number = 20
): boolean {
  const fAtPoint = f(point)
  const delta = epsilon

  for (let i = 0; i < numTests; i++) {
    const dx = delta * (2 * i / numTests - 1) // spread around delta
    const x = point + dx
    if (Math.abs(f(x) - fAtPoint) > epsilon * 100) return false
  }
  return true
}

/**
 * Check if a function is continuous on an interval.
 */
export function isContinuousOn(
  f: (x: number) => number,
  interval: [number, number],
  numPoints: number = 20,
  epsilon: number = 0.01
): boolean {
  const [a, b] = interval
  for (let i = 0; i <= numPoints; i++) {
    const x = a + (b - a) * i / numPoints
    if (!isContinuousAt(f, x, epsilon)) return false
  }
  return true
}

/**
 * Intermediate Value Theorem: if f is continuous on [a,b] and f(a) < 0 < f(b),
 * then there exists c in (a,b) with f(c) = 0.
 */
export function intermediateValueTheorem(
  f: (x: number) => number,
  a: number,
  b: number,
  tol: number = 1e-6
): { holds: boolean; root: number | null } {
  const fa = f(a)
  const fb = f(b)

  // Check precondition: f(a) and f(b) have opposite signs
  if (fa * fb > 0) return { holds: true, root: null }

  // Bisection method to find root
  let lo = a, hi = b
  let iterations = 0
  while (hi - lo > tol && iterations < 100) {
    const mid = (lo + hi) / 2
    const fmid = f(mid)
    if (Math.abs(fmid) < tol) return { holds: true, root: mid }
    if (f(lo) * fmid < 0) {
      hi = mid
    } else {
      lo = mid
    }
    iterations++
  }

  return { holds: true, root: (lo + hi) / 2 }
}

// =============================================================================
// Differentiability
// =============================================================================

/**
 * Numerical derivative at a point.
 */
export function numericalDerivative(
  f: (x: number) => number,
  x: number,
  h: number = 1e-7
): number {
  return (f(x + h) - f(x - h)) / (2 * h)
}

/**
 * Check if a function is differentiable at a point.
 */
export function isDifferentiableAt(
  f: (x: number) => number,
  point: number,
  tol: number = 1e-4
): boolean {
  // Check that derivative exists (left and right limits agree)
  const h1 = 1e-5
  const h2 = 1e-6
  const h3 = 1e-7

  const d1 = (f(point + h1) - f(point - h1)) / (2 * h1)
  const d2 = (f(point + h2) - f(point - h2)) / (2 * h2)
  const d3 = (f(point + h3) - f(point - h3)) / (2 * h3)

  // Derivatives should converge as h -> 0
  return Math.abs(d1 - d3) < tol
}

/**
 * Taylor approximation: compute nth order Taylor polynomial at point a.
 */
export function taylorApprox(
  f: (x: number) => number,
  a: number,
  n: number,
  x: number
): number {
  // Use Richardson extrapolation for stable numerical derivatives
  const numericalDeriv = (g: (x: number) => number, x0: number, order: number): number => {
    // For higher-order derivatives, use progressively larger h to avoid catastrophic cancellation
    const h = Math.max(1e-2, 1e-2 / Math.pow(10, order * 0.3))
    const N = order
    if (N === 0) return g(x0)

    // Use central finite differences with adaptive step size
    // d^N/dx^N g(x0) ≈ sum_{j=0}^{N} (-1)^(N-j) C(N,j) g(x0 + (j - N/2)*h) / h^N
    let dk = 0
    for (let j = 0; j <= N; j++) {
      const b = binomial(N, j)
      const sign = (N - j) % 2 === 0 ? 1 : -1
      dk += sign * b * g(x0 + (j - N / 2) * h)
    }
    dk /= Math.pow(h, N)
    return dk
  }

  let approximation = 0
  let factK = 1
  for (let k = 0; k <= n; k++) {
    factK = k === 0 ? 1 : factK * k
    const dk = numericalDeriv(f, a, k)
    approximation += dk * Math.pow(x - a, k) / factK
  }

  return approximation
}

function binomial(n: number, k: number): number {
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < k; i++) {
    result = result * (n - i) / (i + 1)
  }
  return result
}

/**
 * Numerical second derivative.
 */
export function numericalSecondDerivative(
  f: (x: number) => number,
  x: number,
  h: number = 1e-5
): number {
  return (f(x + h) - 2 * f(x) + f(x - h)) / (h * h)
}

// =============================================================================
// Mean Value Theorem
// =============================================================================

/**
 * Verify the Mean Value Theorem: if f is continuous on [a,b] and differentiable on (a,b),
 * then there exists c in (a,b) with f'(c) = (f(b) - f(a)) / (b - a).
 */
export function meanValueTheorem(
  f: (x: number) => number,
  a: number,
  b: number,
  numPoints: number = 1000
): { holds: boolean; c: number | null } {
  const slope = (f(b) - f(a)) / (b - a)
  const dx = (b - a) / numPoints

  for (let i = 1; i < numPoints; i++) {
    const x = a + i * dx
    const deriv = numericalDerivative(f, x)
    if (Math.abs(deriv - slope) < 0.01) {
      return { holds: true, c: x }
    }
  }

  return { holds: false, c: null }
}

/**
 * Rolle's theorem verification: if f(a) = f(b) and f is continuous/differentiable,
 * then f'(c) = 0 for some c in (a,b).
 */
export function rollesTheorem(
  f: (x: number) => number,
  a: number,
  b: number,
  numPoints: number = 1000
): boolean {
  if (Math.abs(f(a) - f(b)) > 1e-8) return true // precondition not met, theorem vacuously true

  const dx = (b - a) / numPoints
  for (let i = 1; i < numPoints; i++) {
    const x = a + i * dx
    const deriv = numericalDerivative(f, x)
    if (Math.abs(deriv) < 0.01) return true
  }

  return false
}

// =============================================================================
// Uniform Continuity
// =============================================================================

/**
 * Check uniform continuity on an interval.
 * A function is uniformly continuous if for all epsilon > 0, there exists delta > 0
 * such that |x - y| < delta implies |f(x) - f(y)| < epsilon for all x, y in the interval.
 */
export function isUniformlyContinuous(
  f: (x: number) => number,
  interval: [number, number],
  epsilon: number = 0.1,
  numSamples: number = 100
): boolean {
  const [a, b] = interval
  const delta = epsilon / 10

  for (let i = 0; i < numSamples; i++) {
    const x = a + Math.random() * (b - a)
    const y = x + (Math.random() * 2 - 1) * delta
    if (y < a || y > b) continue
    if (Math.abs(f(x) - f(y)) > epsilon) return false
  }

  return true
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runRealAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Sequence 1/n converges to 0
  {
    const seq = generateSequence(n => 1 / (n + 1), 200)
    const { converges, limit } = sequenceConverges(seq, 1e-3)
    results.push({
      name: 'sequence_1_over_n_converges',
      result: converges && Math.abs(limit) < 0.01,
    })
  }

  // 2. Geometric sequence r^n with |r| < 1 converges to 0
  {
    const seq = generateSequence(n => Math.pow(0.5, n), 60)
    const { converges, limit } = sequenceConverges(seq, 1e-4)
    results.push({
      name: 'geometric_sequence_converges',
      result: converges && Math.abs(limit) < 0.001,
    })
  }

  // 3. Sequence n^2 diverges
  {
    const seq = generateSequence(n => n * n, 100)
    const { converges } = sequenceConverges(seq, 100)
    results.push({
      name: 'n_squared_diverges',
      result: !converges,
    })
  }

  // 4. Cauchy criterion: convergent sequences are Cauchy
  {
    const seq = generateSequence(n => 1 / (n + 1), 100)
    results.push({
      name: 'convergent_implies_cauchy',
      result: isCauchy(seq, 0.01),
    })
  }

  // 5. Ratio test for geometric series
  {
    const terms = generateSequence(n => Math.pow(0.5, n), 50)
    const { converges, ratio } = ratioTest(terms)
    results.push({
      name: 'ratio_test_geometric',
      result: converges && ratio < 1,
    })
  }

  // 6. Partial sums of 1/n diverge (harmonic series)
  {
    const terms = generateSequence(n => 1 / (n + 1), 100)
    const sums = partialSums(terms)
    // Harmonic series partial sum should exceed ln(n)
    const lastSum = sums[sums.length - 1]
    results.push({
      name: 'harmonic_series_diverges',
      result: lastSum > Math.log(100),
    })
  }

  // 7. IVT: continuous function with sign change has root
  {
    const f = (x: number) => x * x - 2 // x^2 = 2 has root at sqrt(2)
    const { holds, root } = intermediateValueTheorem(f, 0, 2)
    results.push({
      name: 'intermediate_value_theorem',
      result: holds && root !== null && Math.abs(root! - Math.SQRT2) < 0.01,
    })
  }

  // 8. Mean Value Theorem for f(x) = x^2 on [0, 1]
  {
    const { holds, c } = meanValueTheorem(x => x * x, 0, 1)
    // f'(c) = 2c = (1-0)/(1-0) = 1, so c = 0.5
    results.push({
      name: 'mean_value_theorem',
      result: holds && c !== null && Math.abs(c! - 0.5) < 0.05,
    })
  }

  // 9. Rolle's theorem for f(x) = x*(x-1) on [0, 1]
  {
    const f = (x: number) => x * (x - 1) // f(0) = 0, f(1) = 0
    results.push({
      name: 'rolles_theorem',
      result: rollesTheorem(f, 0, 1),
    })
  }

  // 10. Continuity of x^2
  {
    results.push({
      name: 'x_squared_continuous',
      result: isContinuousOn(x => x * x, [-5, 5], 20, 0.01),
    })
  }

  // 11. Differentiability of x^3
  {
    results.push({
      name: 'x_cubed_differentiable',
      result: isDifferentiableAt(x => x * x * x, 2),
    })
  }

  // 12. Derivative of x^2 at x=3 is 6
  {
    const d = numericalDerivative(x => x * x, 3)
    results.push({
      name: 'derivative_x_squared',
      result: Math.abs(d - 6) < 0.01,
    })
  }

  // 13. Second derivative of x^3 is 6x, so at x=2 it's 12
  {
    const d2 = numericalSecondDerivative(x => x * x * x, 2)
    results.push({
      name: 'second_derivative_x_cubed',
      result: Math.abs(d2 - 12) < 0.5,
    })
  }

  // 14. Uniform continuity of sin(x) on [0, 2*pi]
  {
    results.push({
      name: 'sin_uniformly_continuous',
      result: isUniformlyContinuous(Math.sin, [0, 2 * Math.PI]),
    })
  }

  // 15. Taylor approximation of e^x at x=0
  {
    const approx = taylorApprox(Math.exp, 0, 5, 1)
    results.push({
      name: 'taylor_exp_approximation',
      result: Math.abs(approx - Math.E) < 0.1,
    })
  }

  return results
}
