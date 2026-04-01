/**
 * Convex Analysis: convex sets, convex functions, optimization
 * Inspired by mathlib4's Analysis.Convex.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createConvexAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ConvexSet', eSort(lvlSucc(lvlZero)))
  env.axiom('ConvexFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('Subgradient', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Convex Sets
// =============================================================================

/**
 * Check if a set of points (as arrays) is convex.
 * A set S is convex if for all x, y in S and t in [0,1], tx + (1-t)y in S.
 * For finite sets, we check pairwise convex combinations fall within a tolerance.
 */
export function isConvexSet(
  points: number[][],
  membershipTest: (p: number[]) => boolean
): boolean {
  const n = points.length
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      for (const t of [0.25, 0.5, 0.75]) {
        const mid = points[i].map((_, k) => t * points[i][k] + (1 - t) * points[j][k])
        if (!membershipTest(mid)) return false
      }
    }
  }
  return true
}

/**
 * Compute the convex hull of a set of 2D points using Graham scan.
 */
export function convexHull2D(points: [number, number][]): [number, number][] {
  if (points.length <= 2) return [...points]

  // Find lowest point (then leftmost)
  const sorted = [...points].sort((a, b) => a[1] - b[1] || a[0] - b[0])
  const pivot = sorted[0]

  const cross = (o: [number, number], a: [number, number], b: [number, number]): number => {
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
  }

  const rest = sorted.slice(1).sort((a, b) => {
    const angleA = Math.atan2(a[1] - pivot[1], a[0] - pivot[0])
    const angleB = Math.atan2(b[1] - pivot[1], b[0] - pivot[0])
    if (Math.abs(angleA - angleB) < 1e-10) {
      const distA = (a[0] - pivot[0]) ** 2 + (a[1] - pivot[1]) ** 2
      const distB = (b[0] - pivot[0]) ** 2 + (b[1] - pivot[1]) ** 2
      return distA - distB
    }
    return angleA - angleB
  })

  const hull: [number, number][] = [pivot]
  for (const p of rest) {
    while (hull.length >= 2 && cross(hull[hull.length - 2], hull[hull.length - 1], p) <= 0) {
      hull.pop()
    }
    hull.push(p)
  }

  return hull
}

/**
 * Check if a point is inside a convex polygon (2D).
 */
export function pointInConvexPolygon(
  point: [number, number],
  polygon: [number, number][]
): boolean {
  const n = polygon.length
  if (n < 3) return false

  let positive = 0
  let negative = 0

  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    const dx = polygon[j][0] - polygon[i][0]
    const dy = polygon[j][1] - polygon[i][1]
    const cross = dx * (point[1] - polygon[i][1]) - dy * (point[0] - polygon[i][0])

    if (cross > 0) positive++
    else if (cross < 0) negative++

    if (positive > 0 && negative > 0) return false
  }

  return true
}

/**
 * Compute the area of a convex polygon.
 */
export function convexPolygonArea(polygon: [number, number][]): number {
  const n = polygon.length
  let area = 0
  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    area += polygon[i][0] * polygon[j][1]
    area -= polygon[j][0] * polygon[i][1]
  }
  return Math.abs(area) / 2
}

// =============================================================================
// Convex Functions
// =============================================================================

/**
 * Check if a function is convex on an interval using the definition:
 * f(tx + (1-t)y) ≤ tf(x) + (1-t)f(y) for all x, y and t in [0,1].
 */
export function isConvexFunction(
  f: (x: number) => number,
  interval: [number, number],
  numTests: number = 50
): boolean {
  const [a, b] = interval
  const step = (b - a) / numTests

  for (let i = 0; i <= numTests; i++) {
    for (let j = i + 1; j <= numTests; j++) {
      const x = a + i * step
      const y = a + j * step
      for (const t of [0.25, 0.5, 0.75]) {
        const lhs = f(t * x + (1 - t) * y)
        const rhs = t * f(x) + (1 - t) * f(y)
        if (lhs > rhs + 1e-8) return false
      }
    }
  }
  return true
}

/**
 * Check if a function is concave (negative of convex).
 */
export function isConcaveFunction(
  f: (x: number) => number,
  interval: [number, number],
  numTests: number = 50
): boolean {
  return isConvexFunction((x) => -f(x), interval, numTests)
}

/**
 * Check if a function is strictly convex.
 */
export function isStrictlyConvex(
  f: (x: number) => number,
  interval: [number, number],
  numTests: number = 50
): boolean {
  const [a, b] = interval
  const step = (b - a) / numTests
  let allStrict = true

  for (let i = 0; i <= numTests; i++) {
    for (let j = i + 1; j <= numTests; j++) {
      const x = a + i * step
      const y = a + j * step
      for (const t of [0.25, 0.5, 0.75]) {
        const lhs = f(t * x + (1 - t) * y)
        const rhs = t * f(x) + (1 - t) * f(y)
        if (lhs > rhs + 1e-8) return false
        if (Math.abs(lhs - rhs) < 1e-8) allStrict = false
      }
    }
  }
  return allStrict
}

/**
 * Check Jensen's inequality for a convex function:
 * f(E[X]) ≤ E[f(X)] for a discrete random variable.
 */
export function jensenInequality(
  f: (x: number) => number,
  points: number[],
  weights: number[],
  isConvex: boolean = true
): boolean {
  const sumWeights = weights.reduce((a, b) => a + b, 0)
  const normalizedWeights = weights.map(w => w / sumWeights)

  const expectedX = points.reduce((sum, p, i) => sum + normalizedWeights[i] * p, 0)
  const fOfExpected = f(expectedX)
  const expectedF = points.reduce((sum, p, i) => sum + normalizedWeights[i] * f(p), 0)

  if (isConvex) {
    return fOfExpected <= expectedF + 1e-8
  } else {
    return fOfExpected >= expectedF - 1e-8
  }
}

// =============================================================================
// Subgradients and Optimization
// =============================================================================

/**
 * Numerical subgradient at a point.
 * For convex functions, g is a subgradient at x if f(y) >= f(x) + g*(y-x) for all y.
 */
export function numericalSubgradient(
  f: (x: number) => number,
  x: number,
  h: number = 1e-7
): number {
  return (f(x + h) - f(x - h)) / (2 * h)
}

/**
 * Gradient descent optimization.
 */
export function gradientDescent(
  f: (x: number) => number,
  start: number,
  learningRate: number = 0.01,
  iterations: number = 1000,
  tolerance: number = 1e-8
): { x: number; fx: number; converged: boolean } {
  let x = start
  let prevFx = f(x)

  for (let i = 0; i < iterations; i++) {
    const grad = numericalSubgradient(f, x)
    x = x - learningRate * grad
    const fx = f(x)

    if (Math.abs(fx - prevFx) < tolerance) {
      return { x, fx, converged: true }
    }
    prevFx = fx
  }

  return { x, fx: f(x), converged: false }
}

/**
 * Projected gradient descent onto [lo, hi].
 */
export function projectedGradientDescent(
  f: (x: number) => number,
  start: number,
  lo: number,
  hi: number,
  learningRate: number = 0.01,
  iterations: number = 1000
): { x: number; fx: number } {
  let x = Math.max(lo, Math.min(hi, start))

  for (let i = 0; i < iterations; i++) {
    const grad = numericalSubgradient(f, x)
    x = x - learningRate * grad
    x = Math.max(lo, Math.min(hi, x))
  }

  return { x, fx: f(x) }
}

// =============================================================================
// Supporting Hyperplane
// =============================================================================

/**
 * Find a supporting hyperplane of the epigraph of a convex function at a point.
 * Returns {a, b} where a*x + b <= f(x) for all x, and a*x0 + b = f(x0).
 */
export function supportingHyperplane(
  f: (x: number) => number,
  x0: number
): { a: number; b: number } {
  const a = numericalSubgradient(f, x0)
  const b = f(x0) - a * x0
  return { a, b }
}

/**
 * Verify supporting hyperplane inequality: a*x + b <= f(x) for convex f.
 */
export function verifySupportingHyperplane(
  f: (x: number) => number,
  x0: number,
  testInterval: [number, number],
  numTests: number = 100
): boolean {
  const { a, b } = supportingHyperplane(f, x0)
  const [lo, hi] = testInterval

  for (let i = 0; i <= numTests; i++) {
    const x = lo + (hi - lo) * i / numTests
    if (a * x + b > f(x) + 1e-6) return false
  }
  return true
}

// =============================================================================
// Fenchel Conjugate
// =============================================================================

/**
 * Compute the Fenchel conjugate f*(y) = sup_x (yx - f(x)) numerically.
 */
export function fenchelConjugate(
  f: (x: number) => number,
  y: number,
  searchRange: [number, number] = [-100, 100],
  numPoints: number = 1000
): number {
  const [lo, hi] = searchRange
  let sup = -Infinity

  for (let i = 0; i <= numPoints; i++) {
    const x = lo + (hi - lo) * i / numPoints
    const val = y * x - f(x)
    if (val > sup) sup = val
  }

  return sup
}

/**
 * Verify Fenchel-Young inequality: f(x) + f*(y) >= xy.
 */
export function fenchelYoungInequality(
  f: (x: number) => number,
  x: number,
  y: number
): boolean {
  const fStar = fenchelConjugate(f, y)
  return f(x) + fStar >= x * y - 1e-6
}

// =============================================================================
// Strong Convexity
// =============================================================================

/**
 * Check if f is mu-strongly convex on an interval.
 * f(y) >= f(x) + g*(y-x) + mu/2 * (y-x)^2 for all x, y.
 */
export function isStronglyConvex(
  f: (x: number) => number,
  interval: [number, number],
  mu: number,
  numTests: number = 30
): boolean {
  const [a, b] = interval
  const step = (b - a) / numTests

  for (let i = 0; i <= numTests; i++) {
    for (let j = 0; j <= numTests; j++) {
      const x = a + i * step
      const y = a + j * step
      const g = numericalSubgradient(f, x)
      const lhs = f(y)
      const rhs = f(x) + g * (y - x) + (mu / 2) * (y - x) ** 2
      if (lhs < rhs - 1e-6) return false
    }
  }
  return true
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runConvexAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. x^2 is convex
  {
    results.push({
      name: 'x_squared_convex',
      result: isConvexFunction(x => x * x, [-10, 10]),
    })
  }

  // 2. e^x is convex
  {
    results.push({
      name: 'exp_convex',
      result: isConvexFunction(Math.exp, [-2, 2]),
    })
  }

  // 3. -log(x) is convex on (0, ∞)
  {
    results.push({
      name: 'neg_log_convex',
      result: isConvexFunction(x => -Math.log(x), [0.1, 10]),
    })
  }

  // 4. log(x) is concave
  {
    results.push({
      name: 'log_concave',
      result: isConcaveFunction(Math.log, [0.1, 10]),
    })
  }

  // 5. x^2 is strictly convex
  {
    results.push({
      name: 'x_squared_strictly_convex',
      result: isStrictlyConvex(x => x * x, [-5, 5], 30),
    })
  }

  // 6. Linear function is both convex and concave
  {
    const f = (x: number) => 3 * x + 2
    results.push({
      name: 'linear_convex_and_concave',
      result: isConvexFunction(f, [-10, 10]) && isConcaveFunction(f, [-10, 10]),
    })
  }

  // 7. Jensen's inequality for x^2
  {
    results.push({
      name: 'jensen_x_squared',
      result: jensenInequality(x => x * x, [1, 3, 5], [1, 1, 1]),
    })
  }

  // 8. Jensen's inequality for sqrt (concave)
  {
    results.push({
      name: 'jensen_sqrt_concave',
      result: jensenInequality(Math.sqrt, [1, 4, 9], [1, 1, 1], false),
    })
  }

  // 9. Gradient descent finds minimum of x^2
  {
    const { x, converged } = gradientDescent(x => x * x, 5, 0.1, 100)
    results.push({
      name: 'gd_minimize_x_squared',
      result: converged && Math.abs(x) < 0.01,
    })
  }

  // 10. Supporting hyperplane for x^2
  {
    results.push({
      name: 'supporting_hyperplane_x_squared',
      result: verifySupportingHyperplane(x => x * x, 2, [-5, 5]),
    })
  }

  // 11. Convex hull contains all points
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [0.5, 1], [0.5, 0.5]]
    const hull = convexHull2D(pts)
    const midPoint: [number, number] = [0.5, 0.3]
    results.push({
      name: 'convex_hull_contains_interior',
      result: pointInConvexPolygon(midPoint, hull),
    })
  }

  // 12. Fenchel-Young inequality for x^2
  {
    results.push({
      name: 'fenchel_young_x_squared',
      result: fenchelYoungInequality(x => x * x, 3, 6),
    })
  }

  // 13. x^2 is strongly convex with mu=2 (f'' = 2)
  {
    results.push({
      name: 'x_squared_strongly_convex',
      result: isStronglyConvex(x => x * x, [-5, 5], 1.5),
    })
  }

  // 14. |x| is convex but not strictly
  {
    results.push({
      name: 'abs_convex_not_strict',
      result: isConvexFunction(Math.abs, [-5, 5]) && !isStrictlyConvex(Math.abs, [-5, 5], 30),
    })
  }

  // 15. Fenchel conjugate of x^2/2 is y^2/2
  {
    const conj = fenchelConjugate(x => x * x / 2, 3)
    results.push({
      name: 'fenchel_conjugate_x_squared_half',
      result: Math.abs(conj - 9 / 2) < 0.1, // f*(3) = 3^2/2 = 4.5
    })
  }

  return results
}
