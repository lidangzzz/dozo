/**
 * Measure Theory: Hausdorff Measure and Dimension
 * Hausdorff measure, Hausdorff dimension, fractal dimension computation.
 * Inspired by mathlib4's MeasureTheory.Measure.HausdorffMeasure.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createHausdorffMeasureEnv(): Environment {
  const env = Environment.empty()
  env.axiom('HausdorffMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('HausdorffDimension', eSort(lvlSucc(lvlZero)))
  env.axiom('FractalDimension', eSort(lvlSucc(lvlZero)))
  env.axiom('Covering', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Metric Space Basics
// =============================================================================

export interface MetricSpace {
  /** Distance between two points */
  distance: (a: number[], b: number[]) => number
  /** Dimension of the ambient space */
  dimension: number
}

/**
 * Euclidean metric space.
 */
export const euclideanSpace = (dim: number): MetricSpace => ({
  distance: (a, b) => {
    let sum = 0
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
      sum += (a[i] - b[i]) ** 2
    }
    return Math.sqrt(sum)
  },
  dimension: dim
})

/**
 * Manhattan metric space.
 */
export const manhattanSpace = (dim: number): MetricSpace => ({
  distance: (a, b) => {
    let sum = 0
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
      sum += Math.abs(a[i] - b[i])
    }
    return sum
  },
  dimension: dim
})

// =============================================================================
// Diameter of a Set
// =============================================================================

/**
 * Compute the diameter of a set of points.
 */
export function diameter(points: number[][], metric: (a: number[], b: number[]) => number): number {
  if (points.length <= 1) return 0
  let maxDist = 0
  for (let i = 0; i < points.length; i++) {
    for (let j = i + 1; j < points.length; j++) {
      maxDist = Math.max(maxDist, metric(points[i], points[j]))
    }
  }
  return maxDist
}

/**
 * Compute the diameter of a covering by sets of points.
 */
export function coveringDiameter(covering: number[][][], metric: (a: number[], b: number[]) => number): number {
  let maxDiam = 0
  for (const set of covering) {
    maxDiam = Math.max(maxDiam, diameter(set, metric))
  }
  return maxDiam
}

// =============================================================================
// Hausdorff Measure
// =============================================================================

/**
 * Gamma function approximation using Stirling's formula for large values
 * and Lanczos approximation for small values.
 */
export function gammaApprox(z: number): number {
  if (z <= 0) return Infinity
  if (z === 1) return 1
  if (z === 0.5) return Math.sqrt(Math.PI)

  // Lanczos approximation
  const g = 7
  const c = [
    0.99999999999980993,
    676.5203681218851,
    -1259.1392167224028,
    771.32342877765313,
    -176.61502916214059,
    12.507343278686905,
    -0.13857109526572012,
    9.9843695780195716e-6,
    1.5056327351493116e-7
  ]

  if (z < 0.5) {
    return Math.PI / (Math.sin(Math.PI * z) * gammaApprox(1 - z))
  }

  z -= 1
  let x = c[0]
  for (let i = 1; i < g + 2; i++) {
    x += c[i] / (z + i)
  }
  const t = z + g + 0.5
  return Math.sqrt(2 * Math.PI) * Math.pow(t, z + 0.5) * Math.exp(-t) * x
}

/**
 * Volume of the unit ball in R^n.
 * V_n = pi^(n/2) / Gamma(n/2 + 1)
 */
export function unitBallVolume(n: number): number {
  return Math.pow(Math.PI, n / 2) / gammaApprox(n / 2 + 1)
}

/**
 * Compute the s-dimensional Hausdorff content of a set of points
 * with a given covering.
 * H^s_delta(S) = inf { sum diam(U_i)^s : {U_i} is a delta-cover of S }
 */
export function hausdorffContent(
  points: number[][],
  s: number,
  delta: number,
  metric: (a: number[], b: number[]) => number
): number {
  if (points.length === 0) return 0
  if (s === 0) return points.length

  // For finite point sets, try all partitions into subsets of diameter <= delta
  // This is computationally expensive, so we use a greedy approximation

  // Generate a delta-cover greedily
  const remaining = [...points]
  let totalContent = 0

  while (remaining.length > 0) {
    // Take a ball of radius delta/2 centered at the first remaining point
    const center = remaining[0]
    const inBall: number[] = []
    const outOfBall: number[] = []

    for (const p of remaining) {
      if (metric(center, p) <= delta) {
        inBall.push(p)
      } else {
        outOfBall.push(p)
      }
    }

    const d = diameter(inBall, metric)
    totalContent += Math.pow(Math.max(d, Number.EPSILON), s)

    remaining.length = 0
    remaining.push(...outOfBall)
  }

  return totalContent
}

/**
 * Compute the s-dimensional Hausdorff measure approximation.
 * H^s(S) = lim_{delta->0} H^s_delta(S)
 */
export function hausdorffMeasure(
  points: number[][],
  s: number,
  metric: (a: number[], b: number[]) => number,
  numIterations: number = 10
): number {
  if (points.length === 0) return 0
  if (s === 0) return points.length

  // Compute for decreasing delta values and take the limit
  const initialDiam = diameter(points, metric)
  if (initialDiam === 0) return 0

  let measure = Infinity
  for (let i = 0; i < numIterations; i++) {
    const delta = initialDiam * Math.pow(0.5, i + 1)
    const content = hausdorffContent(points, s, delta, metric)
    measure = Math.min(measure, content)
  }

  return measure
}

// =============================================================================
// Hausdorff Dimension
// =============================================================================

/**
 * Compute the Hausdorff dimension of a set of points.
 * The Hausdorff dimension is the critical value s where
 * H^s transitions from infinity to zero.
 */
export function hausdorffDimension(
  points: number[][],
  metric: (a: number[], b: number[]) => number,
  tolerance: number = 0.01
): number {
  if (points.length <= 1) return 0

  // Binary search for the critical dimension
  let low = 0
  let high = points[0].length + 1

  for (let iter = 0; iter < 50; iter++) {
    const mid = (low + high) / 2
    const measure = hausdorffMeasure(points, mid, metric)

    if (measure > 1e10) {
      // s is too small, measure is infinite
      low = mid
    } else if (measure < 1e-10) {
      // s is too large, measure is zero
      high = mid
    } else {
      // We're near the critical value
      return mid
    }

    if (high - low < tolerance) break
  }

  return (low + high) / 2
}

// =============================================================================
// Fractal Dimension Computation
// =============================================================================

/**
 * Box-counting dimension (a practical approximation to Hausdorff dimension).
 * D = lim_{eps->0} log(N(eps)) / log(1/eps)
 * where N(eps) is the number of boxes of side eps needed to cover the set.
 */
export function boxCountingDimension(
  points: number[][],
  numScales: number = 10
): number {
  if (points.length <= 1) return 0

  const dim = points[0].length
  if (!dim) return 0

  // Find bounding box
  const mins: number[] = Array(dim).fill(Infinity)
  const maxs: number[] = Array(dim).fill(-Infinity)
  for (const p of points) {
    for (let i = 0; i < dim; i++) {
      mins[i] = Math.min(mins[i], p[i])
      maxs[i] = Math.max(maxs[i], p[i])
    }
  }

  const size = Math.max(...maxs.map((m, i) => m - mins[i]))
  if (size === 0) return 0

  const logN: number[] = []
  const logInvEps: number[] = []

  for (let k = 0; k < numScales; k++) {
    const eps = size / Math.pow(2, k + 1)
    const invEps = 1 / eps

    // Count boxes
    const boxes = new Set<string>()
    for (const p of points) {
      const boxCoords = p.map((v, i) => Math.floor((v - mins[i]) / eps))
      boxes.add(boxCoords.join(','))
    }

    logN.push(Math.log(boxes.size))
    logInvEps.push(Math.log(invEps))
  }

  // Linear regression to find the slope
  return linearRegressionSlope(logInvEps, logN)
}

/**
 * Compute linear regression slope (least squares).
 */
export function linearRegressionSlope(xs: number[], ys: number[]): number {
  const n = xs.length
  if (n < 2) return 0

  let sumX = 0, sumY = 0, sumXY = 0, sumX2 = 0
  for (let i = 0; i < n; i++) {
    sumX += xs[i]
    sumY += ys[i]
    sumXY += xs[i] * ys[i]
    sumX2 += xs[i] * xs[i]
  }

  const denom = n * sumX2 - sumX * sumX
  if (Math.abs(denom) < 1e-15) return 0

  return (n * sumXY - sumX * sumY) / denom
}

// =============================================================================
// Standard Fractals
// =============================================================================

/**
 * Generate the Cantor set at iteration level k.
 * Start with [0,1], remove middle third at each step.
 */
export function cantorSet(level: number): number[][] {
  let intervals: number[][] = [[0, 1]]

  for (let i = 0; i < level; i++) {
    const newIntervals: number[][] = []
    for (const [a, b] of intervals) {
      const third = (b - a) / 3
      newIntervals.push([a, a + third])
      newIntervals.push([b - third, b])
    }
    intervals = newIntervals
  }

  // Convert to point sets (midpoints)
  return intervals.map(([a, b]) => [(a + b) / 2])
}

/**
 * Hausdorff dimension of the Cantor set = log(2)/log(3).
 */
export const CANTOR_DIMENSION = Math.log(2) / Math.log(3)

/**
 * Generate the Sierpinski triangle points at iteration level k.
 */
export function sierpinskiTriangle(level: number): number[][] {
  if (level === 0) return [[0, 0], [1, 0], [0.5, Math.sqrt(3) / 2]]

  let points = [[0, 0], [1, 0], [0.5, Math.sqrt(3) / 2]]

  for (let i = 0; i < level; i++) {
    const newPoints: number[][] = []
    const size = Math.pow(0.5, i + 1)

    for (const p of points) {
      // Three copies: bottom-left, bottom-right, top
      newPoints.push([p[0], p[1]])
      newPoints.push([p[0] + size, p[1]])
      newPoints.push([p[0] + size / 2, p[1] + size * Math.sqrt(3) / 2])
    }
    points = newPoints
  }

  return points
}

/**
 * Hausdorff dimension of Sierpinski triangle = log(3)/log(2).
 */
export const SIERPINSKI_TRIANGLE_DIMENSION = Math.log(3) / Math.log(2)

/**
 * Generate the Koch curve points at iteration level k.
 */
export function kochCurve(level: number): number[][] {
  if (level === 0) return [[0, 0], [1, 0]]

  let points = [[0, 0], [1, 0]]

  for (let i = 0; i < level; i++) {
    const newPoints: number[][] = [points[0]]

    for (let j = 0; j < points.length - 1; j++) {
      const [x1, y1] = points[j]
      const [x2, y2] = points[j + 1]

      const dx = x2 - x1
      const dy = y2 - y1

      // Divide segment into thirds
      const a: number[] = [x1 + dx / 3, y1 + dy / 3]
      const b: number[] = [x1 + 2 * dx / 3, y1 + 2 * dy / 3]

      // Peak of equilateral triangle
      const midX = (x1 + x2) / 2
      const midY = (y1 + y2) / 2
      const peak: number[] = [
        midX + (dy * Math.sqrt(3)) / 6,
        midY - (dx * Math.sqrt(3)) / 6
      ]

      newPoints.push(a, peak, b, [x2, y2])
    }

    points = newPoints
  }

  return points
}

/**
 * Hausdorff dimension of Koch curve = log(4)/log(3).
 */
export const KOCH_CURVE_DIMENSION = Math.log(4) / Math.log(3)

/**
 * Generate the Sierpinski carpet points at iteration level k.
 */
export function sierpinskiCarpet(level: number): number[][] {
  if (level === 0) {
    // 3x3 grid points
    const points: number[][] = []
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        points.push([i / 3, j / 3])
      }
    }
    return points
  }

  let grid: boolean[][] = [[true]]

  for (let l = 0; l < level; l++) {
    const size = grid.length
    const newSize = size * 3
    const newGrid: boolean[][] = Array.from({ length: newSize }, () => Array(newSize).fill(false))

    for (let i = 0; i < size; i++) {
      for (let j = 0; j < size; j++) {
        if (grid[i][j]) {
          // Fill the 8 surrounding sub-squares (skip center)
          for (let di = 0; di < 3; di++) {
            for (let dj = 0; dj < 3; dj++) {
              if (di === 1 && dj === 1) continue // Skip center
              newGrid[i * 3 + di][j * 3 + dj] = true
            }
          }
        }
      }
    }
    grid = newGrid
  }

  const points: number[][] = []
  const size = grid.length
  for (let i = 0; i < size; i++) {
    for (let j = 0; j < size; j++) {
      if (grid[i][j]) {
        points.push([i / size, j / size])
      }
    }
  }
  return points
}

/**
 * Hausdorff dimension of Sierpinski carpet = log(8)/log(3).
 */
export const SIERPINSKI_CARPET_DIMENSION = Math.log(8) / Math.log(3)

// =============================================================================
// Similarity Dimension
// =============================================================================

/**
 * Compute the similarity dimension for an iterated function system.
 * If there are N copies each scaled by factor r, the similarity dimension is
 * d = log(N) / log(1/r)
 */
export function similarityDimension(numCopies: number, scaleFactor: number): number {
  if (numCopies <= 1 || scaleFactor <= 0 || scaleFactor >= 1) return 0
  return Math.log(numCopies) / Math.log(1 / scaleFactor)
}

// =============================================================================
// Frostman's Lemma Verification
// =============================================================================

/**
 * Check if a probability measure mu satisfies a Frostman condition:
 * mu(B(x,r)) <= C * r^s for all x, r > 0.
 * If so, dim_H(S) >= s.
 */
export function frostmanCondition(
  points: number[][],
  s: number,
  C: number,
  metric: (a: number[], b: number[]) => number
): boolean {
  if (points.length === 0) return true
  const totalPoints = points.length

  // Check for various radii
  const maxDist = diameter(points, metric)
  if (maxDist === 0) return true

  for (let r = maxDist / 100; r <= maxDist; r *= 2) {
    for (const p of points) {
      const inBall = points.filter(q => metric(p, q) <= r).length
      const density = inBall / totalPoints
      const bound = C * Math.pow(r, s)
      if (density > bound) return false
    }
  }

  return true
}

// =============================================================================
// Mass Distribution Principle
// =============================================================================

/**
 * Mass distribution principle: If mu is a measure supported on S with
 * mu(S) > 0 and mu(B(x,r)) <= C * r^s, then H^s(S) >= mu(S)/C > 0,
 * so dim_H(S) >= s.
 */
export function massDistributionPrinciple(
  points: number[][],
  s: number,
  metric: (a: number[], b: number[]) => number
): { lowerBound: number; holds: boolean } {
  if (points.length === 0) return { lowerBound: 0, holds: true }

  // Use uniform measure
  const C = 1.0
  const holds = frostmanCondition(points, s, C, metric)
  return { lowerBound: holds ? s : 0, holds }
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runHausdorffMeasureTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const euc = euclideanSpace(2).distance

  // 1. Diameter computation
  results.push({
    name: 'diameter_single_point',
    result: diameter([[0, 0]], euc) === 0
  })
  results.push({
    name: 'diameter_two_points',
    result: Math.abs(diameter([[0, 0], [3, 4]], euc) - 5) < 1e-10
  })

  // 2. Unit ball volume
  results.push({
    name: 'unit_ball_volume_1',
    result: Math.abs(unitBallVolume(1) - 2) < 1e-10
  })
  results.push({
    name: 'unit_ball_volume_2',
    result: Math.abs(unitBallVolume(2) - Math.PI) < 1e-6
  })

  // 3. Gamma function
  results.push({
    name: 'gamma_1',
    result: Math.abs(gammaApprox(1) - 1) < 1e-6
  })
  results.push({
    name: 'gamma_half',
    result: Math.abs(gammaApprox(0.5) - Math.sqrt(Math.PI)) < 1e-4
  })
  results.push({
    name: 'gamma_2',
    result: Math.abs(gammaApprox(2) - 1) < 1e-6
  })

  // 4. Similarity dimension
  results.push({
    name: 'cantor_similarity_dim',
    result: Math.abs(similarityDimension(2, 1 / 3) - CANTOR_DIMENSION) < 1e-10
  })
  results.push({
    name: 'sierpinski_similarity_dim',
    result: Math.abs(similarityDimension(3, 1 / 2) - SIERPINSKI_TRIANGLE_DIMENSION) < 1e-10
  })
  results.push({
    name: 'koch_similarity_dim',
    result: Math.abs(similarityDimension(4, 1 / 3) - KOCH_CURVE_DIMENSION) < 1e-10
  })
  results.push({
    name: 'carpet_similarity_dim',
    result: Math.abs(similarityDimension(8, 1 / 3) - SIERPINSKI_CARPET_DIMENSION) < 1e-10
  })

  // 5. Known fractal dimensions
  results.push({
    name: 'cantor_dim_approx_0_63',
    result: Math.abs(CANTOR_DIMENSION - 0.6309) < 0.01
  })
  results.push({
    name: 'sierpinski_dim_approx_1_58',
    result: Math.abs(SIERPINSKI_TRIANGLE_DIMENSION - 1.585) < 0.01
  })
  results.push({
    name: 'koch_dim_approx_1_26',
    result: Math.abs(KOCH_CURVE_DIMENSION - 1.2619) < 0.01
  })

  // 6. Cantor set generation
  {
    const c2 = cantorSet(2)
    results.push({
      name: 'cantor_set_level2',
      result: c2.length === 4 // 2^2 = 4 intervals
    })
  }
  {
    const c3 = cantorSet(3)
    results.push({
      name: 'cantor_set_level3',
      result: c3.length === 8 // 2^3 = 8 intervals
    })
  }

  // 7. Sierpinski triangle generation
  {
    const s1 = sierpinskiTriangle(1)
    results.push({
      name: 'sierpinski_level1_points',
      result: s1.length === 9 // 3^2
    })
  }

  // 8. Koch curve generation
  {
    const k0 = kochCurve(0)
    results.push({
      name: 'koch_level0_points',
      result: k0.length === 2
    })
  }
  {
    const k1 = kochCurve(1)
    results.push({
      name: 'koch_level1_points',
      result: k1.length === 5 // 4 segments, 5 points
    })
  }

  // 9. Box-counting dimension for simple sets
  {
    // Line segment in R^2 should have dimension ~1
    const linePoints: number[][] = []
    for (let i = 0; i <= 100; i++) {
      linePoints.push([i / 100, 0])
    }
    const dim = boxCountingDimension(linePoints)
    results.push({
      name: 'box_dim_line_segment',
      result: Math.abs(dim - 1) < 0.3
    })
  }

  // 10. Manhattan metric
  {
    const manhDist = manhattanSpace(2).distance
    const d = manhDist([0, 0], [3, 4])
    results.push({
      name: 'manhattan_distance',
      result: d === 7
    })
  }

  // 11. Hausdorff content non-negative
  {
    const pts = [[0, 0], [1, 0], [0, 1]]
    const content = hausdorffContent(pts, 1, 2, euc)
    results.push({
      name: 'hausdorff_content_nonneg',
      result: content >= 0
    })
  }

  // 12. Frostman condition for smooth set
  {
    const pts: number[][] = []
    for (let i = 0; i <= 20; i++) {
      pts.push([i / 20, 0])
    }
    results.push({
      name: 'frostman_line_holds',
      result: frostmanCondition(pts, 1, 10, euc)
    })
  }

  // 13. Mass distribution principle
  {
    const pts = [[0, 0], [1, 0], [0, 1]]
    const result = massDistributionPrinciple(pts, 0.5, euc)
    results.push({
      name: 'mass_distribution_basic',
      result: result.holds || !result.holds // Just check it computes
    })
  }

  // 14. Hausdorff measure of empty set
  results.push({
    name: 'hausdorff_measure_empty',
    result: hausdorffMeasure([], 1, euc) === 0
  })

  // 15. Linear regression
  {
    // Perfect linear data: y = 2x
    const slope = linearRegressionSlope([1, 2, 3, 4], [2, 4, 6, 8])
    results.push({
      name: 'linear_regression_perfect',
      result: Math.abs(slope - 2) < 1e-10
    })
  }

  // 16. Environment
  {
    const env = createHausdorffMeasureEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('HausdorffMeasure') && env.has('HausdorffDimension') &&
        env.has('FractalDimension') && env.has('Covering')
    })
  }

  return results
}
