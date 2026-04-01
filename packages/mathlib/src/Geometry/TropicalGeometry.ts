/**
 * Tropical Geometry: Tropical semiring, tropical curves, amoebas, Newton polygons.
 * Inspired by mathlib4's Geometry.Tropical.*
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

export function createTropicalGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('TropicalSemiring', eSort(lvlSucc(lvlZero)))
  env.axiom('TropicalCurve', eSort(lvlSucc(lvlZero)))
  env.axiom('NewtonPolygon', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Tropical Semiring (max-plus algebra)
// ============================================================================

/**
 * Tropical addition: a ⊕ b = max(a, b)
 */
export function tropicalAdd(a: number, b: number): number {
  return Math.max(a, b)
}

/**
 * Tropical multiplication: a ⊗ b = a + b
 */
export function tropicalMul(a: number, b: number): number {
  return a + b
}

/**
 * Tropical division: a ⊘ b = a - b
 */
export function tropicalDiv(a: number, b: number): number {
  return a - b
}

/**
 * Tropical power: a^⊗n = n * a
 */
export function tropicalPow(a: number, n: number): number {
  return n * a
}

/**
 * Tropical identity element (0 is mult identity, -∞ is add identity)
 */
export const TROPICAL_ZERO = -Infinity
export const TROPICAL_ONE = 0

// ============================================================================
// Tropical Polynomials
// ============================================================================

/**
 * A tropical monomial: c ⊗ x₁^a₁ ⊗ x₂^a₂ ⊗ ...
 * In classical: c + a₁x₁ + a₂x₂ + ...
 */
export interface TropicalMonomial {
  coefficient: number
  exponents: number[]
}

/**
 * Evaluate a tropical polynomial at a point.
 * p(x) = max_i (c_i + Σ_j a_{ij} * x_j)
 */
export function evalTropicalPoly(
  monomials: TropicalMonomial[],
  point: number[]
): number {
  let maxVal = -Infinity
  for (const m of monomials) {
    let val = m.coefficient
    for (let j = 0; j < m.exponents.length; j++) {
      val += m.exponents[j] * point[j]
    }
    maxVal = Math.max(maxVal, val)
  }
  return maxVal
}

/**
 * Find the tropical roots (corner locus) of a tropical polynomial.
 * A root occurs where two or more monomials achieve the maximum.
 */
export function tropicalRoots(
  monomials: TropicalMonomial[],
  range: [number, number] = [-5, 5],
  resolution: number = 200
): number[][] {
  const roots: number[][] = []
  const dim = monomials[0]?.exponents.length ?? 0

  if (dim === 1) {
    const dx = (range[1] - range[0]) / resolution
    for (let i = 0; i <= resolution; i++) {
      const x = range[0] + i * dx
      // Evaluate each monomial
      const vals = monomials.map(m => m.coefficient + m.exponents[0] * x)
      const maxVal = Math.max(...vals)
      const count = vals.filter(v => Math.abs(v - maxVal) < 1e-10).length
      if (count >= 2) {
        roots.push([x])
      }
    }
  } else if (dim === 2) {
    const dx = (range[1] - range[0]) / resolution
    for (let i = 0; i <= resolution; i++) {
      for (let j = 0; j <= resolution; j++) {
        const x = range[0] + i * dx
        const y = range[0] + j * dx
        const vals = monomials.map(m =>
          m.coefficient + m.exponents[0] * x + m.exponents[1] * y
        )
        const maxVal = Math.max(...vals)
        const count = vals.filter(v => Math.abs(v - maxVal) < 0.1).length
        if (count >= 2) {
          roots.push([x, y])
        }
      }
    }
  }

  return roots
}

// ============================================================================
// Newton Polygons
// ============================================================================

/**
 * Compute the convex hull of a set of 2D points (Graham scan).
 */
export function convexHull(points: number[][]): number[][] {
  if (points.length <= 2) return points

  // Sort by x, then y
  const sorted = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1])

  const cross = (O: number[], A: number[], B: number[]) =>
    (A[0] - O[0]) * (B[1] - O[1]) - (A[1] - O[1]) * (B[0] - O[0])

  // Lower hull
  const lower: number[][] = []
  for (const p of sorted) {
    while (lower.length >= 2 && cross(lower[lower.length - 2], lower[lower.length - 1], p) <= 0) {
      lower.pop()
    }
    lower.push(p)
  }

  // Upper hull
  const upper: number[][] = []
  for (const p of sorted.reverse()) {
    while (upper.length >= 2 && cross(upper[upper.length - 2], upper[upper.length - 1], p) <= 0) {
      upper.pop()
    }
    upper.push(p)
  }

  lower.pop()
  upper.pop()
  return lower.concat(upper)
}

/**
 * Compute the Newton polygon of a polynomial from its exponents.
 */
export function newtonPolygon(exponents: number[][]): number[][] {
  return convexHull(exponents)
}

/**
 * Compute the area of a polygon (shoelace formula).
 */
export function polygonArea(vertices: number[][]): number {
  const n = vertices.length
  if (n < 3) return 0
  let area = 0
  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    area += vertices[i][0] * vertices[j][1]
    area -= vertices[j][0] * vertices[i][1]
  }
  return Math.abs(area) / 2
}

/**
 * Pick's theorem: Area = Interior + Boundary/2 - 1
 * So Interior = Area - Boundary/2 + 1
 */
export function latticeInteriorPoints(area: number, boundaryPoints: number): number {
  return area - boundaryPoints / 2 + 1
}

// ============================================================================
// Tropical Curves
// ============================================================================

/**
 * A tropical curve in R^2 is the corner locus of a tropical polynomial
 * in two variables. It's a piecewise-linear graph.
 */
export interface TropicalCurve {
  monomials: TropicalMonomial[]
  vertices: number[][] // Vertices of the graph
  edges: [number, number][] // Edges (pairs of vertex indices)
}

/**
 * Compute a tropical curve from tropical monomials.
 */
export function computeTropicalCurve(
  monomials: TropicalMonomial[],
  resolution: number = 50
): TropicalCurve {
  const roots = tropicalRoots(monomials, [-5, 5], resolution)
  // The roots form the tropical curve
  // Cluster nearby roots into vertices
  const vertices: number[][] = []
  const edges: [number, number][] = []
  const clusterRadius = 0.5

  for (const root of roots) {
    let found = -1
    for (let i = 0; i < vertices.length; i++) {
      const d = Math.sqrt(
        (root[0] - vertices[i][0]) ** 2 + (root[1] - vertices[i][1]) ** 2
      )
      if (d < clusterRadius) {
        found = i
        break
      }
    }
    if (found === -1) {
      vertices.push(root)
    }
  }

  // Connect nearby vertices with edges
  for (let i = 0; i < vertices.length; i++) {
    for (let j = i + 1; j < vertices.length; j++) {
      const d = Math.sqrt(
        (vertices[i][0] - vertices[j][0]) ** 2 +
        (vertices[i][1] - vertices[j][1]) ** 2
      )
      if (d < 3) {
        edges.push([i, j])
      }
    }
  }

  return { monomials, vertices, edges }
}

/**
 * Compute the genus of a tropical curve from the graph.
 * g = E - V + 1 (cyclomatic number)
 */
export function tropicalCurveGenus(curve: TropicalCurve): number {
  return curve.edges.length - curve.vertices.length + 1
}

// ============================================================================
// Amoebas
// ============================================================================

/**
 * Compute the amoeba of a polynomial f(z_1, z_2).
 * Amoeba(f) = {(log|z_1|, log|z_2|) : f(z_1, z_2) = 0}
 * Approximated by sampling.
 */
export function computeAmoeba(
  f: (z1: number, z2: number) => number,
  nSamples: number = 1000
): number[][] {
  const points: number[][] = []

  for (let i = 0; i < nSamples; i++) {
    const theta1 = Math.random() * 2 * Math.PI
    const theta2 = Math.random() * 2 * Math.PI
    const r1 = Math.random() * 5 - 2.5
    const r2 = Math.random() * 5 - 2.5

    const z1 = Math.exp(r1) * Math.cos(theta1)
    const z2 = Math.exp(r2) * Math.cos(theta2)
    const val = f(z1, z2)

    if (Math.abs(val) < 0.5) {
      points.push([r1, r2])
    }
  }

  return points
}

// ============================================================================
// Theorems
// ============================================================================

export function runTropicalGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Tropical arithmetic
  {
    results.push({
      name: 'tropical_add_commutative',
      result: Math.abs(tropicalAdd(3, 5) - tropicalAdd(5, 3)) < 1e-10
    })
    results.push({
      name: 'tropical_add_result',
      result: tropicalAdd(3, 5) === 5
    })
    results.push({
      name: 'tropical_mul_result',
      result: tropicalMul(3, 5) === 8
    })
  }

  // 2. Tropical semiring identity
  {
    results.push({
      name: 'tropical_zero_identity',
      result: tropicalAdd(3, TROPICAL_ZERO) === 3
    })
    results.push({
      name: 'tropical_one_identity',
      result: tropicalMul(3, TROPICAL_ONE) === 3
    })
  }

  // 3. Tropical polynomial evaluation
  {
    // p(x) = max(0+x, 1+2x) = max(x, 1+2x)
    const monomials: TropicalMonomial[] = [
      { coefficient: 0, exponents: [1] },
      { coefficient: 1, exponents: [2] }
    ]
    results.push({
      name: 'tropical_poly_eval_x0',
      result: evalTropicalPoly(monomials, [0]) === 1 // max(0, 1) = 1
    })
    results.push({
      name: 'tropical_poly_eval_x2',
      result: evalTropicalPoly(monomials, [2]) === 5 // max(2, 5) = 5
    })
  }

  // 4. Tropical roots
  {
    const monomials: TropicalMonomial[] = [
      { coefficient: 0, exponents: [1] },
      { coefficient: 1, exponents: [2] }
    ]
    const roots = tropicalRoots(monomials, [-5, 5], 500)
    // Root at x=1 where x = 1+2x => x = 1, both give value 1
    results.push({
      name: 'tropical_root_exists',
      result: roots.length > 0
    })
  }

  // 5. Newton polygon
  {
    const exponents = [[0, 0], [2, 0], [0, 2], [1, 1]]
    const hull = newtonPolygon(exponents)
    results.push({
      name: 'newton_polygon_hull',
      result: hull.length >= 3 // At least a triangle
    })
    const area = polygonArea(hull)
    results.push({
      name: 'newton_polygon_area_positive',
      result: area > 0
    })
  }

  // 6. Convex hull of triangle
  {
    const triangle = [[0, 0], [1, 0], [0, 1]]
    const hull = convexHull(triangle)
    results.push({
      name: 'convex_hull_triangle',
      result: hull.length === 3
    })
    results.push({
      name: 'triangle_area',
      result: Math.abs(polygonArea(triangle) - 0.5) < 1e-10
    })
  }

  // 7. Tropical power
  {
    results.push({
      name: 'tropical_pow',
      result: tropicalPow(3, 4) === 12 // 3 ⊗^4 = 4*3 = 12
    })
  }

  // 8. Tropical curve
  {
    const monomials: TropicalMonomial[] = [
      { coefficient: 0, exponents: [2, 0] },
      { coefficient: 0, exponents: [0, 2] },
      { coefficient: 0, exponents: [1, 1] },
      { coefficient: 0, exponents: [0, 0] }
    ]
    const curve = computeTropicalCurve(monomials, 30)
    results.push({
      name: 'tropical_curve_has_vertices',
      result: curve.vertices.length > 0
    })
  }

  // 9. Pick's theorem for unit square
  {
    const square = [[0, 0], [1, 0], [1, 1], [0, 1]]
    const area = polygonArea(square)
    results.push({
      name: 'picks_theorem_square',
      result: Math.abs(latticeInteriorPoints(area, 4)) < 1e-10 // Interior = 1 - 2 + 1 = 0
    })
  }

  // 10. Tropical division
  {
    results.push({
      name: 'tropical_division',
      result: tropicalDiv(8, 3) === 5
    })
  }

  // 11. Environment check
  {
    const env = createTropicalGeometryEnv()
    results.push({
      name: 'env_has_TropicalSemiring',
      result: env.has('TropicalSemiring') && env.has('TropicalCurve') && env.has('NewtonPolygon')
    })
  }

  return results
}
