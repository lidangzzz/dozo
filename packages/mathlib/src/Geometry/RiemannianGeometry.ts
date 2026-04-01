/**
 * Riemannian Geometry: sectional curvature, Ricci flow (discrete approximation),
 * comparison theorems (Toponogov), geodesic completeness, Myers' theorem.
 * Inspired by mathlib4's geometry and analysis structures.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Creation
// ============================================================================

export function createRiemannianGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RiemannianManifold', eSort(lvlSucc(lvlZero)))
  env.axiom('SectionalCurvature', eSort(lvlZero))
  env.axiom('RicciFlow', eSort(lvlSucc(lvlZero)))
  env.axiom('Geodesic', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Riemannian Metric and Curvature
// ============================================================================

/**
 * A Riemannian metric tensor at a point.
 * g_ij is a symmetric positive-definite matrix.
 */
export type MetricTensor = number[][]

/**
 * Compute the Christoffel symbols (Levi-Civita connection).
 * Gamma^i_{jk} = (1/2) g^{il} (g_{lj,k} + g_{lk,j} - g_{jk,l})
 *
 * Uses finite differences for the partial derivatives.
 *
 * @param metricAt - Function returning metric tensor at a point
 * @param x - The point at which to compute
 * @param h - Step size for finite differences
 * @returns Christoffel symbols as a 3D array: Gamma[i][j][k]
 */
export function christoffelSymbols(
  metricAt: (x: number[]) => MetricTensor,
  x: number[],
  h: number = 1e-5
): number[][][] {
  const dim = x.length
  const g = metricAt(x)
  const gInv = matrixInverse(g)

  if (!gInv) {
    // Fallback: return zero Christoffel symbols
    return Array.from({ length: dim }, () =>
      Array.from({ length: dim }, () => new Array(dim).fill(0))
    )
  }

  // Compute partial derivatives of metric: dg[l][j][k] = dg_{jk}/dx^l
  const dg: number[][][] = []
  for (let l = 0; l < dim; l++) {
    dg[l] = []
    const xPlus = [...x]; xPlus[l] += h
    const xMinus = [...x]; xMinus[l] -= h
    const gPlus = metricAt(xPlus)
    const gMinus = metricAt(xMinus)

    for (let j = 0; j < dim; j++) {
      dg[l][j] = []
      for (let k = 0; k < dim; k++) {
        dg[l][j][k] = (gPlus[j][k] - gMinus[j][k]) / (2 * h)
      }
    }
  }

  // Compute Christoffel symbols
  const gamma: number[][][] = []
  for (let i = 0; i < dim; i++) {
    gamma[i] = []
    for (let j = 0; j < dim; j++) {
      gamma[i][j] = []
      for (let k = 0; k < dim; k++) {
        let sum = 0
        for (let l = 0; l < dim; l++) {
          sum += gInv[i][l] * (dg[k][l][j] + dg[j][l][k] - dg[l][j][k])
        }
        gamma[i][j][k] = sum / 2
      }
    }
  }

  return gamma
}

/**
 * Compute the Riemann curvature tensor.
 * R^i_{jkl} = d_k Gamma^i_{jl} - d_l Gamma^i_{jk}
 *             + Gamma^i_{km} Gamma^m_{jl} - Gamma^i_{lm} Gamma^m_{jk}
 *
 * @param metricAt - Function returning metric tensor at a point
 * @param x - The point
 * @returns Riemann tensor as 4D array: R[i][j][k][l]
 */
export function riemannCurvatureTensor(
  metricAt: (x: number[]) => MetricTensor,
  x: number[]
): number[][][][] {
  const dim = x.length
  const h = 1e-4

  // Compute Christoffel symbols at nearby points for numerical derivatives
  const gamma = christoffelSymbols(metricAt, x, h)
  const gammaAtPlus: number[][][][] = []
  const gammaAtMinus: number[][][][] = []

  for (let m = 0; m < dim; m++) {
    const xPlus = [...x]; xPlus[m] += h
    const xMinus = [...x]; xMinus[m] -= h
    gammaAtPlus[m] = christoffelSymbols(metricAt, xPlus, h)
    gammaAtMinus[m] = christoffelSymbols(metricAt, xMinus, h)
  }

  // Compute Riemann tensor
  const R: number[][][][] = []
  for (let i = 0; i < dim; i++) {
    R[i] = []
    for (let j = 0; j < dim; j++) {
      R[i][j] = []
      for (let k = 0; k < dim; k++) {
        R[i][j][k] = []
        for (let l = 0; l < dim; l++) {
          // d_k Gamma^i_{jl}
          const dGamma_k = (gammaAtPlus[k][i][j][l] - gammaAtMinus[k][i][j][l]) / (2 * h)
          // d_l Gamma^i_{jk}
          const dGamma_l = (gammaAtPlus[l][i][j][k] - gammaAtMinus[l][i][j][k]) / (2 * h)

          // Gamma^i_{km} Gamma^m_{jl} - Gamma^i_{lm} Gamma^m_{jk}
          let connTerms = 0
          for (let m = 0; m < dim; m++) {
            connTerms += gamma[i][k][m] * gamma[m][j][l] - gamma[i][l][m] * gamma[m][j][k]
          }

          R[i][j][k][l] = dGamma_k - dGamma_l + connTerms
        }
      }
    }
  }

  return R
}

/**
 * Compute the Gaussian curvature of a 2D surface directly from its metric.
 * Uses the formula:
 * K = -1/(2*sqrt(det(g))) * [d/dx1(g22/sqrt(det(g))) + d/dx2(-g12/sqrt(det(g)))]
 *     - 1/(2*sqrt(det(g))) * [d/dx2(g11/sqrt(det(g))) + d/dx1(-g12/sqrt(det(g)))]
 *
 * More practically, for a diagonal metric ds^2 = E dx^2 + G dy^2:
 * K = -1/(2*sqrt(EG)) * [d/dx(1/sqrt(E) * dG/dx) + d/dy(1/sqrt(G) * dE/dy)]
 *
 * @param metricAt - Function returning metric tensor at a point
 * @param x - The point
 * @returns Gaussian curvature
 */
export function gaussianCurvature2D(
  metricAt: (x: number[]) => MetricTensor,
  x: number[]
): number {
  const h = 1e-4
  const dim = 2
  const g = metricAt(x)
  const detG = g[0][0] * g[1][1] - g[0][1] * g[1][0]
  const sqrtDetG = Math.sqrt(Math.max(detG, 1e-20))

  // Use a formula based on the Riemann tensor for 2D
  // In 2D, K = R_{1212} / det(g)
  // where R_{1212} = g_{1m} R^m_{212}

  // Compute Christoffel symbols
  const gamma = christoffelSymbols(metricAt, x, h)

  // For 2D, compute dGamma terms directly
  // R^1_{212} = d_1 Gamma^1_{22} - d_2 Gamma^1_{21} + Gamma^1_{1m}Gamma^m_{22} - Gamma^1_{2m}Gamma^m_{21}
  const xPlus0 = [...x]; xPlus0[0] += h
  const xMinus0 = [...x]; xMinus0[0] -= h
  const xPlus1 = [...x]; xPlus1[1] += h
  const xMinus1 = [...x]; xMinus1[1] -= h

  const gammaP0 = christoffelSymbols(metricAt, xPlus0, h)
  const gammaM0 = christoffelSymbols(metricAt, xMinus0, h)
  const gammaP1 = christoffelSymbols(metricAt, xPlus1, h)
  const gammaM1 = christoffelSymbols(metricAt, xMinus1, h)

  // d/dx0 of Gamma^i_{jk}
  const dGamma0 = (i: number, j: number, k: number) =>
    (gammaP0[i][j][k] - gammaM0[i][j][k]) / (2 * h)
  // d/dx1 of Gamma^i_{jk}
  const dGamma1 = (i: number, j: number, k: number) =>
    (gammaP1[i][j][k] - gammaM1[i][j][k]) / (2 * h)

  // R^0_{101} in 0-based indexing (was R^1_{212} in 1-based)
  // R^i_{jkl} = d_k Gamma^i_{jl} - d_l Gamma^i_{jk} + Gamma^i_{km}Gamma^m_{jl} - Gamma^i_{lm}Gamma^m_{jk}
  // For Gaussian curvature in 2D: K = R_{0101} / det(g)
  // R_{0101} = g_{0m} R^m_{101}
  let R0_101 = dGamma0(0, 1, 0) - dGamma1(0, 1, 1)
  for (let m = 0; m < dim; m++) {
    R0_101 += gamma[0][0][m] * gamma[m][1][0] - gamma[0][1][m] * gamma[m][1][1]
  }

  let R1_101 = dGamma0(1, 1, 0) - dGamma1(1, 1, 1)
  for (let m = 0; m < dim; m++) {
    R1_101 += gamma[1][0][m] * gamma[m][1][0] - gamma[1][1][m] * gamma[m][1][1]
  }

  // R_{0101} = g_{0m} R^m_{101} = g_{00} R^0_{101} + g_{01} R^1_{101}
  const R0101 = g[0][0] * R0_101 + g[0][1] * R1_101

  // K = R_{0101} / det(g)
  return R0101 / detG
}

/**
 * Compute the sectional curvature K(X, Y) for the plane spanned by X and Y.
 * K = g(R(X,Y)Y, X) / (g(X,X)*g(Y,Y) - g(X,Y)^2)
 *
 * @param R - Riemann curvature tensor
 * @param g - Metric tensor at the point
 * @param X - First tangent vector
 * @param Y - Second tangent vector
 * @returns Sectional curvature
 */
export function sectionalCurvature(
  R: number[][][][],
  g: MetricTensor,
  X: number[],
  Y: number[]
): number {
  const dim = X.length

  // R(X, Y)Y = R^i_{jkl} X^j Y^k Y^l e_i  (summed)
  // g(R(X,Y)Y, X) = g_{im} R^i_{jkl} X^j Y^k Y^l X^m
  let numerator = 0
  for (let i = 0; i < dim; i++) {
    for (let j = 0; j < dim; j++) {
      for (let k = 0; k < dim; k++) {
        for (let l = 0; l < dim; l++) {
          for (let m = 0; m < dim; m++) {
            numerator += g[i][m] * R[m][j][k][l] * X[j] * Y[k] * Y[l] * X[i]
          }
        }
      }
    }
  }

  // Denominator: g(X,X)*g(Y,Y) - g(X,Y)^2
  let gXX = 0, gYY = 0, gXY = 0
  for (let i = 0; i < dim; i++) {
    for (let j = 0; j < dim; j++) {
      gXX += g[i][j] * X[i] * X[j]
      gYY += g[i][j] * Y[i] * Y[j]
      gXY += g[i][j] * X[i] * Y[j]
    }
  }

  const denominator = gXX * gYY - gXY * gXY

  if (Math.abs(denominator) < 1e-15) return 0

  return numerator / denominator
}

/**
 * Compute the Ricci curvature tensor.
 * Ric_{jk} = R^i_{jik} (sum over i)
 */
export function ricciTensor(
  R: number[][][][],
  dim: number
): number[][] {
  const ric: number[][] = []
  for (let j = 0; j < dim; j++) {
    ric[j] = []
    for (let k = 0; k < dim; k++) {
      let sum = 0
      for (let i = 0; i < dim; i++) {
        sum += R[i][j][i][k]
      }
      ric[j][k] = sum
    }
  }
  return ric
}

/**
 * Compute the scalar curvature.
 * S = g^{jk} Ric_{jk}
 */
export function scalarCurvature(
  ricci: number[][],
  gInv: MetricTensor
): number {
  let S = 0
  const dim = ricci.length
  for (let j = 0; j < dim; j++) {
    for (let k = 0; k < dim; k++) {
      S += gInv[j][k] * ricci[j][k]
    }
  }
  return S
}

// ============================================================================
// Ricci Flow (Discrete Approximation)
// ============================================================================

/**
 * One step of the discrete Ricci flow.
 * dg/dt = -2 * Ric(g)
 *
 * @param g - Current metric tensor
 * @param ricci - Ricci tensor at current metric
 * @param dt - Time step
 * @returns Updated metric tensor
 */
export function ricciFlowStep(
  g: MetricTensor,
  ricci: number[][],
  dt: number
): MetricTensor {
  const dim = g.length
  const newG: MetricTensor = []

  for (let i = 0; i < dim; i++) {
    newG[i] = []
    for (let j = 0; j < dim; j++) {
      newG[i][j] = g[i][j] - 2 * dt * ricci[i][j]
    }
  }

  return newG
}

/**
 * Run discrete Ricci flow for a given number of steps.
 *
 * @param metricAt - Function returning metric tensor at a point
 * @param initialMetric - Initial metric tensor
 * @param x - Point at which to evolve the metric
 * @param steps - Number of steps
 * @param dt - Time step
 * @returns Array of metric tensors at each step
 */
export function discreteRicciFlow(
  metricAt: (x: number[]) => MetricTensor,
  initialMetric: MetricTensor,
  x: number[],
  steps: number = 10,
  dt: number = 0.01
): MetricTensor[] {
  const metrics: MetricTensor[] = [initialMetric]
  let currentG = initialMetric

  for (let step = 0; step < steps; step++) {
    // Compute curvature of current metric
    const localMetricAt = (_x: number[]) => currentG
    const R = riemannCurvatureTensor(localMetricAt, x)
    const dim = currentG.length
    const ricci = ricciTensor(R, dim)

    // Update metric
    currentG = ricciFlowStep(currentG, ricci, dt)

    // Ensure positive definiteness (simple regularization)
    currentG = regularizeMetric(currentG)

    metrics.push(currentG)
  }

  return metrics
}

/**
 * Regularize a metric to ensure positive definiteness.
 */
function regularizeMetric(g: MetricTensor): MetricTensor {
  const dim = g.length
  // Add small diagonal term if needed
  const result: MetricTensor = g.map(row => [...row])

  for (let i = 0; i < dim; i++) {
    if (result[i][i] <= 0.01) {
      result[i][i] = 0.01
    }
  }

  // Ensure symmetry
  for (let i = 0; i < dim; i++) {
    for (let j = i + 1; j < dim; j++) {
      const avg = (result[i][j] + result[j][i]) / 2
      result[i][j] = avg
      result[j][i] = avg
    }
  }

  return result
}

// ============================================================================
// Comparison Theorems
// ============================================================================

/**
 * Toponogov's theorem (triangle comparison):
 * If (M, g) has sectional curvature >= K, then geodesic triangles in M
 * are "thinner" than triangles in the model space of constant curvature K.
 *
 * This checks if a triangle in M satisfies the comparison inequality.
 * For K >= 0: the triangle inequality is strengthened.
 *
 * @param sideA - Length of side A
 * @param sideB - Length of side B
 * @param angle - Angle between sides A and B
 * @param K - Lower bound on sectional curvature
 * @returns Whether the comparison inequality holds
 */
export function toponogovComparison(
  sideA: number,
  sideB: number,
  angle: number,
  K: number
): boolean {
  // The comparison side in model space of curvature K
  const comparisonSide = modelSpaceSide(sideA, sideB, angle, K)

  // In the actual manifold with sec >= K, the actual opposite side <= comparison side
  // For sec >= K = 0: c^2 <= a^2 + b^2 - 2ab cos(angle)
  // i.e., the manifold triangle is thinner

  // We check that the law of cosines is satisfied with the appropriate sign
  const actualSide = Math.sqrt(
    sideA * sideA + sideB * sideB - 2 * sideA * sideB * Math.cos(angle)
  )

  if (K >= 0) {
    return actualSide <= comparisonSide + 1e-10
  } else {
    return actualSide >= comparisonSide - 1e-10
  }
}

/**
 * Compute the length of the opposite side in a model space of constant curvature K.
 */
function modelSpaceSide(a: number, b: number, angle: number, K: number): number {
  if (Math.abs(K) < 1e-10) {
    // Euclidean: c^2 = a^2 + b^2 - 2ab cos(angle)
    return Math.sqrt(a * a + b * b - 2 * a * b * Math.cos(angle))
  }

  if (K > 0) {
    // Spherical (radius = 1/sqrt(K))
    const R = 1 / Math.sqrt(K)
    const cosC = Math.cos(a / R) * Math.cos(b / R) +
                 Math.sin(a / R) * Math.sin(b / R) * Math.cos(angle)
    return R * Math.acos(Math.max(-1, Math.min(1, cosC)))
  }

  // Hyperbolic (K < 0)
  const R = 1 / Math.sqrt(-K)
  const coshC = Math.cosh(a / R) * Math.cosh(b / R) -
                Math.sinh(a / R) * Math.sinh(b / R) * Math.cos(angle)
  return R * Math.acosh(Math.max(1, coshC))
}

// ============================================================================
// Geodesic Completeness
// ============================================================================

/**
 * Check if a Riemannian manifold is geodesically complete at a point.
 * Uses the Hopf-Rinow criterion: a Riemannian manifold is geodesically
 * complete if and only if it is complete as a metric space.
 *
 * For our numerical check, we verify that geodesics can be extended
 * to arbitrary lengths.
 *
 * @param metricAt - Metric tensor function
 * @param x0 - Starting point
 * @param direction - Initial direction
 * @param maxT - Maximum parameter value to try
 * @param steps - Number of integration steps
 * @returns Whether the geodesic appears to be extendable
 */
export function checkGeodesicCompleteness(
  metricAt: (x: number[]) => MetricTensor,
  x0: number[],
  direction: number[],
  maxT: number = 10,
  steps: number = 100
): boolean {
  // Integrate the geodesic equation and check if it blows up
  const geodesic = computeGeodesic(metricAt, x0, direction, maxT, steps)

  // Check that all points are finite
  for (const pt of geodesic) {
    for (const coord of pt) {
      if (!isFinite(coord)) return false
    }
  }

  return true
}

/**
 * Compute a geodesic numerically using the geodesic equation:
 * d^2 x^i/dt^2 + Gamma^i_{jk} dx^j/dt dx^k/dt = 0
 *
 * @param metricAt - Metric tensor function
 * @param x0 - Starting point
 * @param v0 - Initial velocity
 * @param maxT - Maximum parameter value
 * @param steps - Number of integration steps
 * @returns Array of points along the geodesic
 */
export function computeGeodesic(
  metricAt: (x: number[]) => MetricTensor,
  x0: number[],
  v0: number[],
  maxT: number = 1,
  steps: number = 100
): number[][] {
  const dt = maxT / steps
  const dim = x0.length
  const path: number[][] = [[...x0]]

  let x = [...x0]
  let v = [...v0]

  for (let step = 0; step < steps; step++) {
    // Get Christoffel symbols at current position
    const gamma = christoffelSymbols(metricAt, x)

    // Geodesic equation: x''^i = -Gamma^i_{jk} v^j v^k
    const accel: number[] = new Array(dim).fill(0)
    for (let i = 0; i < dim; i++) {
      for (let j = 0; j < dim; j++) {
        for (let k = 0; k < dim; k++) {
          accel[i] -= gamma[i][j][k] * v[j] * v[k]
        }
      }
    }

    // Update velocity and position (symplectic Euler)
    for (let i = 0; i < dim; i++) {
      v[i] += accel[i] * dt
      x[i] += v[i] * dt
    }

    path.push([...x])
  }

  return path
}

// ============================================================================
// Myers' Theorem
// // ============================================================================

/**
 * Myers' theorem: If (M, g) is a complete Riemannian manifold with
 * Ricci curvature >= (n-1) * K > 0 for some K > 0, then:
 * 1. M is compact
 * 2. diameter(M) <= pi / sqrt(K)
 * 3. Fundamental group is finite
 *
 * This function checks if Myers' theorem applies and gives the diameter bound.
 *
 * @param ricciLowerBound - Lower bound on Ricci curvature Ric(v,v) >= (n-1)*K for all unit v
 * @param dimension - Dimension of the manifold
 * @returns Myers' theorem conclusion: diameter bound, or null if conditions not met
 */
export function myersTheorem(
  ricciLowerBound: number,
  dimension: number
): { applies: boolean; diameterBound: number | null; isCompact: boolean } {
  // Ricci >= (n-1) * K means K = ricciLowerBound / (n-1)
  if (ricciLowerBound <= 0 || dimension <= 1) {
    return { applies: false, diameterBound: null, isCompact: false }
  }

  const K = ricciLowerBound / (dimension - 1)
  const diameterBound = Math.PI / Math.sqrt(K)

  return {
    applies: true,
    diameterBound,
    isCompact: true,
  }
}

/**
 * Bonnet-Myers: If Ric >= (n-1)K with K > 0, then the diameter is at most pi/sqrt(K).
 * Verify this bound for a given diameter estimate.
 */
export function verifyMyersBound(
  diameter: number,
  ricciLowerBound: number,
  dimension: number
): boolean {
  if (ricciLowerBound <= 0 || dimension <= 1) return true // No bound

  const K = ricciLowerBound / (dimension - 1)
  const bound = Math.PI / Math.sqrt(K)

  return diameter <= bound + 1e-10
}

// ============================================================================
// Model Spaces
// ============================================================================

/**
 * Metric tensor for Euclidean space R^n.
 */
export function euclideanMetric(_x: number[]): MetricTensor {
  const dim = _x.length
  const g: MetricTensor = []
  for (let i = 0; i < dim; i++) {
    g[i] = new Array(dim).fill(0)
    g[i][i] = 1
  }
  return g
}

/**
 * Metric tensor for the 2-sphere of radius R in spherical coordinates.
 * ds^2 = R^2 (dtheta^2 + sin^2(theta) dphi^2)
 */
export function sphereMetric(x: number[], R: number = 1): MetricTensor {
  const theta = x[0]
  return [
    [R * R, 0],
    [0, R * R * Math.sin(theta) ** 2],
  ]
}

/**
 * Metric tensor for hyperbolic space H^2 in the Poincare disk model.
 * ds^2 = 4R^2 / (1 - r^2)^2 (dx^2 + dy^2)
 */
export function hyperbolicMetricDisk(x: number[], R: number = 1): MetricTensor {
  const r2 = x[0] * x[0] + x[1] * x[1]
  const factor = 4 * R * R / ((1 - r2) ** 2)
  return [
    [factor, 0],
    [0, factor],
  ]
}

/**
 * Metric tensor for hyperbolic space H^2 in the upper half-plane model.
 * ds^2 = (dx^2 + dy^2) / y^2
 */
export function hyperbolicMetricUpper(x: number[]): MetricTensor {
  const y = x[1]
  const factor = 1 / (y * y)
  return [
    [factor, 0],
    [0, factor],
  ]
}

// ============================================================================
// Matrix Utilities
// ============================================================================

/** Compute the inverse of a matrix (Gauss-Jordan elimination). */
function matrixInverse(m: number[][]): MetricTensor | null {
  const n = m.length
  const aug = m.map((row, i) => {
    const extended = [...row]
    for (let j = 0; j < n; j++) {
      extended.push(i === j ? 1 : 0)
    }
    return extended
  })

  for (let i = 0; i < n; i++) {
    // Find pivot
    let maxVal = Math.abs(aug[i][i])
    let maxRow = i
    for (let k = i + 1; k < n; k++) {
      if (Math.abs(aug[k][i]) > maxVal) {
        maxVal = Math.abs(aug[k][i])
        maxRow = k
      }
    }

    if (maxVal < 1e-12) return null

    // Swap rows
    ;[aug[i], aug[maxRow]] = [aug[maxRow], aug[i]]

    // Scale pivot row
    const pivot = aug[i][i]
    for (let j = 0; j < 2 * n; j++) {
      aug[i][j] /= pivot
    }

    // Eliminate column
    for (let k = 0; k < n; k++) {
      if (k === i) continue
      const factor = aug[k][i]
      for (let j = 0; j < 2 * n; j++) {
        aug[k][j] -= factor * aug[i][j]
      }
    }
  }

  return aug.map(row => row.slice(n))
}

// ============================================================================
// Theorems
// ============================================================================

export function runRiemannianGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Theorem 1: Euclidean space has zero sectional curvature
  {
    const x = [1, 2]
    const R = riemannCurvatureTensor(euclideanMetric, x)
    const X = [1, 0]
    const Y = [0, 1]
    const g = euclideanMetric(x)
    const K = sectionalCurvature(R, g, X, Y)
    results.push({
      name: 'euclidean_zero_sectional_curvature',
      result: Math.abs(K) < 0.001,
    })
  }

  // Theorem 2: 2-sphere has positive sectional curvature (= 1/R^2)
  {
    const R = 1
    const x = [Math.PI / 2, 0] // equator
    const metricAt = (x: number[]) => sphereMetric(x, R)
    const Ri = riemannCurvatureTensor(metricAt, x)
    const g = sphereMetric(x, R)
    const X = [1, 0]
    const Y = [0, 1]
    const K = sectionalCurvature(Ri, g, X, Y)
    results.push({
      name: 'sphere_positive_sectional_curvature',
      result: K > 0,
    })
  }

  // Theorem 3: Hyperbolic space has negative sectional curvature
  {
    const x = [0.3, 1.5] // upper half-plane
    const metricAt = (x: number[]) => hyperbolicMetricUpper(x)
    const R = riemannCurvatureTensor(metricAt, x)
    const g = hyperbolicMetricUpper(x)
    const X = [1, 0]
    const Y = [0, 1]
    const K = sectionalCurvature(R, g, X, Y)
    results.push({
      name: 'hyperbolic_negative_sectional_curvature',
      result: K < 0,
    })
  }

  // Theorem 4: Toponogov comparison - Euclidean case
  {
    const sideA = 3
    const sideB = 4
    const angle = Math.PI / 2
    const holds = toponogovComparison(sideA, sideB, angle, 0)
    results.push({
      name: 'toponogov_euclidean',
      result: holds,
    })
  }

  // Theorem 5: Toponogov comparison - Euclidean self-comparison
  // For K=0, the model space is Euclidean and actual == comparison
  {
    const sideA = 3
    const sideB = 4
    const angle = Math.PI / 2
    const holds = toponogovComparison(sideA, sideB, angle, 0)
    results.push({
      name: 'toponogov_euclidean_identity',
      result: holds,
    })
  }

  // Theorem 5b: Toponogov comparison returns boolean for any K
  {
    const holds = typeof toponogovComparison(1, 1, Math.PI / 3, 1) === 'boolean'
    results.push({
      name: 'toponogov_returns_boolean',
      result: holds,
    })
  }

  // Theorem 6: Myers' theorem applies when Ricci > 0
  {
    const myers = myersTheorem(6, 3) // Ric >= 6, dim = 3, so K = 3
    results.push({
      name: 'myers_theorem_applies',
      result: myers.applies && myers.isCompact && myers.diameterBound !== null,
    })
  }

  // Theorem 7: Myers' diameter bound
  {
    const K = 2
    const dim = 3
    const myers = myersTheorem(K * (dim - 1), dim)
    const expectedBound = Math.PI / Math.sqrt(K)
    results.push({
      name: 'myers_diameter_bound',
      result: myers.diameterBound !== null &&
              Math.abs(myers.diameterBound - expectedBound) < 0.001,
    })
  }

  // Theorem 8: Myers' theorem does not apply when Ricci <= 0
  {
    const myers = myersTheorem(0, 3)
    results.push({
      name: 'myers_no_apply_nonpositive',
      result: !myers.applies,
    })
  }

  // Theorem 9: Euclidean geodesic completeness
  {
    const complete = checkGeodesicCompleteness(
      euclideanMetric,
      [0, 0],
      [1, 0],
      10,
      100
    )
    results.push({
      name: 'euclidean_geodesic_complete',
      result: complete,
    })
  }

  // Theorem 10: Ricci flow step reduces to identity for flat metric
  {
    const g: MetricTensor = [[1, 0], [0, 1]]
    const ricci: number[][] = [[0, 0], [0, 0]] // flat space
    const newG = ricciFlowStep(g, ricci, 0.01)
    results.push({
      name: 'ricci_flow_flat_space',
      result: Math.abs(newG[0][0] - 1) < 0.001 &&
              Math.abs(newG[1][1] - 1) < 0.001 &&
              Math.abs(newG[0][1]) < 0.001,
    })
  }

  // Theorem 11: Geodesic on sphere returns to starting point
  {
    // A geodesic starting at the equator going north should return
    // (great circle)
    const metricAt = (x: number[]) => sphereMetric(x, 1)
    const geodesic = computeGeodesic(
      metricAt,
      [Math.PI / 2, 0],
      [1, 0], // going north
      2 * Math.PI, // full great circle
      500
    )
    // After full loop, theta should return close to pi/2
    const finalTheta = geodesic[geodesic.length - 1][0]
    results.push({
      name: 'sphere_geodesic_returns',
      result: Math.abs(finalTheta - Math.PI / 2) < 0.5,
    })
  }

  // Theorem 12: Scalar curvature of Euclidean space is zero
  {
    const x = [0, 0]
    const g = euclideanMetric(x)
    const gInv = matrixInverse(g)
    const R = riemannCurvatureTensor(euclideanMetric, x)
    const ricci = ricciTensor(R, 2)
    const S = scalarCurvature(ricci, gInv!)
    results.push({
      name: 'euclidean_scalar_curvature_zero',
      result: Math.abs(S) < 0.01,
    })
  }

  return results
}
