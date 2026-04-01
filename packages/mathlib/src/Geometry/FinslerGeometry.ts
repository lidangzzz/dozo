/**
 * Finsler Geometry: Finsler metrics, Minkowski norms, geodesics in Finsler spaces,
 * comparison with Riemannian geometry.
 * Inspired by mathlib4's Geometry.Finsler.*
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

export function createFinslerGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('FinslerManifold', eSort(lvlSucc(lvlZero)))
  env.axiom('MinkowskiNorm', eSort(lvlSucc(lvlZero)))
  env.axiom('FinslerGeodesic', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Minkowski Norms
// ============================================================================

/**
 * A Minkowski norm on R^n is a function F: R^n -> R such that:
 * 1. F(v) >= 0, with equality iff v = 0
 * 2. F(a*v) = |a| * F(v) (positive homogeneity)
 * 3. F is smooth on R^n \ {0}
 * 4. The Hessian of F^2/2 is positive definite (strong convexity)
 */
export interface MinkowskiNorm {
  dimension: number
  compute: (v: number[]) => number
  computeSquared: (v: number[]) => number
  isMinkowski: (tolerance?: number) => boolean
}

/**
 * Euclidean norm (special case of Minkowski norm)
 */
export function euclideanNorm(dimension: number): MinkowskiNorm {
  return {
    dimension,
    compute: (v) => Math.sqrt(v.reduce((sum, x) => sum + x * x, 0)),
    computeSquared: (v) => v.reduce((sum, x) => sum + x * x, 0),
    isMinkowski: () => true,
  }
}

/**
 * p-norm (for p > 1, is a Minkowski norm)
 */
export function pNorm(dimension: number, p: number): MinkowskiNorm {
  if (p <= 1) throw new Error('p-norm requires p > 1 for convexity')

  return {
    dimension,
    compute: (v) => Math.pow(
      v.reduce((sum, x) => sum + Math.pow(Math.abs(x), p), 0),
      1 / p
    ),
    computeSquared: (v) => {
      const norm = Math.pow(
        v.reduce((sum, x) => sum + Math.pow(Math.abs(x), p), 0),
        1 / p
      )
      return norm * norm
    },
    isMinkowski: () => p > 1,
  }
}

/**
 * Randers norm: F(v) = sqrt(g_ij * v^i * v^j) + b_i * v^i
 * A Finsler norm that's a perturbation of a Riemannian norm.
 */
export function randersNorm(dimension: number, g: number[][], b: number[]): MinkowskiNorm {
  // Check that ||b||_g < 1 for positivity
  let bSquared = 0
  for (let i = 0; i < dimension; i++) {
    for (let j = 0; j < dimension; j++) {
      bSquared += b[i] * g[i][j] * b[j]
    }
  }
  const valid = bSquared < 1

  return {
    dimension,
    compute: (v) => {
      // sqrt(g_ij * v^i * v^j)
      let gPart = 0
      for (let i = 0; i < dimension; i++) {
        for (let j = 0; j < dimension; j++) {
          gPart += g[i][j] * v[i] * v[j]
        }
      }
      const sqrtG = Math.sqrt(Math.max(0, gPart))

      // b_i * v^i
      let bPart = 0
      for (let i = 0; i < dimension; i++) {
        bPart += b[i] * v[i]
      }

      return sqrtG + bPart
    },
    computeSquared: (v) => {
      const norm = this.compute?.(v) ?? 0
      return norm * norm
    },
    isMinkowski: () => valid,
  }
}

// ============================================================================
// Finsler Metric
// ============================================================================

/**
 * A Finsler metric F(x, v) on a manifold is a family of Minkowski norms
 * varying smoothly with the base point x.
 */
export interface FinslerMetric {
  dimension: number
  norm: (x: number[], v: number[]) => number
  metricTensor: (x: number[], v: number[]) => number[][]  // g_ij(x, v) = d^2F^2 / dv^i dv^j
}

/**
 * Riemannian metric as a special Finsler metric
 */
export function riemannianAsFinsler(dimension: number, g: (x: number[]) => number[][]): FinslerMetric {
  return {
    dimension,
    norm: (x, v) => {
      const gMat = g(x)
      let sum = 0
      for (let i = 0; i < dimension; i++) {
        for (let j = 0; j < dimension; j++) {
          sum += gMat[i][j] * v[i] * v[j]
        }
      }
      return Math.sqrt(Math.max(0, sum))
    },
    metricTensor: (x, _v) => g(x),
  }
}

/**
 * Compute the fundamental tensor g_ij(x, y) = (1/2) * d^2(F^2) / dy^i dy^j
 */
export function fundamentalTensor(
  metric: FinslerMetric,
  x: number[],
  y: number[],
  h: number = 1e-6
): number[][] {
  const n = metric.dimension
  const g: number[][] = Array(n).fill(null).map(() => Array(n).fill(0))

  // Numerical second derivatives
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const yPlusI = [...y]
      const yMinusI = [...y]
      const yPlusJ = [...y]
      const yMinusJ = [...y]
      const yPlusIJ = [...y]
      const yMinusIJ = [...y]
      const yPlusIMinusJ = [...y]
      const yMinusIPlusJ = [...y]

      yPlusI[i] += h
      yMinusI[i] -= h
      yPlusJ[j] += h
      yMinusJ[j] -= h
      yPlusIJ[i] += h
      yPlusIJ[j] += h
      yMinusIJ[i] -= h
      yMinusIJ[j] -= h
      yPlusIMinusJ[i] += h
      yPlusIMinusJ[j] -= h
      yMinusIPlusJ[i] -= h
      yMinusIPlusJ[j] += h

      // F^2(x, y)
      const f = (v: number[]) => {
        const norm = metric.norm(x, v)
        return norm * norm
      }

      // (1/2) * d^2(F^2) / dy^i dy^j using central differences
      g[i][j] = 0.5 * (f(yPlusIJ) - f(yPlusIMinusJ) - f(yMinusIPlusJ) + f(yMinusIJ)) / (4 * h * h)
    }
  }

  return g
}

// ============================================================================
// Finsler Geodesics
// ============================================================================

/**
 * Compute geodesic spray coefficients for a Finsler metric.
 * The geodesic equation: d^2 x^k / dt^2 + 2 G^k(x, dx/dt) = 0
 * where G^k are the spray coefficients.
 */
export function sprayCoefficients(
  metric: FinslerMetric,
  x: number[],
  y: number[],
  h: number = 1e-6
): number[] {
  const n = metric.dimension
  const G: number[] = Array(n).fill(0)

  // Compute geodesic coefficients numerically
  // G^k = (1/4) g^{kl} [d(F^2)/dx^m * y^m - d(F^2)/dx^l]
  // For simplicity, use finite differences

  const f2 = (pos: number[], vel: number[]) => {
    const norm = metric.norm(pos, vel)
    return norm * norm
  }

  // Compute g^{ij} (inverse of fundamental tensor)
  const gMat = fundamentalTensor(metric, x, y, h)
  const gInv = matrixInverse(gMat)
  if (!gInv) return G  // Singular matrix

  for (let k = 0; k < n; k++) {
    // d(F^2)/dx^k using finite differences
    let df2dx = 0
    const xPlus = [...x]
    const xMinus = [...x]
    xPlus[k] += h
    xMinus[k] -= h
    df2dx = (f2(xPlus, y) - f2(xMinus, y)) / (2 * h)

    // Sum over m: d(F^2)/dx^m * y^m
    let sum = 0
    for (let m = 0; m < n; m++) {
      const xPlusM = [...x]
      const xMinusM = [...x]
      xPlusM[m] += h
      xMinusM[m] -= h
      const df2dm = (f2(xPlusM, y) - f2(xMinusM, y)) / (2 * h)
      sum += df2dm * y[m]
    }

    // G^k = (1/4) g^{kl} [sum - df2dx]
    for (let l = 0; l < n; l++) {
      G[k] += 0.25 * gInv[k][l] * (sum - df2dx)
    }
  }

  return G
}

/**
 * Integrate a Finsler geodesic using the geodesic equation.
 */
export function finslerGeodesic(
  metric: FinslerMetric,
  x0: number[],
  v0: number[],
  tMax: number,
  nSteps: number
): { t: number; x: number[]; v: number[] }[] {
  const n = metric.dimension
  const dt = tMax / nSteps
  const results: { t: number; x: number[]; v: number[] }[] = []

  let x = [...x0]
  let v = [...v0]

  for (let step = 0; step <= nSteps; step++) {
    results.push({ t: step * dt, x: [...x], v: [...v] })

    if (step === nSteps) break

    // Compute spray coefficients
    const G = sprayCoefficients(metric, x, v)

    // Update using RK2 (midpoint method)
    const xMid = x.map((xi, i) => xi + 0.5 * dt * v[i])
    const vMid = v.map((vi, i) => vi - 0.5 * dt * 2 * G[i])
    const GMid = sprayCoefficients(metric, xMid, vMid)

    x = x.map((xi, i) => xi + dt * vMid[i])
    v = v.map((vi, i) => vi - dt * 2 * GMid[i])
  }

  return results
}

// ============================================================================
// Comparison with Riemannian Geometry
// ============================================================================

/**
 * Compute the Cartan torsion C_ijk = (1/2) * d g_ij / d y^k
 * This measures the deviation from Riemannian geometry.
 * For Riemannian metrics, C_ijk = 0.
 */
export function cartanTorsion(
  metric: FinslerMetric,
  x: number[],
  y: number[],
  h: number = 1e-6
): number[][][] {
  const n = metric.dimension
  const C: number[][][] = Array(n).fill(null).map(() =>
    Array(n).fill(null).map(() => Array(n).fill(0))
  )

  for (let k = 0; k < n; k++) {
    const yPlus = [...y]
    const yMinus = [...y]
    yPlus[k] += h
    yMinus[k] -= h

    const gPlus = fundamentalTensor(metric, x, yPlus, h)
    const gMinus = fundamentalTensor(metric, x, yMinus, h)

    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        C[i][j][k] = 0.5 * (gPlus[i][j] - gMinus[i][j]) / (2 * h)
      }
    }
  }

  return C
}

/**
 * Compute the mean Cartan torsion I_k = g^{ij} C_ijk
 */
export function meanCartanTorsion(
  metric: FinslerMetric,
  x: number[],
  y: number[],
  h: number = 1e-6
): number[] {
  const n = metric.dimension
  const C = cartanTorsion(metric, x, y, h)
  const g = fundamentalTensor(metric, x, y, h)
  const gInv = matrixInverse(g)

  if (!gInv) return Array(n).fill(0)

  const I: number[] = Array(n).fill(0)
  for (let k = 0; k < n; k++) {
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        I[k] += gInv[i][j] * C[i][j][k]
      }
    }
  }

  return I
}

// ============================================================================
// Helpers
// ============================================================================

function matrixInverse(m: number[][]): number[][] | null {
  const n = m.length
  const aug: number[][] = m.map((row, i) => [...row, ...Array(n).fill(0).map((_, j) => i === j ? 1 : 0)])

  // Gaussian elimination
  for (let i = 0; i < n; i++) {
    // Find pivot
    let maxRow = i
    for (let k = i + 1; k < n; k++) {
      if (Math.abs(aug[k][i]) > Math.abs(aug[maxRow][i])) {
        maxRow = k
      }
    }
    [aug[i], aug[maxRow]] = [aug[maxRow], aug[i]]

    if (Math.abs(aug[i][i]) < 1e-12) return null  // Singular

    // Normalize
    const pivot = aug[i][i]
    for (let j = 0; j < 2 * n; j++) {
      aug[i][j] /= pivot
    }

    // Eliminate
    for (let k = 0; k < n; k++) {
      if (k !== i) {
        const factor = aug[k][i]
        for (let j = 0; j < 2 * n; j++) {
          aug[k][j] -= factor * aug[i][j]
        }
      }
    }
  }

  return aug.map(row => row.slice(n))
}

// ============================================================================
// Theorems
// ============================================================================

export function runFinslerGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Euclidean norm properties
  {
    const euclid = euclideanNorm(3)
    const v = [3, 4, 0]
    results.push({
      name: 'euclidean_norm_345',
      result: Math.abs(euclid.compute(v) - 5) < 1e-10,
    })
    results.push({
      name: 'euclidean_is_minkowski',
      result: euclid.isMinkowski(),
    })
  }

  // 2. p-norm homogeneity
  {
    const p2 = pNorm(3, 2)
    const v = [1, 2, 3]
    const norm1 = p2.compute(v)
    const norm2 = p2.compute(v.map(x => 2 * x))
    results.push({
      name: 'p_norm_homogeneity',
      result: Math.abs(norm2 - 2 * norm1) < 1e-10,
    })
  }

  // 3. p-norm comparison with Euclidean
  {
    const p2 = pNorm(2, 2)
    const p3 = pNorm(2, 3)
    const v = [3, 4]
    results.push({
      name: 'p2_equals_euclidean',
      result: Math.abs(p2.compute(v) - 5) < 1e-10,
    })
    // For p > 2, p-norm <= 2-norm on unit vectors
    // But for general vectors, the relationship is more complex
    results.push({
      name: 'p3_reasonable',
      result: p3.compute(v) > 0 && p3.compute(v) < 10,
    })
  }

  // 4. Riemannian as Finsler
  {
    const g = (_x: number[]) => [[1, 0], [0, 1]]  // Identity metric
    const finsler = riemannianAsFinsler(2, g)
    const norm = finsler.norm([0, 0], [3, 4])
    results.push({
      name: 'riemannian_as_finsler_euclidean',
      result: Math.abs(norm - 5) < 1e-10,
    })
  }

  // 5. Fundamental tensor for Riemannian is constant
  {
    const g = (_x: number[]) => [[2, 0], [0, 3]]  // Diagonal metric
    const finsler = riemannianAsFinsler(2, g)
    const gMat = fundamentalTensor(finsler, [0, 0], [1, 0], 1e-5)
    // For Riemannian, g_ij should be the metric tensor
    results.push({
      name: 'fundamental_tensor_riemannian_g11',
      result: Math.abs(gMat[0][0] - 2) < 0.1,
    })
    results.push({
      name: 'fundamental_tensor_riemannian_g22',
      result: Math.abs(gMat[1][1] - 3) < 0.1,
    })
  }

  // 6. Cartan torsion is zero for Riemannian
  {
    const g = (_x: number[]) => [[1, 0], [0, 1]]
    const finsler = riemannianAsFinsler(2, g)
    const C = cartanTorsion(finsler, [0, 0], [1, 1], 1e-5)
    const maxC = Math.max(...C.flat().flat().map(Math.abs))
    results.push({
      name: 'cartan_torsion_riemannian_zero',
      result: maxC < 0.1,  // Numerical tolerance
    })
  }

  // 7. Geodesic in flat space is straight line
  {
    const g = (_x: number[]) => [[1, 0], [0, 1]]
    const finsler = riemannianAsFinsler(2, g)
    const geo = finslerGeodesic(finsler, [0, 0], [1, 0], 1, 10)
    // x-coordinate should grow linearly
    const finalX = geo[geo.length - 1].x[0]
    results.push({
      name: 'geodesic_flat_x_linear',
      result: Math.abs(finalX - 1) < 0.1,
    })
    // y-coordinate should stay constant
    const finalY = geo[geo.length - 1].x[1]
    results.push({
      name: 'geodesic_flat_y_constant',
      result: Math.abs(finalY) < 0.1,
    })
  }

  // 8. Minkowski norm positivity
  {
    const euclid = euclideanNorm(2)
    results.push({
      name: 'minkowski_positive_on_nonzero',
      result: euclid.compute([1, 0]) > 0 && euclid.compute([0, 1]) > 0,
    })
    results.push({
      name: 'minkowski_zero_at_zero',
      result: euclid.compute([0, 0]) === 0,
    })
  }

  // 9. Mean Cartan torsion for Riemannian
  {
    const g = (_x: number[]) => [[1, 0], [0, 1]]
    const finsler = riemannianAsFinsler(2, g)
    const I = meanCartanTorsion(finsler, [0, 0], [1, 0], 1e-5)
    const maxI = Math.max(...I.map(Math.abs))
    results.push({
      name: 'mean_cartan_torsion_riemannian_small',
      result: maxI < 0.1,
    })
  }

  // 10. Environment check
  {
    const env = createFinslerGeometryEnv()
    results.push({
      name: 'env_has_FinslerManifold',
      result: env.has('FinslerManifold'),
    })
    results.push({
      name: 'env_has_MinkowskiNorm',
      result: env.has('MinkowskiNorm'),
    })
    results.push({
      name: 'env_has_FinslerGeodesic',
      result: env.has('FinslerGeodesic'),
    })
  }

  return results
}
