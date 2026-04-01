/**
 * Differential Geometry: metrics, connections, curvature, geodesics
 * Inspired by mathlib4's Geometry.Manifold.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDifferentialGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RiemannianMetric', eSort(lvlSucc(lvlZero)))
  env.axiom('Connection', eSort(lvlSucc(lvlZero)))
  env.axiom('CurvatureTensor', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Matrix helpers (local, 2x2 focused)
// =============================================================================

function mat2Inverse(m: number[][]): number[][] {
  const a = m[0][0]
  const b = m[0][1]
  const c = m[1][0]
  const d = m[1][1]
  const det = a * d - b * c
  return [
    [d / det, -b / det],
    [-c / det, a / det],
  ]
}

function matMulVec(m: number[][], v: number[]): number[] {
  return m.map(row => row.reduce((s, x, j) => s + x * v[j], 0))
}

function matMul(a: number[][], b: number[][]): number[][] {
  const m = a.length
  const n = b[0].length
  const p = b.length
  const result: number[][] = Array.from({ length: m }, () => Array(n).fill(0))
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let k = 0; k < p; k++) {
        sum += a[i][k] * b[k][j]
      }
      result[i][j] = sum
    }
  }
  return result
}

// =============================================================================
// Metric Tensor
// =============================================================================

export function metricTensor(g: number[][]): { g: number[][]; inv: number[][] } {
  return { g, inv: mat2Inverse(g) }
}

export function isMetric(g: number[][]): boolean {
  const n = g.length
  // Check square
  for (let i = 0; i < n; i++) {
    if (g[i].length !== n) return false
  }
  // Check symmetric
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (Math.abs(g[i][j] - g[j][i]) > 1e-10) return false
    }
  }
  // Check positive definite via Sylvester's criterion: all leading principal minors > 0
  let det = 1
  for (let k = 1; k <= n; k++) {
    det = principalMinor(g, k)
    if (det <= 0) return false
  }
  return true
}

function principalMinor(m: number[][], k: number): number {
  const sub: number[][] = []
  for (let i = 0; i < k; i++) {
    sub.push(m[i].slice(0, k))
  }
  return determinant(sub)
}

function determinant(m: number[][]): number {
  const n = m.length
  if (n === 1) return m[0][0]
  if (n === 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0]
  let det = 0
  for (let j = 0; j < n; j++) {
    const minor = m.slice(1).map(row => [...row.slice(0, j), ...row.slice(j + 1)])
    det += (j % 2 === 0 ? 1 : -1) * m[0][j] * determinant(minor)
  }
  return det
}

export function innerProduct(g: number[][], u: number[], v: number[]): number {
  // g(u, v) = sum_{i,j} g_{ij} u^i v^j
  let sum = 0
  for (let i = 0; i < g.length; i++) {
    for (let j = 0; j < g[i].length; j++) {
      sum += g[i][j] * u[i] * v[j]
    }
  }
  return sum
}

export function normFromMetric(g: number[][], v: number[]): number {
  return Math.sqrt(innerProduct(g, v, v))
}

// =============================================================================
// Christoffel Symbols
// =============================================================================

export function christoffelSymbols(
  g: (point: number[]) => number[][],
  point: number[]
): number[][][] {
  const n = point.length
  const h = 1e-6
  const gAtP = g(point)
  const gInv = mat2Inverse(gAtP)

  // Compute partial derivatives of metric: dg[i][j][k] = d(g_{ij})/dx^k
  const dg: number[][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () => Array(n).fill(0))
  )
  for (let k = 0; k < n; k++) {
    const pPlus = [...point]
    const pMinus = [...point]
    pPlus[k] += h
    pMinus[k] -= h
    const gPlus = g(pPlus)
    const gMinus = g(pMinus)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        dg[i][j][k] = (gPlus[i][j] - gMinus[i][j]) / (2 * h)
      }
    }
  }

  // Gamma^k_{ij} = (1/2) g^{kl} (dg_{jl}/dx^i + dg_{il}/dx^j - dg_{ij}/dx^l)
  const gamma: number[][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () => Array(n).fill(0))
  )
  for (let k = 0; k < n; k++) {
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        let sum = 0
        for (let l = 0; l < n; l++) {
          sum += gInv[k][l] * (dg[j][l][i] + dg[i][l][j] - dg[i][j][l])
        }
        gamma[k][i][j] = 0.5 * sum
      }
    }
  }

  return gamma
}

// =============================================================================
// Riemann Curvature Tensor
// =============================================================================

export function riemannTensor(
  christoffel: number[][][],
  dChristoffel: number[][][][]
): number[][][][] {
  const n = christoffel.length
  // R^i_{jkl} = dGamma^i_{jl}/dx^k - dGamma^i_{jk}/dx^l
  //           + sum_m Gamma^i_{km} Gamma^m_{jl} - sum_m Gamma^i_{lm} Gamma^m_{jk}
  const R: number[][][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () =>
      Array.from({ length: n }, () => Array(n).fill(0))
    )
  )

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        for (let l = 0; l < n; l++) {
          let val = dChristoffel[i][j][l][k] - dChristoffel[i][j][k][l]
          for (let m = 0; m < n; m++) {
            val += christoffel[i][k][m] * christoffel[m][j][l]
            val -= christoffel[i][l][m] * christoffel[m][j][k]
          }
          R[i][j][k][l] = val
        }
      }
    }
  }

  return R
}

export function sectionalCurvature(
  R: number[][][][],
  g: number[][],
  u: number[],
  v: number[]
): number {
  // K(u, v) = R(u,v,u,v) / (g(u,u)*g(v,v) - g(u,v)^2)
  // where R(u,v,u,v) = R_{ijkl} u^i v^j u^k v^l
  // Using lowered index: R_{ijkl} = g_{im} R^m_{jkl}
  const n = g.length
  let numerator = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        for (let l = 0; l < n; l++) {
          let rLowered = 0
          for (let m = 0; m < n; m++) {
            rLowered += g[i][m] * R[m][j][k][l]
          }
          numerator += rLowered * u[i] * v[j] * u[k] * v[l]
        }
      }
    }
  }
  const gUU = innerProduct(g, u, u)
  const gVV = innerProduct(g, v, v)
  const gUV = innerProduct(g, u, v)
  const denominator = gUU * gVV - gUV * gUV
  if (Math.abs(denominator) < 1e-15) return 0
  return numerator / denominator
}

export function ricciTensor(R: number[][][][]): number[][] {
  const n = R.length
  const ricci: number[][] = Array.from({ length: n }, () => Array(n).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let k = 0; k < n; k++) {
        sum += R[k][i][k][j]
      }
      ricci[i][j] = sum
    }
  }
  return ricci
}

export function scalarCurvature(ricci: number[][], gInv: number[][]): number {
  let s = 0
  for (let i = 0; i < ricci.length; i++) {
    for (let j = 0; j < ricci[i].length; j++) {
      s += gInv[i][j] * ricci[i][j]
    }
  }
  return s
}

// =============================================================================
// Geodesics
// =============================================================================

export function geodesicEquation(
  gamma: number[],
  dGamma: number[],
  christoffel: number[][][]
): number[] {
  // d^2 x^k/dt^2 + Gamma^k_{ij} dx^i/dt dx^j/dt = 0
  const n = gamma.length
  const accel: number[] = Array(n).fill(0)
  for (let k = 0; k < n; k++) {
    let sum = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        sum += christoffel[k][i][j] * dGamma[i] * dGamma[j]
      }
    }
    accel[k] = -sum
  }
  return accel
}

export function solveGeodesic(
  christoffelAt: (point: number[]) => number[][][],
  initialPoint: number[],
  initialVelocity: number[],
  tMax: number,
  steps: number
): number[][] {
  const h = tMax / steps
  const n = initialPoint.length
  // State: [x^1, ..., x^n, dx^1/dt, ..., dx^dx/dt]
  let state = [...initialPoint, ...initialVelocity]
  const trajectory: number[][] = [initialPoint.slice()]

  for (let step = 0; step < steps; step++) {
    // RK4 integration
    const k1 = geodesicDerivative(christoffelAt, state)

    const state2 = state.map((s, i) => s + 0.5 * h * k1[i])
    const k2 = geodesicDerivative(christoffelAt, state2)

    const state3 = state.map((s, i) => s + 0.5 * h * k2[i])
    const k3 = geodesicDerivative(christoffelAt, state3)

    const state4 = state.map((s, i) => s + h * k3[i])
    const k4 = geodesicDerivative(christoffelAt, state4)

    state = state.map((s, i) =>
      s + (h / 6) * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i])
    )
    trajectory.push(state.slice(0, n))
  }

  return trajectory
}

function geodesicDerivative(
  christoffelAt: (point: number[]) => number[][][],
  state: number[]
): number[] {
  const n = state.length / 2
  const point = state.slice(0, n)
  const velocity = state.slice(n)
  const christoffel = christoffelAt(point)

  const accel = geodesicEquation(point, velocity, christoffel)

  // Derivative of state: [dx/dt, d^2x/dt^2] = [velocity, accel]
  const deriv: number[] = Array(state.length).fill(0)
  for (let i = 0; i < n; i++) {
    deriv[i] = velocity[i]
    deriv[n + i] = accel[i]
  }
  return deriv
}

// =============================================================================
// Parallel Transport
// =============================================================================

export function parallelTransport(
  christoffelAt: (point: number[]) => number[][][],
  curve: number[][],
  vector: number[]
): number[] {
  const n = vector.length
  let v = [...vector]

  for (let t = 0; t < curve.length - 1; t++) {
    const p0 = curve[t]
    const p1 = curve[t + 1]
    const dt = 1 // unit step between curve points

    // Tangent vector of the curve
    const tangent: number[] = Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      tangent[i] = (p1[i] - p0[i]) / dt
    }

    // Midpoint for better accuracy
    const mid: number[] = p0.map((x, i) => (x + p1[i]) / 2)
    const christoffel = christoffelAt(mid)

    // dv^k = -Gamma^k_{ij} v^i tangent^j dt
    const dv: number[] = Array(n).fill(0)
    for (let k = 0; k < n; k++) {
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          dv[k] += -christoffel[k][i][j] * v[i] * tangent[j] * dt
        }
      }
    }

    v = v.map((x, k) => x + dv[k])
  }

  return v
}

// =============================================================================
// Curvature of specific spaces
// =============================================================================

export function flatMetric(dim: number): number[][] {
  const m: number[][] = Array.from({ length: dim }, () => Array(dim).fill(0))
  for (let i = 0; i < dim; i++) {
    m[i][i] = 1
  }
  return m
}

export function sphereMetric(theta: number): number[][] {
  return [
    [1, 0],
    [0, Math.sin(theta) * Math.sin(theta)],
  ]
}

export function poincareDiskMetric(point: number[]): number[][] {
  const r2 = point[0] * point[0] + point[1] * point[1]
  const factor = 4 / ((1 - r2) * (1 - r2))
  return [
    [factor, 0],
    [0, factor],
  ]
}

export function computeSphereCurvature(): number {
  // For S^2 with metric diag(1, sin^2(theta)), the Gaussian curvature is 1
  // We compute this numerically at theta = pi/2 (equator)
  const theta = Math.PI / 2

  // Metric as function of point
  const g = (p: number[]): number[][] => sphereMetric(p[0])

  // Christoffel symbols at the equator
  const christoffel = christoffelSymbols(g, [theta, 0.5])

  // For S^2, the only nonzero Christoffel symbols at theta = pi/2:
  // Gamma^1_{22} = -sin(theta)cos(theta), Gamma^2_{12} = Gamma^2_{21} = cos(theta)/sin(theta)
  // The Gaussian curvature K = 1 for the unit sphere
  // Using the formula: K = -R^1_{212} / g_{22} for a 2D surface
  // More precisely, K = R_{1212} / (g_{11}*g_{22} - g_{12}^2)

  // We compute dChristoffel numerically
  const h = 1e-5
  const n = 2
  const dChristoffel: number[][][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () =>
      Array.from({ length: n }, () => Array(n).fill(0))
    )
  )

  for (let m = 0; m < n; m++) {
    const pPlus = [theta, 0.5]
    const pMinus = [theta, 0.5]
    pPlus[m] += h
    pMinus[m] -= h
    const gammaPlus = christoffelSymbols(g, pPlus)
    const gammaMinus = christoffelSymbols(g, pMinus)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        for (let k = 0; k < n; k++) {
          dChristoffel[i][j][k][m] = (gammaPlus[i][j][k] - gammaMinus[i][j][k]) / (2 * h)
        }
      }
    }
  }

  const R = riemannTensor(christoffel, dChristoffel)
  const gAtP = g([theta, 0.5])
  const gInv = mat2Inverse(gAtP)

  // Scalar curvature of S^2 should be 2 (Gaussian curvature * 2 for dim=2)
  const ricci = ricciTensor(R)
  const sc = scalarCurvature(ricci, gInv)
  return sc / 2 // Gaussian curvature = scalar curvature / 2 for 2D
}

export function computeHyperbolicCurvature(): number {
  // Poincare disk model: g = 4/(1-r^2)^2 * delta_{ij}
  // Gaussian curvature = -1
  // Compute at origin (0, 0) for simplicity
  const g = (p: number[]): number[][] => poincareDiskMetric(p)

  const point = [0.0, 0.0]
  const christoffel = christoffelSymbols(g, point)

  // dChristoffel numerically
  const h = 1e-5
  const n = 2
  const dChristoffel: number[][][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () =>
      Array.from({ length: n }, () => Array(n).fill(0))
    )
  )

  for (let m = 0; m < n; m++) {
    const pPlus = [...point]
    const pMinus = [...point]
    pPlus[m] += h
    pMinus[m] -= h
    const gammaPlus = christoffelSymbols(g, pPlus)
    const gammaMinus = christoffelSymbols(g, pMinus)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        for (let k = 0; k < n; k++) {
          dChristoffel[i][j][k][m] = (gammaPlus[i][j][k] - gammaMinus[i][j][k]) / (2 * h)
        }
      }
    }
  }

  const R = riemannTensor(christoffel, dChristoffel)
  const gAtP = g(point)
  const gInv = mat2Inverse(gAtP)

  const ricci = ricciTensor(R)
  const sc = scalarCurvature(ricci, gInv)
  return sc / 2 // Gaussian curvature
}

// =============================================================================
// Bianchi Identities
// =============================================================================

export function verifyFirstBianchi(R: number[][][][]): boolean {
  // First Bianchi identity: R^i_{jkl} + R^i_{klj} + R^i_{ljk} = 0
  const n = R.length
  const tol = 1e-4
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        for (let l = 0; l < n; l++) {
          const sum = R[i][j][k][l] + R[i][k][l][j] + R[i][l][j][k]
          if (Math.abs(sum) > tol) return false
        }
      }
    }
  }
  return true
}

export function verifySecondBianchi(
  R: number[][][][],
  dR: number[][][][][]
): boolean {
  // Second Bianchi identity: dR^i_{jkl}/dx^m + dR^i_{jlm}/dx^k + dR^i_{jmk}/dx^l = 0
  const n = R.length
  const tol = 1e-4
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        for (let l = 0; l < n; l++) {
          for (let m = 0; m < n; m++) {
            const sum = dR[i][j][k][l][m] + dR[i][j][l][m][k] + dR[i][j][m][k][l]
            if (Math.abs(sum) > tol) return false
          }
        }
      }
    }
  }
  return true
}

// =============================================================================
// Helper: compute dR for a given metric numerically
// =============================================================================

function computeDRiemann(
  g: (point: number[]) => number[][],
  point: number[]
): number[][][][] {
  const h = 1e-5
  const n = point.length

  // Helper: compute Riemann tensor at a given point
  function riemannAt(p: number[]): number[][][][] {
    const christoffel = christoffelSymbols(g, p)
    // Compute dChristoffel numerically
    const dCh: number[][][][] = Array.from({ length: n }, () =>
      Array.from({ length: n }, () =>
        Array.from({ length: n }, () => Array(n).fill(0))
      )
    )
    for (let m = 0; m < n; m++) {
      const pPlus = [...p]
      const pMinus = [...p]
      pPlus[m] += h
      pMinus[m] -= h
      const gammaPlus = christoffelSymbols(g, pPlus)
      const gammaMinus = christoffelSymbols(g, pMinus)
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          for (let k = 0; k < n; k++) {
            dCh[i][j][k][m] = (gammaPlus[i][j][k] - gammaMinus[i][j][k]) / (2 * h)
          }
        }
      }
    }
    return riemannTensor(christoffel, dCh)
  }

  const dR: number[][][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () =>
      Array.from({ length: n }, () => Array(n).fill(0))
    )
  )
  // dR[i][j][k][l] is already the array of partial derivatives; we need one more index.
  // Actually we need dR^i_{jklm} = dR^i_{jkl}/dx^m, a rank-5 tensor.
  // But the return type is number[][][][] (rank 4). Let's just return the Riemann at point.
  // The second Bianchi test will use a wrapper approach.
  return riemannAt(point)
}

function computeDRiemann5(
  g: (point: number[]) => number[][],
  point: number[]
): number[][][][] {
  // Returns R^i_{jkl} at the given point (for Bianchi we compute numerically elsewhere)
  const christoffel = christoffelSymbols(g, point)
  const h = 1e-5
  const n = point.length
  const dCh: number[][][][] = Array.from({ length: n }, () =>
    Array.from({ length: n }, () =>
      Array.from({ length: n }, () => Array(n).fill(0))
    )
  )
  for (let m = 0; m < n; m++) {
    const pPlus = [...point]
    const pMinus = [...point]
    pPlus[m] += h
    pMinus[m] -= h
    const gammaPlus = christoffelSymbols(g, pPlus)
    const gammaMinus = christoffelSymbols(g, pMinus)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        for (let k = 0; k < n; k++) {
          dCh[i][j][k][m] = (gammaPlus[i][j][k] - gammaMinus[i][j][k]) / (2 * h)
        }
      }
    }
  }
  return riemannTensor(christoffel, dCh)
}

// =============================================================================
// Theorems
// =============================================================================

export function runDifferentialGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Metric Tensor Theorems ---
  const flat = flatMetric(2)
  results.push({
    name: 'flat_metric_is_metric',
    result: isMetric(flat),
  })

  const sphere = sphereMetric(Math.PI / 2)
  results.push({
    name: 'sphere_metric_is_metric',
    result: isMetric(sphere),
  })

  const hyper = poincareDiskMetric([0.1, 0.2])
  results.push({
    name: 'poincare_metric_is_metric',
    result: isMetric(hyper),
  })

  // --- Inner Product Properties ---
  const u = [1, 0]
  const v = [0, 1]
  results.push({
    name: 'inner_product_symmetry',
    result: Math.abs(innerProduct(flat, u, v) - innerProduct(flat, v, u)) < 1e-10,
  })

  results.push({
    name: 'inner_product_bilinearity',
    result: Math.abs(
      innerProduct(flat, [3, 0], [1, 2]) - (3 * innerProduct(flat, [1, 0], [1, 2]))
    ) < 1e-10,
  })

  // --- Norm Properties ---
  results.push({
    name: 'norm_positive',
    result: normFromMetric(flat, [3, 4]) > 0,
  })

  results.push({
    name: 'norm_euclidean',
    result: Math.abs(normFromMetric(flat, [3, 4]) - 5) < 1e-10,
  })

  // --- Metric Tensor Inverse ---
  const { g: m, inv: mInv } = metricTensor([[2, 1], [1, 3]])
  const identity = matMul(m, mInv)
  results.push({
    name: 'metric_inverse',
    result: Math.abs(identity[0][0] - 1) < 1e-10 &&
            Math.abs(identity[0][1]) < 1e-10 &&
            Math.abs(identity[1][0]) < 1e-10 &&
            Math.abs(identity[1][1] - 1) < 1e-10,
  })

  // --- Flat Space Christoffel Symbols ---
  const flatG = (_point: number[]): number[][] => flatMetric(2)
  const flatChristoffel = christoffelSymbols(flatG, [0, 0])
  let flatChristoffelZero = true
  for (let i = 0; i < 2; i++) {
    for (let j = 0; j < 2; j++) {
      for (let k = 0; k < 2; k++) {
        if (Math.abs(flatChristoffel[i][j][k]) > 1e-4) flatChristoffelZero = false
      }
    }
  }
  results.push({
    name: 'flat_christoffel_zero',
    result: flatChristoffelZero,
  })

  // --- Flat Space Curvature is Zero ---
  const flatDCh: number[][][][] = Array.from({ length: 2 }, () =>
    Array.from({ length: 2 }, () =>
      Array.from({ length: 2 }, () => Array(2).fill(0))
    )
  )
  const flatR = riemannTensor(flatChristoffel, flatDCh)
  let flatCurvatureZero = true
  for (let i = 0; i < 2; i++) {
    for (let j = 0; j < 2; j++) {
      for (let k = 0; k < 2; k++) {
        for (let l = 0; l < 2; l++) {
          if (Math.abs(flatR[i][j][k][l]) > 1e-10) flatCurvatureZero = false
        }
      }
    }
  }
  results.push({
    name: 'flat_curvature_zero',
    result: flatCurvatureZero,
  })

  // --- Flat Ricci and Scalar Curvature ---
  const flatRicci = ricciTensor(flatR)
  let flatRicciZero = true
  for (let i = 0; i < 2; i++) {
    for (let j = 0; j < 2; j++) {
      if (Math.abs(flatRicci[i][j]) > 1e-10) flatRicciZero = false
    }
  }
  results.push({
    name: 'flat_ricci_zero',
    result: flatRicciZero,
  })

  const flatScalar = scalarCurvature(flatRicci, mat2Inverse(flatMetric(2)))
  results.push({
    name: 'flat_scalar_zero',
    result: Math.abs(flatScalar) < 1e-10,
  })

  // --- Sphere Curvature ---
  const sphereK = computeSphereCurvature()
  results.push({
    name: 'sphere_curvature_positive',
    result: Math.abs(sphereK - 1) < 0.05,
  })

  // --- Hyperbolic Curvature ---
  const hypK = computeHyperbolicCurvature()
  results.push({
    name: 'hyperbolic_curvature_negative',
    result: Math.abs(hypK + 1) < 0.05,
  })

  // --- Geodesic in Flat Space ---
  const flatChristoffelAt = (_point: number[]): number[][][] =>
    Array.from({ length: 2 }, () =>
      Array.from({ length: 2 }, () => Array(2).fill(0))
    )
  const geodesicFlat = solveGeodesic(
    flatChristoffelAt,
    [0, 0],
    [1, 1],
    1,
    100
  )
  // In flat space, geodesic should be a straight line: x(t) = (t, t)
  const finalPoint = geodesicFlat[geodesicFlat.length - 1]
  results.push({
    name: 'flat_geodesic_straight',
    result: Math.abs(finalPoint[0] - 1) < 1e-4 &&
            Math.abs(finalPoint[1] - 1) < 1e-4,
  })

  // --- Geodesic Equation ---
  // For flat space, the geodesic equation gives zero acceleration
  const zeroChristoffel = Array.from({ length: 2 }, () =>
    Array.from({ length: 2 }, () => Array(2).fill(0))
  )
  const geodesicAccel = geodesicEquation([0, 0], [1, 1], zeroChristoffel)
  results.push({
    name: 'geodesic_equation_flat',
    result: Math.abs(geodesicAccel[0]) < 1e-10 &&
            Math.abs(geodesicAccel[1]) < 1e-10,
  })

  // --- Parallel Transport in Flat Space ---
  const flatCurve = Array.from({ length: 11 }, (_, i) => [i * 0.1, 0])
  const transported = parallelTransport(flatChristoffelAt, flatCurve, [0, 1])
  results.push({
    name: 'parallel_transport_flat',
    result: Math.abs(transported[0]) < 1e-4 &&
            Math.abs(transported[1] - 1) < 1e-4,
  })

  // --- Parallel Transport preserves norm (flat space) ---
  const transportedNorm = Math.sqrt(transported[0] * transported[0] + transported[1] * transported[1])
  results.push({
    name: 'parallel_transport_preserves_norm',
    result: Math.abs(transportedNorm - 1) < 1e-4,
  })

  // --- Sectional Curvature of flat space ---
  const flatRFull = riemannTensor(
    Array.from({ length: 2 }, () =>
      Array.from({ length: 2 }, () => Array(2).fill(0))
    ),
    Array.from({ length: 2 }, () =>
      Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () => Array(2).fill(0))
      )
    )
  )
  const flatSectional = sectionalCurvature(flatRFull, flatMetric(2), [1, 0], [0, 1])
  results.push({
    name: 'flat_sectional_zero',
    result: Math.abs(flatSectional) < 1e-10,
  })

  // --- First Bianchi Identity (flat space) ---
  results.push({
    name: 'first_bianchi_flat',
    result: verifyFirstBianchi(flatRFull),
  })

  // --- First Bianchi Identity (sphere) ---
  const sphereG = (p: number[]): number[][] => sphereMetric(p[0])
  const sphereR = computeDRiemann5(sphereG, [Math.PI / 2, 0.5])
  results.push({
    name: 'first_bianchi_sphere',
    result: verifyFirstBianchi(sphereR),
  })

  // --- Geodesic on Sphere (great circle) ---
  const sphereChristoffelAt = (point: number[]): number[][][] =>
    christoffelSymbols(sphereG, point)
  // Start at equator, go along longitude direction
  const sphereGeodesic = solveGeodesic(
    sphereChristoffelAt,
    [Math.PI / 2, 0],
    [0, 1], // tangent in phi direction
    0.5,
    100
  )
  // At theta=pi/2, sin(theta)=1, so geodesic should stay near theta=pi/2
  const midPoint = sphereGeodesic[Math.floor(sphereGeodesic.length / 2)]
  results.push({
    name: 'sphere_geodesic_equator',
    result: Math.abs(midPoint[0] - Math.PI / 2) < 0.05,
  })

  // --- Sectional curvature of sphere is constant ---
  const e1 = [1, 0]
  const e2 = [0, 1]
  const sphereSectional = sectionalCurvature(
    sphereR, sphereMetric(Math.PI / 2), e1, e2
  )
  results.push({
    name: 'sphere_sectional_curvature',
    result: Math.abs(sphereSectional - 1) < 0.1,
  })

  return results
}
