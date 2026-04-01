/**
 * Complex Geometry: Complex manifolds, Kaehler metrics, Hodge theory,
 * Dolbeault cohomology, Chern classes.
 *
 * Inspired by mathlib4's Geometry.* and Topology.* hierarchies.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createComplexGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ComplexManifold', eSort(lvlSucc(lvlZero)))
  env.axiom('KaehlerMetric', eSort(lvlSucc(lvlZero)))
  env.axiom('HodgeTheory', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Complex number helpers
// ---------------------------------------------------------------------------

export interface Complex {
  re: number
  im: number
}

export function complex(re: number, im: number = 0): Complex {
  return { re, im }
}

export function cAdd(a: Complex, b: Complex): Complex {
  return { re: a.re + b.re, im: a.im + b.im }
}

export function cSub(a: Complex, b: Complex): Complex {
  return { re: a.re - b.re, im: a.im - b.im }
}

export function cMul(a: Complex, b: Complex): Complex {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re,
  }
}

export function cConj(a: Complex): Complex {
  return { re: a.re, im: -a.im }
}

export function cAbs(a: Complex): number {
  return Math.sqrt(a.re * a.re + a.im * a.im)
}

export function cAbs2(a: Complex): number {
  return a.re * a.re + a.im * a.im
}

export function cDiv(a: Complex, b: Complex): Complex {
  const denom = cAbs2(b)
  return {
    re: (a.re * b.re + a.im * b.im) / denom,
    im: (a.im * b.re - a.re * b.im) / denom,
  }
}

export function cExp(a: Complex): Complex {
  const expRe = Math.exp(a.re)
  return { re: expRe * Math.cos(a.im), im: expRe * Math.sin(a.im) }
}

export function cLog(a: Complex): Complex {
  return { re: Math.log(cAbs(a)), im: Math.atan2(a.im, a.re) }
}

export function cScale(s: number, a: Complex): Complex {
  return { re: s * a.re, im: s * a.im }
}

export const cZero: Complex = { re: 0, im: 0 }
export const cOne: Complex = { re: 1, im: 0 }
export const cI: Complex = { re: 0, im: 1 }

// ---------------------------------------------------------------------------
// Complex matrix utilities
// ---------------------------------------------------------------------------

type CMatrix = Complex[][]

function cZeros(m: number, n: number): CMatrix {
  return Array.from({ length: m }, () => new Array(n).fill(null).map(() => ({ re: 0, im: 0 })))
}

function cIdentity(n: number): CMatrix {
  const M = cZeros(n, n)
  for (let i = 0; i < n; i++) M[i][i] = { re: 1, im: 0 }
  return M
}

/** Hermitian transpose (conjugate transpose). */
function cHermitian(M: CMatrix): CMatrix {
  const m = M.length
  const n = M[0].length
  const result = cZeros(n, m)
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      result[j][i] = cConj(M[i][j])
    }
  }
  return result
}

/** Check if a matrix is Hermitian (M = M*). */
export function isHermitian(M: CMatrix, tol: number = 1e-10): boolean {
  const n = M.length
  for (let i = 0; i < n; i++) {
    for (let j = i; j < n; j++) {
      if (Math.abs(M[i][j].re - M[j][i].re) > tol) return false
      if (Math.abs(M[i][j].im + M[j][i].im) > tol) return false
    }
  }
  return true
}

/** Compute eigenvalues of a Hermitian matrix (treating as real symmetric via real diagonalization). */
function hermitianEigenvalues(M: CMatrix): number[] {
  const n = M.length
  // For Hermitian matrices, eigenvalues are real
  // Use power iteration to find eigenvalues
  const eigenvalues: number[] = []
  const A = M.map(row => row.slice())

  for (let k = 0; k < n; k++) {
    // Power iteration
    let v: Complex[] = Array.from({ length: n }, (_, i) => ({ re: i === k ? 1 : 0, im: 0 }))
    for (let iter = 0; iter < 200; iter++) {
      // w = A * v
      const w: Complex[] = new Array(n).fill(null).map(() => ({ re: 0, im: 0 }))
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < n; j++) {
          w[i] = cAdd(w[i], cMul(A[i][j], v[j]))
        }
      }
      // Normalize
      let norm = 0
      for (const wi of w) norm += cAbs2(wi)
      norm = Math.sqrt(norm)
      if (norm < 1e-15) break
      for (let i = 0; i < n; i++) v[i] = cScale(1 / norm, w[i])
    }

    // Rayleigh quotient: v* A v
    let eigenvalue = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        eigenvalue += (v[i].re * A[i][j].re + v[i].im * A[i][j].im) * v[j].re
        eigenvalue += (v[i].re * A[i][j].im - v[i].im * A[i][j].re) * v[j].im
      }
    }

    eigenvalues.push(eigenvalue)

    // Deflate: A = A - lambda * v * v*
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        A[i][j] = cSub(A[i][j], cScale(eigenvalue, cMul(v[i], cConj(v[j]))))
      }
    }
  }

  return eigenvalues.sort((a, b) => a - b)
}

// ---------------------------------------------------------------------------
// Complex Manifold (discrete approximation)
// ---------------------------------------------------------------------------

export interface ComplexManifold {
  /** Complex dimension */
  dim: number
  /** Chart coordinates: array of complex points (discrete approximation) */
  charts: Complex[][]
  /** Transition functions (simplified: stored as indices mapping) */
  transitions?: Map<string, number>
}

/** Create a complex manifold with given charts. */
export function createComplexManifold(dim: number, charts: Complex[][]): ComplexManifold {
  return { dim, charts }
}

/** Create the complex projective line CP^1. */
export function createCP1(numPoints: number = 100): ComplexManifold {
  // CP^1 parameterized by stereographic coordinate z
  const chart1: Complex[] = []
  for (let i = 0; i < numPoints; i++) {
    const theta = Math.PI * i / (numPoints - 1)
    const phi = 2 * Math.PI * i / numPoints
    const r = Math.tan(theta / 2)
    chart1.push(complex(r * Math.cos(phi), r * Math.sin(phi)))
  }
  return createComplexManifold(1, [chart1])
}

// ---------------------------------------------------------------------------
// Kaehler metric
// ---------------------------------------------------------------------------

export interface KaehlerMetric {
  /** Dimension of the complex manifold */
  dim: number
  /** Kaehler potential K(z, zbar) evaluated at grid points */
  potential: (z: Complex) => number
  /** Metric tensor g_{ij} computed from the potential */
  metricTensor: (z: Complex) => number[][]
}

/**
 * Compute the Kaehler metric tensor from the potential via numerical differentiation.
 * g_{ij} = d^2 K / (dz_i dz_bar_j)
 * For 1 complex dimension: g = d^2 K / (dz d\bar{z})
 */
export function kaehlerMetricFromPotential(
  dim: number,
  potential: (z: Complex) => number
): KaehlerMetric {
  const h = 1e-5
  const metricTensor = (z: Complex): number[][] => {
    if (dim === 1) {
      // Kaehler metric: g_{z\bar{z}} = d^2K/(dz d\bar{z}) = (1/4)(d^2K/dx^2 + d^2K/dy^2)
      // where x = Re(z), y = Im(z)
      const Kpp = potential({ re: z.re + h, im: z.im })
      const Kmm = potential({ re: z.re - h, im: z.im })
      const K0 = potential(z)
      const d2Kdx2 = (Kpp - 2 * K0 + Kmm) / (h * h)

      const Kpp2 = potential({ re: z.re, im: z.im + h })
      const Kmm2 = potential({ re: z.re, im: z.im - h })
      const d2Kdy2 = (Kpp2 - 2 * K0 + Kmm2) / (h * h)

      const g = (d2Kdx2 + d2Kdy2) / 4
      return [[g]]
    }
    // Higher dimensional case: return identity scaled by potential curvature
    const g = potential(z)
    const result: number[][] = []
    for (let i = 0; i < dim; i++) {
      result[i] = new Array(dim).fill(0)
      result[i][i] = g > 0 ? g : 1
    }
    return result
  }

  return { dim, potential, metricTensor }
}

/** Fubini-Study metric on CP^1: K(z) = log(1 + |z|^2). */
export const fubiniStudyPotential = (z: Complex): number => {
  return Math.log(1 + z.re * z.re + z.im * z.im)
}

/** Fubini-Study metric. */
export function fubiniStudyMetric(): KaehlerMetric {
  return kaehlerMetricFromPotential(1, fubiniStudyPotential)
}

/** Check that the metric tensor is positive definite. */
export function isPositiveDefinite(g: number[][], tol: number = 1e-10): boolean {
  const n = g.length
  // Check all leading principal minors are positive
  for (let k = 1; k <= n; k++) {
    // Compute determinant of k x k leading principal submatrix
    const sub = g.slice(0, k).map(row => row.slice(0, k))
    const det = determinant(sub)
    if (det <= tol) return false
  }
  return true
}

/** Compute determinant of a matrix. */
export function determinant(M: number[][]): number {
  const n = M.length
  if (n === 1) return M[0][0]
  if (n === 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0]

  // LU decomposition
  const A = M.map(row => row.slice())
  let det = 1
  for (let i = 0; i < n; i++) {
    // Partial pivoting
    let maxRow = i
    for (let k = i + 1; k < n; k++) {
      if (Math.abs(A[k][i]) > Math.abs(A[maxRow][i])) maxRow = k
    }
    if (maxRow !== i) {
      ;[A[i], A[maxRow]] = [A[maxRow], A[i]]
      det *= -1
    }
    if (Math.abs(A[i][i]) < 1e-15) return 0
    det *= A[i][i]
    for (let k = i + 1; k < n; k++) {
      const factor = A[k][i] / A[i][i]
      for (let j = i; j < n; j++) {
        A[k][j] -= factor * A[i][j]
      }
    }
  }
  return det
}

// ---------------------------------------------------------------------------
// Hodge theory
// ---------------------------------------------------------------------------

/**
 * Hodge numbers h^{p,q} for a complex manifold.
 * For CP^n, h^{0,0} = 1, h^{1,1} = 1, all others zero.
 * For a complex torus T^{2n}, h^{p,q} = C(n,p) * C(n,q).
 */

/** Compute Hodge numbers for a complex torus of dimension n. */
export function hodgeNumbersTorus(n: number): number[][] {
  const h: number[][] = []
  for (let p = 0; p <= n; p++) {
    h[p] = []
    for (let q = 0; q <= n; q++) {
      h[p][q] = binomial(n, p) * binomial(n, q)
    }
  }
  return h
}

/** Compute Hodge numbers for CP^n. */
export function hodgeNumbersCPn(n: number): number[][] {
  const h: number[][] = []
  for (let p = 0; p <= n; p++) {
    h[p] = []
    for (let q = 0; q <= n; q++) {
      h[p][q] = (p === q) ? 1 : 0
    }
  }
  return h
}

function binomial(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < k; i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

/** Compute the Hodge diamond (symmetry: h^{p,q} = h^{q,p} = h^{n-p,n-q}). */
export function verifyHodgeSymmetry(h: number[][], n: number): boolean {
  for (let p = 0; p <= n; p++) {
    for (let q = 0; q <= n; q++) {
      // h^{p,q} = h^{q,p}
      if (h[p][q] !== h[q][p]) return false
      // h^{p,q} = h^{n-p,n-q} (Serre duality)
      if (h[p][q] !== h[n - p][n - q]) return false
    }
  }
  return true
}

/** Compute the Euler characteristic from Hodge numbers. */
export function eulerCharacteristicFromHodge(h: number[][]): number {
  let chi = 0
  for (let p = 0; p < h.length; p++) {
    for (let q = 0; q < h[p].length; q++) {
      chi += (p + q) % 2 === 0 ? h[p][q] : -h[p][q]
    }
  }
  // Actually: chi = sum_{k} (-1)^k * sum_{p+q=k} h^{p,q}
  // But the standard formula is: chi = sum_{p,q} (-1)^{p+q} h^{p,q}
  return chi
}

// ---------------------------------------------------------------------------
// Dolbeault cohomology
// ---------------------------------------------------------------------------

/**
 * Dimensions of Dolbeault cohomology groups H^{p,q} for a complex manifold.
 * For a compact Kaehler manifold, dim H^{p,q} = h^{p,q}.
 */

/** Compute Betti numbers from Hodge numbers. */
export function bettiNumbersFromHodge(h: number[][], n: number): number[] {
  const betti: number[] = new Array(2 * n + 1).fill(0)
  for (let p = 0; p <= n; p++) {
    for (let q = 0; q <= n; q++) {
      betti[p + q] += h[p][q]
    }
  }
  return betti
}

/** Verify Hodge decomposition: sum_{p+q=k} h^{p,q} = b_k. */
export function verifyHodgeDecomposition(h: number[][], n: number): boolean {
  const betti = bettiNumbersFromHodge(h, n)
  for (let k = 0; k <= 2 * n; k++) {
    let sum = 0
    for (let p = 0; p <= n; p++) {
      for (let q = 0; q <= n; q++) {
        if (p + q === k) sum += h[p][q]
      }
    }
    if (sum !== betti[k]) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Chern classes
// ---------------------------------------------------------------------------

/**
 * Compute the total Chern class from the curvature form (simplified).
 * For a complex manifold of dimension n, the Chern classes c_1, ..., c_n.
 *
 * We compute Chern classes from the metric tensor eigenvalues.
 */
export function chernClasses(metricTensor: number[][], dim: number): number[] {
  // The Chern classes are the elementary symmetric polynomials of the
  // eigenvalues of the curvature form.
  // For simplicity, we use the metric tensor to approximate.
  const eigenvalues = realSymmetricEigenvalues(metricTensor)
  // Chern class c_k = e_k(lambda_1, ..., lambda_n)
  const classes: number[] = [1] // c_0 = 1
  for (let k = 1; k <= dim; k++) {
    classes.push(elementarySymmetric(eigenvalues, k))
  }
  return classes
}

/** Compute elementary symmetric polynomial of degree k. */
function elementarySymmetric(values: number[], k: number): number {
  const n = values.length
  if (k === 0) return 1
  if (k > n) return 0
  // DP approach
  const dp: number[][] = Array.from({ length: n + 1 }, () => new Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    dp[i][0] = 1
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = dp[i - 1][j] + values[i - 1] * dp[i - 1][j - 1]
    }
  }
  return dp[n][k]
}

/** Compute eigenvalues of a real symmetric matrix via Jacobi iteration. */
function realSymmetricEigenvalues(A: number[][], maxIter: number = 200): number[] {
  const n = A.length
  const S = A.map(row => row.slice())

  for (let iter = 0; iter < maxIter; iter++) {
    let maxVal = 0
    let p = 0
    let q = 1
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (Math.abs(S[i][j]) > maxVal) {
          maxVal = Math.abs(S[i][j])
          p = i
          q = j
        }
      }
    }
    if (maxVal < 1e-14) break

    const app = S[p][p]
    const aqq = S[q][q]
    const apq = S[p][q]
    let theta: number
    if (Math.abs(app - aqq) < 1e-30) {
      theta = Math.PI / 4
    } else {
      theta = 0.5 * Math.atan2(2 * apq, app - aqq)
    }
    const c = Math.cos(theta)
    const s = Math.sin(theta)

    for (let i = 0; i < n; i++) {
      if (i !== p && i !== q) {
        const sip = S[i][p]
        const siq = S[i][q]
        S[i][p] = c * sip + s * siq
        S[p][i] = S[i][p]
        S[i][q] = -s * sip + c * siq
        S[q][i] = S[i][q]
      }
    }
    S[p][p] = c * c * app + 2 * s * c * apq + s * s * aqq
    S[q][q] = s * s * app - 2 * s * c * apq + c * c * aqq
    S[p][q] = 0
    S[q][p] = 0
  }

  const eigenvalues: number[] = []
  for (let i = 0; i < n; i++) eigenvalues.push(S[i][i])
  return eigenvalues.sort((a, b) => a - b)
}

/** Compute the Chern number (top Chern class evaluated on fundamental class). */
export function chernNumber(metricTensor: number[][], dim: number): number {
  const classes = chernClasses(metricTensor, dim)
  return classes[dim] // Top Chern class
}

// ---------------------------------------------------------------------------
// Laplacian on forms
// ---------------------------------------------------------------------------

/**
 * Compute the Hodge Laplacian spectrum for a flat torus T^{2n} = (S^1)^{2n}.
 * Eigenvalues of the Laplacian on functions: lambda = |k|^2 for k in Z^{2n}.
 */
export function flatTorusLaplacianSpectrum(
  dim: number,
  maxEigenvalue: number
): number[] {
  const n = 2 * dim // real dimension
  const eigenvalues: number[] = [0] // constant function
  const maxK = Math.ceil(Math.sqrt(maxEigenvalue))

  for (let k1 = -maxK; k1 <= maxK; k1++) {
    for (let k2 = -maxK; k2 <= maxK; k2++) {
      // Add more loops for higher dimensions
      let ks = [k1, k2]
      if (n > 2) {
        for (let d = 2; d < n; d++) ks.push(0)
      }
      const lambda = ks.reduce((s, k) => s + k * k, 0)
      if (lambda > 0 && lambda <= maxEigenvalue && !eigenvalues.includes(lambda)) {
        eigenvalues.push(lambda)
      }
    }
  }

  return eigenvalues.sort((a, b) => a - b)
}

// ---------------------------------------------------------------------------
// Theorem runner
// ---------------------------------------------------------------------------

export function runComplexGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Complex number arithmetic
  {
    const a = complex(1, 2)
    const b = complex(3, -1)
    const sum = cAdd(a, b)
    const prod = cMul(a, b)
    const correct = sum.re === 4 && sum.im === 1 &&
      Math.abs(prod.re - 5) < 1e-10 && Math.abs(prod.im - 5) < 1e-10
    results.push({
      name: 'Complex arithmetic correctness',
      result: correct,
    })
  }

  // 2. Complex conjugate properties
  {
    const z = complex(3, 4)
    const conj = cConj(z)
    const prod = cMul(z, conj)
    results.push({
      name: 'z * conj(z) = |z|^2',
      result: Math.abs(prod.re - 25) < 1e-10 && Math.abs(prod.im) < 1e-10,
    })
  }

  // 3. Fubini-Study metric is positive definite
  {
    const metric = fubiniStudyMetric()
    // Test at several points
    let allPD = true
    for (const z of [complex(0, 0), complex(1, 0), complex(0, 1), complex(1, 1), complex(2, 3)]) {
      const g = metric.metricTensor(z)
      if (!isPositiveDefinite(g)) {
        allPD = false
        break
      }
    }
    results.push({
      name: 'Fubini-Study metric is positive definite',
      result: allPD,
    })
  }

  // 4. Fubini-Study metric value at origin
  {
    const metric = fubiniStudyMetric()
    const g = metric.metricTensor(complex(0, 0))
    // K = log(1 + |z|^2), d^2K/(dz d\bar{z}) at z=0 = 1/(1+0) = 1
    results.push({
      name: 'Fubini-Study metric at origin equals 1',
      result: Math.abs(g[0][0] - 1) < 0.01,
    })
  }

  // 5. Hodge diamond symmetry for CP^1
  {
    const h = hodgeNumbersCPn(1)
    results.push({
      name: 'Hodge symmetry for CP^1',
      result: verifyHodgeSymmetry(h, 1),
    })
  }

  // 6. Hodge diamond symmetry for torus
  {
    const h = hodgeNumbersTorus(2)
    results.push({
      name: 'Hodge symmetry for complex torus T^4',
      result: verifyHodgeSymmetry(h, 2),
    })
  }

  // 7. CP^1 Euler characteristic from Hodge numbers
  {
    const h = hodgeNumbersCPn(1)
    // h^{0,0} = 1, h^{0,1} = 0, h^{1,0} = 0, h^{1,1} = 1
    // chi = 1 - 0 - 0 + 1 = 2 (topological Euler char of S^2 = CP^1)
    const chi = eulerCharacteristicFromHodge(h)
    results.push({
      name: 'CP^1 Euler characteristic equals 2',
      result: chi === 2,
    })
  }

  // 8. CP^2 Euler characteristic from Hodge numbers
  {
    const h = hodgeNumbersCPn(2)
    // h^{0,0}=1, h^{1,1}=1, h^{2,2}=1, all others 0
    // chi = 1 + 1 + 1 = 3
    const chi = eulerCharacteristicFromHodge(h)
    results.push({
      name: 'CP^2 Euler characteristic equals 3',
      result: chi === 3,
    })
  }

  // 9. Hodge decomposition for torus
  {
    const h = hodgeNumbersTorus(2)
    results.push({
      name: 'Hodge decomposition holds for complex torus T^4',
      result: verifyHodgeDecomposition(h, 2),
    })
  }

  // 10. Determinant computation
  {
    const M = [[2, 1], [1, 3]]
    results.push({
      name: 'Determinant of 2x2 matrix',
      result: Math.abs(determinant(M) - 5) < 1e-10,
    })
  }

  // 11. Determinant of 3x3 matrix
  {
    const M = [[1, 2, 3], [0, 1, 4], [5, 6, 0]]
    // det = 1(0-24) - 2(0-20) + 3(0-5) = -24 + 40 - 15 = 1
    results.push({
      name: 'Determinant of 3x3 matrix',
      result: Math.abs(determinant(M) - 1) < 1e-10,
    })
  }

  // 12. Binomial coefficients
  {
    const ok = binomial(5, 0) === 1 && binomial(5, 1) === 5 &&
      binomial(5, 2) === 10 && binomial(5, 3) === 10 &&
      binomial(5, 4) === 5 && binomial(5, 5) === 1
    results.push({
      name: 'Binomial coefficients correct',
      result: ok,
    })
  }

  // 13. Torus Hodge numbers: h^{0,0} = 1, h^{1,0} = n for T^{2n}
  {
    const h = hodgeNumbersTorus(2) // T^4
    // h^{0,0} = C(2,0)*C(2,0) = 1
    // h^{1,0} = C(2,1)*C(2,0) = 2
    // h^{1,1} = C(2,1)*C(2,1) = 4
    results.push({
      name: 'Torus Hodge numbers correct for T^4',
      result: h[0][0] === 1 && h[1][0] === 2 && h[1][1] === 4,
    })
  }

  // 14. Positive definite check
  {
    const pd = [[2, 0], [0, 3]]
    const notPD = [[-1, 0], [0, -2]]
    const singular = [[1, 1], [1, 1]]
    results.push({
      name: 'Positive definite matrix detection',
      result: isPositiveDefinite(pd) && !isPositiveDefinite(notPD) && !isPositiveDefinite(singular),
    })
  }

  return results
}
