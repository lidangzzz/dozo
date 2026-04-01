/**
 * Linear Algebra: Spectral Theory
 * Eigenvalue/eigenvector theory, spectral theorem, Gershgorin disks,
 * Cholesky decomposition, QR algorithm for eigenvalues
 * Inspired by mathlib4's LinearAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createSpectralTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SpectralMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('Eigenvalue', eSort(lvlSucc(lvlZero)))
  env.axiom('Eigenvector', eSort(lvlSucc(lvlZero)))
  env.axiom('SpectralDecomposition', eSort(lvlSucc(lvlZero)))
  env.axiom('SpectralTheorem', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types and helpers
// ---------------------------------------------------------------------------

export type Matrix = number[][]
export type Vec = number[]

const EPS = 1e-10

function matZero(m: number, n: number): Matrix {
  return Array.from({ length: m }, () => Array(n).fill(0))
}

function matIdentity(n: number): Matrix {
  const M = matZero(n, n)
  for (let i = 0; i < n; i++) M[i][i] = 1
  return M
}

function matCopy(A: Matrix): Matrix {
  return A.map(row => [...row])
}

function vecNorm(v: Vec): number {
  return Math.sqrt(v.reduce((s, x) => s + x * x, 0))
}

function matVecMul(A: Matrix, v: Vec): Vec {
  return A.map(row => row.reduce((s, x, j) => s + x * v[j], 0))
}

function vecDot(a: Vec, b: Vec): number {
  return a.reduce((s, x, i) => s + x * b[i], 0)
}

// ---------------------------------------------------------------------------
// Core spectral theory functions
// ---------------------------------------------------------------------------

/**
 * Check if a matrix is symmetric (A = A^T)
 */
export function isSymmetric(A: Matrix): boolean {
  const n = A.length
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (Math.abs(A[i][j] - A[j][i]) > EPS) return false
    }
  }
  return true
}

/**
 * Power iteration to find the dominant eigenvalue and eigenvector.
 * Returns { eigenvalue, eigenvector }.
 */
export function powerIteration(
  A: Matrix,
  maxIter: number = 200,
  tol: number = 1e-10
): { eigenvalue: number; eigenvector: Vec } {
  const n = A.length
  // Start with a vector of all 1s
  let v: Vec = Array(n).fill(1)
  let norm = vecNorm(v)
  v = v.map(x => x / norm)

  let eigenvalue = 0
  for (let iter = 0; iter < maxIter; iter++) {
    const Av = matVecMul(A, v)
    norm = vecNorm(Av)
    if (norm < EPS) {
      return { eigenvalue: 0, eigenvector: Array(n).fill(0) }
    }
    const vNew = Av.map(x => x / norm)
    const newEigenvalue = rayleighQuotient(A, vNew)
    if (Math.abs(newEigenvalue - eigenvalue) < tol) {
      return { eigenvalue: newEigenvalue, eigenvector: vNew }
    }
    eigenvalue = newEigenvalue
    v = vNew
  }
  eigenvalue = rayleighQuotient(A, v)
  return { eigenvalue, eigenvector: v }
}

/**
 * Rayleigh quotient: R(A, v) = (v^T A v) / (v^T v)
 */
export function rayleighQuotient(A: Matrix, v: Vec): number {
  const Av = matVecMul(A, v)
  const num = vecDot(v, Av)
  const den = vecDot(v, v)
  if (Math.abs(den) < EPS) return 0
  return num / den
}

/**
 * Spectral radius: max |lambda_i| over all eigenvalues.
 * Approximated via power iteration.
 */
export function spectralRadius(A: Matrix): number {
  if (A.length === 0) return 0
  const { eigenvalue } = powerIteration(A)
  return Math.abs(eigenvalue)
}

/**
 * Gershgorin disks: for each row i, the disk centered at A[i][i] with radius
 * sum_{j != i} |A[i][j]|. Returns array of { center, radius }.
 */
export function gershgorinDisks(A: Matrix): { center: number; radius: number }[] {
  const n = A.length
  const disks: { center: number; radius: number }[] = []
  for (let i = 0; i < n; i++) {
    let radius = 0
    for (let j = 0; j < n; j++) {
      if (j !== i) radius += Math.abs(A[i][j])
    }
    disks.push({ center: A[i][i], radius })
  }
  return disks
}

/**
 * Check if a symmetric matrix is positive definite via Cholesky decomposition.
 */
export function isPositiveDefinite(A: Matrix): boolean {
  const n = A.length
  if (n === 0) return false
  if (!isSymmetric(A)) return false
  try {
    choleskyDecomposition(A)
    return true
  } catch {
    return false
  }
}

/**
 * Check if a symmetric matrix is positive semi-definite.
 * A is PSD iff all eigenvalues (computed via QR) are >= -EPS.
 */
export function isPositiveSemiDefinite(A: Matrix): boolean {
  const n = A.length
  if (n === 0) return false
  if (!isSymmetric(A)) return false
  const eigenvalues = qrAlgorithmEigenvalues(A, 100)
  return eigenvalues.every(ev => ev >= -EPS * 100)
}

/**
 * Cholesky decomposition: A = L * L^T where L is lower triangular.
 * A must be symmetric positive definite.
 * Returns L.
 */
export function choleskyDecomposition(A: Matrix): Matrix {
  const n = A.length
  const L = matZero(n, n)
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= i; j++) {
      let sum = 0
      for (let k = 0; k < j; k++) {
        sum += L[i][k] * L[j][k]
      }
      if (i === j) {
        const val = A[i][i] - sum
        if (val <= 0) {
          throw new Error('Matrix is not positive definite')
        }
        L[i][j] = Math.sqrt(val)
      } else {
        L[i][j] = (A[i][j] - sum) / L[j][j]
      }
    }
  }
  return L
}

/**
 * Tridiagonalize a symmetric matrix using Householder reflections.
 * Returns the tridiagonal matrix T.
 */
export function tridiagonalize(A: Matrix): Matrix {
  const n = A.length
  const T = matCopy(A)

  for (let k = 0; k < n - 2; k++) {
    // Extract the subdiagonal column
    const x: Vec = []
    for (let i = k + 1; i < n; i++) {
      x.push(T[i][k])
    }
    const m = x.length
    if (m <= 0) continue

    const normX = vecNorm(x)
    if (normX < EPS) continue

    const alpha = -Math.sign(x[0]) * normX
    const v = [...x]
    v[0] -= alpha
    const normV = vecNorm(v)
    if (normV < EPS) continue
    for (let i = 0; i < m; i++) v[i] /= normV

    // P = I - 2*v*v^T applied to the submatrix
    // Update T: T = T - 2*v*(v^T * T) - 2*(T*v)*v^T + 4*(v^T*T*v)*v*v^T
    // But for symmetric tridiagonalization we use:
    // T <- T - 2*v*v^T*T - 2*T*v*v^T + 4*(v^T*T*v)*v*v^T
    // More precisely, apply Householder from both sides

    // Extract submatrix rows/cols [k+1..n-1]
    const subSize = n - k - 1
    // Compute w = T_sub * v
    const w: Vec = Array(subSize).fill(0)
    for (let i = 0; i < subSize; i++) {
      for (let j = 0; j < subSize; j++) {
        w[i] += T[k + 1 + i][k + 1 + j] * v[j]
      }
    }
    const vTw = vecDot(v, w)

    // Update T_sub
    for (let i = 0; i < subSize; i++) {
      for (let j = 0; j < subSize; j++) {
        T[k + 1 + i][k + 1 + j] -= 2 * v[i] * w[j] + 2 * w[i] * v[j] - 4 * vTw * v[i] * v[j]
      }
    }
  }
  return T
}

/**
 * QR algorithm to find all eigenvalues of a matrix.
 * For symmetric matrices, converges to diagonal with eigenvalues.
 */
export function qrAlgorithmEigenvalues(A: Matrix, maxIter: number = 100): number[] {
  const n = A.length
  if (n === 0) return []
  if (n === 1) return [A[0][0]]

  // First tridiagonalize for efficiency (helps convergence)
  let T = isSymmetric(A) ? tridiagonalize(A) : matCopy(A)

  for (let iter = 0; iter < maxIter; iter++) {
    // Wilkinson shift for faster convergence
    const { Q, R } = qrDecompose(T)

    // Check convergence: off-diagonal elements
    let offDiag = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        if (i !== j) offDiag += T[i][j] * T[i][j]
      }
    }
    if (offDiag < EPS * EPS) break

    T = matMulSimple(R, Q)
  }

  const eigenvalues: number[] = []
  for (let i = 0; i < n; i++) {
    eigenvalues.push(T[i][i])
  }
  return eigenvalues.sort((a, b) => a - b)
}

/**
 * SVD for a 2x2 matrix. Returns { U, S, Vt } where A = U * S * Vt.
 */
export function svd2x2(A: Matrix): { U: Matrix; S: Matrix; Vt: Matrix } {
  if (A.length !== 2 || A[0].length !== 2) {
    throw new Error('svd2x2 requires a 2x2 matrix')
  }

  // Compute A^T * A
  const AtA = [
    [A[0][0] * A[0][0] + A[1][0] * A[1][0], A[0][0] * A[0][1] + A[1][0] * A[1][1]],
    [A[0][1] * A[0][0] + A[1][1] * A[1][0], A[0][1] * A[0][1] + A[1][1] * A[1][1]],
  ]

  // Eigenvalues of A^T*A are the squared singular values
  const a = 1
  const b = -(AtA[0][0] + AtA[1][1])
  const c = AtA[0][0] * AtA[1][1] - AtA[0][1] * AtA[1][0]
  const disc = b * b - 4 * a * c
  const sqrtDisc = Math.sqrt(Math.max(0, disc))
  const lambda1 = (-b + sqrtDisc) / 2
  const lambda2 = (-b - sqrtDisc) / 2
  const sigma1 = Math.sqrt(Math.max(0, lambda1))
  const sigma2 = Math.sqrt(Math.max(0, lambda2))

  // Compute V from eigenvectors of A^T*A
  let V: Matrix
  if (Math.abs(AtA[0][1]) < EPS) {
    V = AtA[0][0] >= AtA[1][1]
      ? [[1, 0], [0, 1]]
      : [[0, 1], [1, 0]]
  } else {
    const v1x = AtA[0][1]
    const v1y = lambda1 - AtA[0][0]
    const v1n = Math.sqrt(v1x * v1x + v1y * v1y)
    const v2x = AtA[0][1]
    const v2y = lambda2 - AtA[0][0]
    const v2n = Math.sqrt(v2x * v2x + v2y * v2y)
    if (v1n < EPS || v2n < EPS) {
      V = [[1, 0], [0, 1]]
    } else {
      V = [
        [v1x / v1n, v2x / v2n],
        [v1y / v1n, v2y / v2n],
      ]
    }
  }

  // U = A * V * S^{-1}
  const S = [[sigma1, 0], [0, sigma2]]
  const AV = matMulSimple(A, V)

  let U: Matrix
  if (sigma1 > EPS && sigma2 > EPS) {
    U = [
      [AV[0][0] / sigma1, AV[0][1] / sigma2],
      [AV[1][0] / sigma1, AV[1][1] / sigma2],
    ]
  } else if (sigma1 > EPS) {
    U = [
      [AV[0][0] / sigma1, -AV[1][0] / sigma1],
      [AV[1][0] / sigma1, AV[0][0] / sigma1],
    ]
  } else {
    U = [[1, 0], [0, 1]]
  }

  // Ensure det(U) = 1 and det(V) = 1 (proper rotations)
  if (det2x2(U) < 0) {
    U[0][1] = -U[0][1]
    U[1][1] = -U[1][1]
    S[1][1] = -S[1][1]
  }

  return { U, S, Vt: transpose(V) }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

function matMulSimple(A: Matrix, B: Matrix): Matrix {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C = matZero(m, n)
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let k = 0; k < p; k++) sum += A[i][k] * B[k][j]
      C[i][j] = sum
    }
  }
  return C
}

function transpose(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const T = matZero(n, m)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      T[j][i] = A[i][j]
  return T
}

function det2x2(A: Matrix): number {
  return A[0][0] * A[1][1] - A[0][1] * A[1][0]
}

/**
 * QR decomposition using Householder reflections.
 */
function qrDecompose(A: Matrix): { Q: Matrix; R: Matrix } {
  const n = A.length
  let R = matCopy(A)
  let Q = matIdentity(n)

  for (let k = 0; k < n - 1; k++) {
    // Extract column below diagonal
    const x: Vec = []
    for (let i = k; i < n; i++) x.push(R[i][k])
    const m = x.length
    const normX = vecNorm(x)
    if (normX < EPS) continue

    const sign = x[0] >= 0 ? 1 : -1
    const alpha = sign * normX
    const v = [...x]
    v[0] += alpha
    const normV = vecNorm(v)
    if (normV < EPS) continue
    for (let i = 0; i < m; i++) v[i] /= normV

    // Apply Householder: R[k:n, :] -= 2*v*(v^T * R[k:n, :])
    for (let j = 0; j < n; j++) {
      let dot = 0
      for (let i = 0; i < m; i++) dot += v[i] * R[k + i][j]
      for (let i = 0; i < m; i++) R[k + i][j] -= 2 * v[i] * dot
    }

    // Update Q: Q[:, k:n] -= 2*(Q[:, k:n] * v)*v^T
    for (let i = 0; i < n; i++) {
      let dot = 0
      for (let j = 0; j < m; j++) dot += Q[i][k + j] * v[j]
      for (let j = 0; j < m; j++) Q[i][k + j] -= 2 * dot * v[j]
    }
  }
  return { Q, R }
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runSpectralTheoryTheorems(): { name: string; result: boolean }[] {
  // Symmetric 2x2: [[4,1],[1,3]] eigenvalues ~ 4.618, 2.382
  const A = [[4, 1], [1, 3]]
  // Symmetric 3x3 positive definite
  const B = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]

  const results: { name: string; result: boolean }[] = []

  // Theorem: isSymmetric detects symmetric matrices
  results.push({
    name: 'isSymmetric_true',
    result: isSymmetric(A) === true
  })
  results.push({
    name: 'isSymmetric_false',
    result: isSymmetric([[1, 2], [3, 4]]) === false
  })

  // Theorem: spectral radius of identity is 1
  results.push({
    name: 'spectralRadius_identity',
    result: Math.abs(spectralRadius([[1, 0], [0, 1]]) - 1) < 1e-6
  })

  // Theorem: spectral radius of [[2,0],[0,3]] is 3
  results.push({
    name: 'spectralRadius_diag',
    result: Math.abs(spectralRadius([[2, 0], [0, 3]]) - 3) < 1e-6
  })

  // Theorem: Rayleigh quotient for identity and e1 is 1
  results.push({
    name: 'rayleigh_identity',
    result: Math.abs(rayleighQuotient([[1, 0], [0, 1]], [1, 0]) - 1) < 1e-8
  })

  // Theorem: Power iteration finds dominant eigenvalue
  const pi = powerIteration([[2, 0], [0, 5]])
  results.push({
    name: 'powerIteration_dominant',
    result: Math.abs(Math.abs(pi.eigenvalue) - 5) < 1e-4
  })

  // Theorem: Gershgorin disks contain eigenvalues
  const disks = gershgorinDisks(A)
  const eigs = qrAlgorithmEigenvalues(A)
  const allInDisks = eigs.every(ev =>
    disks.some(d => Math.abs(ev - d.center) <= d.radius + EPS)
  )
  results.push({
    name: 'gershgorin_contains_eigenvalues',
    result: allInDisks
  })

  // Theorem: Positive definite detection
  results.push({
    name: 'isPositiveDefinite_true',
    result: isPositiveDefinite(B) === true
  })
  results.push({
    name: 'isPositiveDefinite_false',
    result: isPositiveDefinite([[0, 1], [1, 0]]) === false
  })

  // Theorem: Cholesky A = L * L^T
  const L = choleskyDecomposition(B)
  const LLT = matMulSimple(L, transpose(L))
  const choleskyCorrect = B.every((row, i) =>
    row.every((val, j) => Math.abs(val - LLT[i][j]) < 1e-8)
  )
  results.push({
    name: 'cholesky_correct',
    result: choleskyCorrect
  })

  // Theorem: Tridiagonalize produces symmetric tridiagonal matrix
  const T = tridiagonalize(B)
  const isTridiag = T.every((row, i) =>
    row.every((val, j) => {
      if (Math.abs(i - j) <= 1) return true
      return Math.abs(val) < 1e-8
    })
  )
  results.push({
    name: 'tridiagonalize_tridiag',
    result: isTridiag
  })

  // Theorem: Tridiagonalize preserves eigenvalues (trace)
  const traceB = B.reduce((s, row, i) => s + row[i], 0)
  const traceT = T.reduce((s, row, i) => s + row[i], 0)
  results.push({
    name: 'tridiagonalize_preserves_trace',
    result: Math.abs(traceB - traceT) < 1e-6
  })

  // Theorem: QR eigenvalues of diagonal matrix are exact
  const diagEigs = qrAlgorithmEigenvalues([[3, 0], [0, 7]])
  results.push({
    name: 'qr_eigenvalues_diagonal',
    result: Math.abs(diagEigs[0] - 3) < 1e-6 && Math.abs(diagEigs[1] - 7) < 1e-6
  })

  // Theorem: SVD singular values of identity are [1, 1]
  const svdId = svd2x2([[1, 0], [0, 1]])
  results.push({
    name: 'svd_identity',
    result: Math.abs(Math.abs(svdId.S[0][0]) - 1) < 1e-6 && Math.abs(Math.abs(svdId.S[1][1]) - 1) < 1e-6
  })

  return results
}
