/**
 * Numerical Linear Algebra: QR iteration, SVD (Jacobi), condition number,
 * Krylov subspace (Lanczos), sparse matrix operations.
 *
 * Inspired by mathlib4's LinearAlgebra.* hierarchy.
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

export function createNumericalLinearAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('QRDecomposition', eSort(lvlSucc(lvlZero)))
  env.axiom('SVD', eSort(lvlSucc(lvlZero)))
  env.axiom('KrylovSubspace', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Matrix type and basic operations
// ---------------------------------------------------------------------------

export type Matrix = number[][]
export type SparseMatrix = { rows: number; cols: number; entries: Map<string, number> }

function zeros(m: number, n: number): Matrix {
  return Array.from({ length: m }, () => new Array(n).fill(0))
}

function identity(n: number): Matrix {
  const I = zeros(n, n)
  for (let i = 0; i < n; i++) I[i][i] = 1
  return I
}

function transpose(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const T = zeros(n, m)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      T[j][i] = A[i][j]
  return T
}

function matMul(A: Matrix, B: Matrix): Matrix {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C = zeros(m, n)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      for (let k = 0; k < p; k++)
        C[i][j] += A[i][k] * B[k][j]
  return C
}

function matVecMul(A: Matrix, v: number[]): number[] {
  return A.map(row => row.reduce((s, a, j) => s + a * v[j], 0))
}

function vecNorm(v: number[]): number {
  return Math.sqrt(v.reduce((s, x) => s + x * x, 0))
}

function frobeniusNorm(A: Matrix): number {
  let sum = 0
  for (const row of A)
    for (const x of row)
      sum += x * x
  return Math.sqrt(sum)
}

/** Check if matrix is approximately symmetric. */
function isSymmetric(A: Matrix): boolean {
  const n = A.length
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      if (Math.abs(A[i][j] - A[j][i]) > 1e-10) return false
  return true
}

// ---------------------------------------------------------------------------
// QR decomposition (Householder)
// ---------------------------------------------------------------------------

/**
 * QR decomposition using Householder reflections.
 * Returns [Q, R] such that A = Q*R, Q orthogonal, R upper triangular.
 */
export function qrDecomposition(A: Matrix): [Matrix, Matrix] {
  const m = A.length
  const n = A[0].length
  const R = A.map(row => [...row])
  let Q = identity(m)

  for (let k = 0; k < Math.min(m - 1, n); k++) {
    // Extract column below diagonal
    const x: number[] = []
    for (let i = k; i < m; i++) x.push(R[i][k])

    const normX = vecNorm(x)
    if (normX < 1e-15) continue

    // Householder vector v = x + sign(x[0]) * ||x|| * e1
    const sign = x[0] >= 0 ? 1 : -1
    const v = [...x]
    v[0] += sign * normX
    const normV = vecNorm(v)
    if (normV < 1e-15) continue

    for (let i = 0; i < v.length; i++) v[i] /= normV

    // Apply reflection to R: R[k:, :] -= 2*v*(v^T * R[k:, :])
    for (let j = k; j < n; j++) {
      let dot = 0
      for (let i = 0; i < v.length; i++) dot += v[i] * R[k + i][j]
      for (let i = 0; i < v.length; i++) R[k + i][j] -= 2 * v[i] * dot
    }

    // Apply reflection to Q: Q[:, k:] -= 2*(Q[:, k:] * v) * v^T
    for (let i = 0; i < m; i++) {
      let dot = 0
      for (let j = 0; j < v.length; j++) dot += Q[i][k + j] * v[j]
      for (let j = 0; j < v.length; j++) Q[i][k + j] -= 2 * dot * v[j]
    }
  }

  return [Q, R]
}

// ---------------------------------------------------------------------------
// QR iteration for eigenvalues
// ---------------------------------------------------------------------------

/**
 * Compute eigenvalues using QR iteration with shifts.
 * Works for general (symmetric or non-symmetric) matrices.
 * Returns approximate eigenvalues.
 */
export function qrEigenvalues(A: Matrix, maxIterations: number = 200): number[] {
  const n = A.length
  let T = A.map(row => [...row])

  for (let iter = 0; iter < maxIterations; iter++) {
    // Wilkinson shift: use bottom-right element
    const shift = T[n - 1][n - 1]

    // Shift
    for (let i = 0; i < n; i++) T[i][i] -= shift

    const [Q, R] = qrDecomposition(T)
    T = matMul(R, Q)

    // Unshift
    for (let i = 0; i < n; i++) T[i][i] += shift

    // Check convergence: off-diagonal elements should be small
    let offDiag = 0
    for (let i = 0; i < n; i++)
      for (let j = 0; j < n; j++)
        if (i !== j) offDiag += T[i][j] * T[i][j]
    if (offDiag < 1e-20) break
  }

  // Extract eigenvalues from diagonal
  const eigenvalues: number[] = []
  for (let i = 0; i < n; i++) {
    eigenvalues.push(T[i][i])
  }
  return eigenvalues.sort((a, b) => a - b)
}

// ---------------------------------------------------------------------------
// Jacobi SVD
// ---------------------------------------------------------------------------

/**
 * Compute SVD of a symmetric matrix using Jacobi rotations.
 * For symmetric A, returns eigenvalues and eigenvectors.
 * A = U * diag(singularValues) * V^T where U = V for symmetric A.
 */
export function jacobiSVD(A: Matrix, maxIterations: number = 100): {
  eigenvalues: number[]
  eigenvectors: Matrix
} {
  const n = A.length
  let S = A.map(row => [...row])
  const V = identity(n)

  for (let iter = 0; iter < maxIterations; iter++) {
    // Find largest off-diagonal element
    let maxVal = 0
    let p = 0, q = 1
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (Math.abs(S[i][j]) > maxVal) {
          maxVal = Math.abs(S[i][j])
          p = i
          q = j
        }
      }
    }

    if (maxVal < 1e-12) break

    // Compute rotation angle
    const app = S[p][p]
    const aqq = S[q][q]
    const apq = S[p][q]

    let theta: number
    if (Math.abs(app - aqq) < 1e-15) {
      theta = Math.PI / 4
    } else {
      theta = 0.5 * Math.atan2(2 * apq, app - aqq)
    }

    const c = Math.cos(theta)
    const s = Math.sin(theta)

    // Apply Givens rotation: G^T * S * G
    // Update rows and columns p, q
    const newS = S.map(row => [...row])

    for (let i = 0; i < n; i++) {
      const sip = S[i][p]
      const siq = S[i][q]
      newS[i][p] = c * sip + s * siq
      newS[i][q] = -s * sip + c * siq
    }

    for (let j = 0; j < n; j++) {
      const spj = newS[p][j]
      const sqj = newS[q][j]
      newS[p][j] = c * spj + s * sqj
      newS[q][j] = -s * spj + c * sqj
    }

    S = newS

    // Update eigenvectors V = V * G
    for (let i = 0; i < n; i++) {
      const vip = V[i][p]
      const viq = V[i][q]
      V[i][p] = c * vip + s * viq
      V[i][q] = -s * vip + c * viq
    }
  }

  // Collect eigenvalues paired with their eigenvector columns, then sort
  const pairs: { eigenvalue: number; colIndex: number }[] = []
  for (let i = 0; i < n; i++) {
    pairs.push({ eigenvalue: S[i][i], colIndex: i })
  }
  pairs.sort((a, b) => a.eigenvalue - b.eigenvalue)

  // Reorder eigenvectors to match sorted eigenvalues
  const sortedEigenvalues = pairs.map(p => p.eigenvalue)
  const sortedEigenvectors: Matrix = zeros(n, n)
  for (let j = 0; j < n; j++) {
    const srcCol = pairs[j].colIndex
    for (let i = 0; i < n; i++) {
      sortedEigenvectors[i][j] = V[i][srcCol]
    }
  }

  return { eigenvalues: sortedEigenvalues, eigenvectors: sortedEigenvectors }
}

/**
 * Compute singular values of a general matrix A via SVD of A^T * A.
 */
export function singularValues(A: Matrix): number[] {
  const At = transpose(A)
  const AtA = matMul(At, A)
  const { eigenvalues } = jacobiSVD(AtA)
  // Singular values are sqrt of eigenvalues of A^T*A
  return eigenvalues.map(v => Math.sqrt(Math.max(0, v)))
}

// ---------------------------------------------------------------------------
// Condition number
// ---------------------------------------------------------------------------

/**
 * Compute the condition number (2-norm) of a matrix.
 * cond(A) = sigma_max / sigma_min
 */
export function conditionNumber(A: Matrix): number {
  const sv = singularValues(A)
  const max = sv[sv.length - 1]
  const min = sv[0]
  if (min < 1e-15) return Infinity
  return max / min
}

// ---------------------------------------------------------------------------
// Lanczos algorithm
// ---------------------------------------------------------------------------

/**
 * Lanczos algorithm for symmetric matrices.
 * Produces a tridiagonal matrix T such that T = Q^T * A * Q,
 * whose eigenvalues approximate those of A.
 */
export function lanczos(A: Matrix, k: number): {
  alpha: number[]  // diagonal of T
  beta: number[]   // sub/super-diagonal of T
} {
  const n = A.length
  const alpha: number[] = []
  const beta: number[] = []

  // Start with a random (but deterministic) vector
  let v = Array(n).fill(0).map((_, i) => 1 / Math.sqrt(n))
  let vPrev = new Array(n).fill(0)

  for (let j = 0; j < k && j < n; j++) {
    const w = matVecMul(A, v)
    const a = v.reduce((s, vi, i) => s + vi * w[i], 0)
    alpha.push(a)

    // w = w - alpha * v - beta * vPrev
    for (let i = 0; i < n; i++) {
      w[i] = w[i] - a * v[i] - (j > 0 ? beta[j - 1] * vPrev[i] : 0)
    }

    const b = vecNorm(w)
    beta.push(b)

    if (b < 1e-12) break

    vPrev = [...v]
    v = w.map(x => x / b)
  }

  return { alpha, beta }
}

/**
 * Compute eigenvalues of a tridiagonal matrix given its diagonal and sub-diagonal.
 * Uses the characteristic polynomial and bisection (simple approach).
 */
export function tridiagEigenvalues(alpha: number[], beta: number[]): number[] {
  const n = alpha.length
  if (n === 0) return []
  if (n === 1) return [alpha[0]]

  // Build the tridiagonal matrix and use QR on it
  const T = zeros(n, n)
  for (let i = 0; i < n; i++) {
    T[i][i] = alpha[i]
    if (i < n - 1) {
      T[i][i + 1] = beta[i]
      T[i + 1][i] = beta[i]
    }
  }

  return qrEigenvalues(T, 300)
}

// ---------------------------------------------------------------------------
// Sparse matrix operations
// ---------------------------------------------------------------------------

function sparseKey(i: number, j: number): string {
  return `${i},${j}`
}

/** Create a sparse matrix from dense. */
export function sparseFromDense(A: Matrix): SparseMatrix {
  const rows = A.length
  const cols = A[0].length
  const entries = new Map<string, number>()
  for (let i = 0; i < rows; i++)
    for (let j = 0; j < cols; j++)
      if (Math.abs(A[i][j]) > 1e-15)
        entries.set(sparseKey(i, j), A[i][j])
  return { rows, cols, entries }
}

/** Convert sparse matrix to dense. */
export function sparseToDense(S: SparseMatrix): Matrix {
  const A = zeros(S.rows, S.cols)
  for (const [key, val] of S.entries) {
    const [i, j] = key.split(',').map(Number)
    A[i][j] = val
  }
  return A
}

/** Sparse matrix-vector multiplication. */
export function sparseMatVecMul(S: SparseMatrix, v: number[]): number[] {
  const result = new Array(S.rows).fill(0)
  for (const [key, val] of S.entries) {
    const [i, j] = key.split(',').map(Number)
    result[i] += val * v[j]
  }
  return result
}

/** Sparse matrix addition. */
export function sparseAdd(A: SparseMatrix, B: SparseMatrix): SparseMatrix {
  const entries = new Map<string, number>()
  for (const [key, val] of A.entries) entries.set(key, val)
  for (const [key, val] of B.entries) {
    entries.set(key, (entries.get(key) ?? 0) + val)
  }
  // Remove near-zero entries
  for (const [key, val] of entries) {
    if (Math.abs(val) < 1e-15) entries.delete(key)
  }
  return { rows: A.rows, cols: A.cols, entries }
}

/** Sparse matrix transpose. */
export function sparseTranspose(S: SparseMatrix): SparseMatrix {
  const entries = new Map<string, number>()
  for (const [key, val] of S.entries) {
    const [i, j] = key.split(',').map(Number)
    entries.set(sparseKey(j, i), val)
  }
  return { rows: S.cols, cols: S.rows, entries }
}

/** Sparse matrix multiplication. */
export function sparseMatMul(A: SparseMatrix, B: SparseMatrix): SparseMatrix {
  const entries = new Map<string, number>()
  for (const [keyA, valA] of A.entries) {
    const [i, k] = keyA.split(',').map(Number)
    for (const [keyB, valB] of B.entries) {
      const [kB, j] = keyB.split(',').map(Number)
      if (k === kB) {
        const key = sparseKey(i, j)
        entries.set(key, (entries.get(key) ?? 0) + valA * valB)
      }
    }
  }
  for (const [key, val] of entries) {
    if (Math.abs(val) < 1e-15) entries.delete(key)
  }
  return { rows: A.rows, cols: B.cols, entries }
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

function qrDecompositionCorrectness(): boolean {
  // A = Q * R
  const A = [
    [12, -51, 4],
    [6, 167, -68],
    [-4, 24, -41],
  ]
  const [Q, R] = qrDecomposition(A)
  const QR = matMul(Q, R)
  // Check A ≈ QR
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++)
      if (Math.abs(QR[i][j] - A[i][j]) > 1e-8) return false
  return true
}

function qrOrthogonality(): boolean {
  const A = [
    [12, -51, 4],
    [6, 167, -68],
    [-4, 24, -41],
  ]
  const [Q, _R] = qrDecomposition(A)
  // Q^T * Q = I
  const QtQ = matMul(transpose(Q), Q)
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++) {
      const expected = i === j ? 1 : 0
      if (Math.abs(QtQ[i][j] - expected) > 1e-8) return false
    }
  return true
}

function eigenvalueCorrectness(): boolean {
  // Symmetric matrix with known eigenvalues
  // [[4, 1], [1, 3]] has eigenvalues (7+sqrt(5))/2 and (7-sqrt(5))/2
  // = 4.618... and 2.382...
  const A = [
    [4, 1],
    [1, 3],
  ]
  const eigs = qrEigenvalues(A, 500)
  const expected1 = (7 + Math.sqrt(5)) / 2
  const expected2 = (7 - Math.sqrt(5)) / 2
  return Math.abs(eigs[0] - expected2) < 1e-6 && Math.abs(eigs[1] - expected1) < 1e-6
}

function jacobiEigenvalues(): boolean {
  const A = [
    [4, 1],
    [1, 3],
  ]
  const { eigenvalues } = jacobiSVD(A)
  const expected1 = (7 + Math.sqrt(5)) / 2
  const expected2 = (7 - Math.sqrt(5)) / 2
  return Math.abs(eigenvalues[0] - expected2) < 1e-6 && Math.abs(eigenvalues[1] - expected1) < 1e-6
}

function conditionNumberIdentity(): boolean {
  const I = identity(3)
  return Math.abs(conditionNumber(I) - 1) < 1e-8
}

function conditionNumberSingular(): boolean {
  const A = [
    [1, 2],
    [2, 4],
  ]
  return conditionNumber(A) === Infinity || conditionNumber(A) > 1e10
}

function lanczosEigenvalues(): boolean {
  const A = [
    [4, 1, 0],
    [1, 3, 1],
    [0, 1, 2],
  ]
  const { alpha, beta } = lanczos(A, 3)
  const eigs = tridiagEigenvalues(alpha, beta)
  // Compare with QR eigenvalues
  const qrEigs = qrEigenvalues(A, 300)
  for (let i = 0; i < eigs.length; i++) {
    if (Math.abs(eigs[i] - qrEigs[i]) > 0.1) return false
  }
  return true
}

function sparseOperations(): boolean {
  const A = [
    [1, 0, 2],
    [0, 3, 0],
    [4, 0, 5],
  ]
  const SA = sparseFromDense(A)
  // Check round-trip
  const DA = sparseToDense(SA)
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++)
      if (Math.abs(DA[i][j] - A[i][j]) > 1e-10) return false

  // Sparse mat-vec
  const v = [1, 2, 3]
  const result = sparseMatVecMul(SA, v)
  // Expected: [1*1+2*3, 3*2, 4*1+5*3] = [7, 6, 19]
  if (Math.abs(result[0] - 7) > 1e-10) return false
  if (Math.abs(result[1] - 6) > 1e-10) return false
  if (Math.abs(result[2] - 19) > 1e-10) return false

  // Sparse transpose
  const SAt = sparseTranspose(SA)
  const DAt = sparseToDense(SAt)
  for (let i = 0; i < 3; i++)
    for (let j = 0; j < 3; j++)
      if (Math.abs(DAt[i][j] - A[j][i]) > 1e-10) return false

  return true
}

function sparseAddition(): boolean {
  const A = sparseFromDense([[1, 0], [0, 2]])
  const B = sparseFromDense([[0, 3], [4, 0]])
  const C = sparseAdd(A, B)
  const DC = sparseToDense(C)
  return Math.abs(DC[0][0] - 1) < 1e-10 &&
         Math.abs(DC[0][1] - 3) < 1e-10 &&
         Math.abs(DC[1][0] - 4) < 1e-10 &&
         Math.abs(DC[1][1] - 2) < 1e-10
}

function sparseMultiplication(): boolean {
  const A = sparseFromDense([[1, 2], [3, 4]])
  const B = sparseFromDense([[5, 6], [7, 8]])
  const C = sparseMatMul(A, B)
  const DC = sparseToDense(C)
  // Expected: [[19, 22], [43, 50]]
  return Math.abs(DC[0][0] - 19) < 1e-10 &&
         Math.abs(DC[0][1] - 22) < 1e-10 &&
         Math.abs(DC[1][0] - 43) < 1e-10 &&
         Math.abs(DC[1][1] - 50) < 1e-10
}

function singularValuesCorrectness(): boolean {
  // For a diagonal matrix, singular values are the absolute values of diagonal
  const A = [[3, 0], [0, 4]]
  const sv = singularValues(A)
  return Math.abs(sv[0] - 3) < 1e-6 && Math.abs(sv[1] - 4) < 1e-6
}

export function runNumericalLinearAlgebraTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'qr_decomposition_correctness', result: qrDecompositionCorrectness() },
    { name: 'qr_orthogonality', result: qrOrthogonality() },
    { name: 'eigenvalue_correctness', result: eigenvalueCorrectness() },
    { name: 'jacobi_eigenvalues', result: jacobiEigenvalues() },
    { name: 'condition_number_identity', result: conditionNumberIdentity() },
    { name: 'condition_number_singular', result: conditionNumberSingular() },
    { name: 'lanczos_eigenvalues', result: lanczosEigenvalues() },
    { name: 'sparse_operations', result: sparseOperations() },
    { name: 'sparse_addition', result: sparseAddition() },
    { name: 'sparse_multiplication', result: sparseMultiplication() },
    { name: 'singular_values_correctness', result: singularValuesCorrectness() },
  ]
}
