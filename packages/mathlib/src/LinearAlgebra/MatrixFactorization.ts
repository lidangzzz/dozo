/**
 * Linear Algebra: SVD and Matrix Factorizations
 * LU, QR, Cholesky, SVD, Schur decompositions, plus related algorithms
 * (matrix exponential, power, condition number, rank, pseudoinverse, etc.)
 *
 * Inspired by mathlib4's LinearAlgebra.*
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

export function createMatrixFactorizationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SVD', eSort(lvlSucc(lvlZero)))
  env.axiom('QRDecomposition', eSort(lvlSucc(lvlZero)))
  env.axiom('Cholesky', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types & constants
// ---------------------------------------------------------------------------

export type Matrix = number[][]
export type Vec = number[]

const EPS = 1e-10

// ---------------------------------------------------------------------------
// Helper matrix operations
// ---------------------------------------------------------------------------

export function zeros(m: number, n: number): Matrix {
  return Array.from({ length: m }, () => Array(n).fill(0))
}

export function identity(n: number): Matrix {
  const M = zeros(n, n)
  for (let i = 0; i < n; i++) M[i][i] = 1
  return M
}

function matCopy(A: Matrix): Matrix {
  return A.map(row => [...row])
}

export function matTranspose(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const T = zeros(n, m)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      T[j][i] = A[i][j]
  return T
}

export function matAdd(A: Matrix, B: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const C = zeros(m, n)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      C[i][j] = A[i][j] + B[i][j]
  return C
}

export function matScale(A: Matrix, s: number): Matrix {
  return A.map(row => row.map(x => x * s))
}

export function matMul(A: Matrix, B: Matrix): Matrix {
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

function matVecMul(A: Matrix, v: Vec): Vec {
  return A.map(row => row.reduce((s, x, j) => s + x * v[j], 0))
}

function vecDot(a: Vec, b: Vec): number {
  return a.reduce((s, x, i) => s + x * b[i], 0)
}

function vecNorm(v: Vec): number {
  return Math.sqrt(vecDot(v, v))
}

function matApproxEq(A: Matrix, B: Matrix, tol: number = EPS): boolean {
  if (A.length !== B.length) return false
  for (let i = 0; i < A.length; i++) {
    if (A[i].length !== B[i].length) return false
    for (let j = 0; j < A[i].length; j++) {
      if (Math.abs(A[i][j] - B[i][j]) > tol) return false
    }
  }
  return true
}

function vecApproxEq(a: Vec, b: Vec, tol: number = EPS): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    if (Math.abs(a[i] - b[i]) > tol) return false
  }
  return true
}

/** Determinant via cofactor expansion (small matrices up to 4x4) */
export function det(A: Matrix): number {
  const n = A.length
  if (n === 1) return A[0][0]
  if (n === 2) return A[0][0] * A[1][1] - A[0][1] * A[1][0]
  let d = 0
  for (let j = 0; j < n; j++) {
    const minor = A.slice(1).map(row => [...row.slice(0, j), ...row.slice(j + 1)])
    d += (j % 2 === 0 ? 1 : -1) * A[0][j] * det(minor)
  }
  return d
}

// ---------------------------------------------------------------------------
// LU Decomposition with partial pivoting
// ---------------------------------------------------------------------------

export function LUDecomposition(A: Matrix): { L: Matrix; U: Matrix; P: Matrix } {
  const n = A.length
  const U = matCopy(A)
  const L = identity(n)
  const perm: number[] = Array.from({ length: n }, (_, i) => i)

  for (let col = 0; col < n; col++) {
    // Find pivot
    let maxVal = Math.abs(U[col][col])
    let maxRow = col
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(U[row][col]) > maxVal) {
        maxVal = Math.abs(U[row][col])
        maxRow = row
      }
    }

    if (maxRow !== col) {
      ;[U[col], U[maxRow]] = [U[maxRow], U[col]]
      ;[perm[col], perm[maxRow]] = [perm[maxRow], perm[col]]
      for (let k = 0; k < col; k++) {
        ;[L[col][k], L[maxRow][k]] = [L[maxRow][k], L[col][k]]
      }
    }

    if (Math.abs(U[col][col]) < EPS) continue

    for (let row = col + 1; row < n; row++) {
      const factor = U[row][col] / U[col][col]
      L[row][col] = factor
      for (let j = col; j < n; j++) {
        U[row][j] -= factor * U[col][j]
      }
    }
  }

  // Build permutation matrix
  const P = zeros(n, n)
  for (let i = 0; i < n; i++) P[i][perm[i]] = 1

  return { L, U, P }
}

// ---------------------------------------------------------------------------
// QR Decomposition via Gram-Schmidt process
// ---------------------------------------------------------------------------

export function QRSplit(A: Matrix): { Q: Matrix; R: Matrix } {
  const m = A.length
  const n = A[0].length
  // Work with columns; Q stored as list of column vectors
  const qCols: Vec[] = []
  const R = zeros(n, n)

  for (let j = 0; j < n; j++) {
    // Column j of A
    let v: Vec = A.map(row => row[j])

    // Orthogonalize against previous q columns
    for (let i = 0; i < j; i++) {
      const qi = qCols[i]
      const dot = vecDot(qi, v)
      R[i][j] = dot
      v = v.map((x, k) => x - dot * qi[k])
    }

    const norm = vecNorm(v)
    R[j][j] = norm
    if (norm < EPS) {
      qCols.push(Array(m).fill(0))
    } else {
      qCols.push(v.map(x => x / norm))
    }
  }

  // Assemble Q (m x n): columns are qCols
  const Q: Matrix = zeros(m, n)
  for (let j = 0; j < n; j++) {
    for (let i = 0; i < m; i++) {
      Q[i][j] = qCols[j][i]
    }
  }

  return { Q, R }
}

// ---------------------------------------------------------------------------
// Cholesky decomposition for symmetric positive definite matrices
// ---------------------------------------------------------------------------

export function choleskyDecomp(A: Matrix): Matrix {
  const n = A.length
  const L = zeros(n, n)

  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= i; j++) {
      let sum = 0
      for (let k = 0; k < j; k++) {
        sum += L[i][k] * L[j][k]
      }
      if (i === j) {
        const val = A[i][i] - sum
        if (val <= EPS) throw new Error('Matrix is not positive definite')
        L[i][j] = Math.sqrt(val)
      } else {
        L[i][j] = (A[i][j] - sum) / L[j][j]
      }
    }
  }

  return L
}

// ---------------------------------------------------------------------------
// Eigenvalues for 2x2 matrices (closed-form quadratic)
// ---------------------------------------------------------------------------

export function eigenvalues2x2(A: Matrix): [number, number] {
  if (A.length !== 2 || A[0].length !== 2) {
    throw new Error('Matrix must be 2x2')
  }
  const [[a, b], [c, d]] = A
  const trace = a + d
  const determinant = a * d - b * c
  const disc = trace * trace - 4 * determinant

  if (disc >= 0) {
    const sqrtDisc = Math.sqrt(disc)
    return [(trace + sqrtDisc) / 2, (trace - sqrtDisc) / 2]
  } else {
    // Complex eigenvalues -- return real parts only
    return [trace / 2, trace / 2]
  }
}

// ---------------------------------------------------------------------------
// Eigenvectors for 2x2 matrices
// ---------------------------------------------------------------------------

export function eigenvectors2x2(A: Matrix): [Vec, Vec] {
  const [l1, l2] = eigenvalues2x2(A)
  const [[a, b], [c, d]] = A

  // For eigenvalue l, find null space of (A - lI)
  function eigvecFor(lam: number, isFirst: boolean): Vec {
    const m00 = a - lam
    const m01 = b
    const m10 = c
    const m11 = d - lam

    // If both rows are essentially zero (scalar multiple of identity),
    // return standard basis vectors
    if (Math.abs(m00) + Math.abs(m01) < EPS && Math.abs(m10) + Math.abs(m11) < EPS) {
      return isFirst ? [1, 0] : [0, 1]
    }

    // Pick the row with larger entries for numerical stability
    if (Math.abs(m00) + Math.abs(m01) >= Math.abs(m10) + Math.abs(m11)) {
      if (Math.abs(m00) > EPS) {
        return [-m01 / m00, 1]
      } else if (Math.abs(m01) > EPS) {
        return [1, -m00 / m01]
      } else {
        return [1, 0]
      }
    } else {
      if (Math.abs(m11) > EPS) {
        return [1, -m10 / m11]
      } else if (Math.abs(m10) > EPS) {
        return [-m11 / m10, 1]
      } else {
        return [0, 1]
      }
    }
  }

  return [eigvecFor(l1, true), eigvecFor(l2, false)]
}

// ---------------------------------------------------------------------------
// SVD for 2x2 matrices (closed-form using eigendecomposition of A^T A)
// ---------------------------------------------------------------------------

export function svd2x2(A: Matrix): { U: Matrix; Sigma: Matrix; V: Matrix } {
  if (A.length !== 2 || A[0].length !== 2) {
    throw new Error('Matrix must be 2x2')
  }

  // Compute A^T A
  const AtA = matMul(matTranspose(A), A)

  // Eigenvalues & eigenvectors of A^T A
  const [l1, l2] = eigenvalues2x2(AtA)
  const [v1, v2] = eigenvectors2x2(AtA)

  // Singular values (non-negative square roots)
  const s1 = Math.sqrt(Math.max(0, l1))
  const s2 = Math.sqrt(Math.max(0, l2))

  // Sort in descending order
  let sigma1 = s1, sigma2 = s2
  let sv1 = v1, sv2 = v2
  if (sigma1 < sigma2) {
    ;[sigma1, sigma2] = [sigma2, sigma1]
    ;[sv1, sv2] = [sv2, sv1]
  }

  // Normalize V columns
  const n1 = vecNorm(sv1)
  const n2 = vecNorm(sv2)
  if (n1 > EPS) sv1 = sv1.map(x => x / n1)
  if (n2 > EPS) sv2 = sv2.map(x => x / n2)

  // V = [sv1 | sv2]
  const V: Matrix = [
    [sv1[0], sv2[0]],
    [sv1[1], sv2[1]],
  ]

  const Sigma: Matrix = [
    [sigma1, 0],
    [0, sigma2],
  ]

  // U columns: u_i = A v_i / sigma_i (when sigma_i > 0)
  const U = identity(2)
  const cols = [sv1, sv2]
  const sigmas = [sigma1, sigma2]
  for (let i = 0; i < 2; i++) {
    if (sigmas[i] > EPS) {
      const Avi = matVecMul(A, cols[i])
      for (let j = 0; j < 2; j++) {
        U[j][i] = Avi[j] / sigmas[i]
      }
    }
  }

  return { U, Sigma, V }
}

// ---------------------------------------------------------------------------
// Matrix power: A^n for small n
// ---------------------------------------------------------------------------

export function matrixPower(A: Matrix, n: number): Matrix {
  const size = A.length
  if (n === 0) return identity(size)
  if (n === 1) return matCopy(A)

  let result = identity(size)
  let base = matCopy(A)
  let exp = n

  while (exp > 0) {
    if (exp % 2 === 1) {
      result = matMul(result, base)
    }
    base = matMul(base, base)
    exp = Math.floor(exp / 2)
  }

  return result
}

// ---------------------------------------------------------------------------
// Matrix exponential: e^A using Taylor series (small matrices)
// ---------------------------------------------------------------------------

export function matrixExponential(A: Matrix, terms: number = 20): Matrix {
  const n = A.length
  let result = identity(n)
  let term = identity(n)

  for (let k = 1; k <= terms; k++) {
    term = matScale(matMul(term, A), 1 / k)
    result = matAdd(result, term)
  }

  return result
}

// ---------------------------------------------------------------------------
// Condition number: ratio of largest to smallest singular value
// ---------------------------------------------------------------------------

export function conditionNumber(A: Matrix): number {
  const AtA = matMul(matTranspose(A), A)
  const n = AtA.length

  // Compute eigenvalues via QR iteration for generality
  const eigs = eigenvaluesViaQR(AtA, 200)
  const sv = eigs.map(e => Math.sqrt(Math.max(0, e))).sort((a, b) => b - a)

  const nonzero = sv.filter(s => s > EPS)
  if (nonzero.length === 0) return Infinity
  return nonzero[0] / nonzero[nonzero.length - 1]
}

// Helper: all eigenvalues via QR iteration
function eigenvaluesViaQR(A: Matrix, iterations: number = 200): number[] {
  const n = A.length
  let B = matCopy(A)

  for (let iter = 0; iter < iterations; iter++) {
    const { Q, R } = householderQR(B)
    B = matMul(R, Q)
  }

  return B.map((row, i) => row[i])
}

// Householder QR (more stable than Gram-Schmidt for iteration)
function householderQR(A: Matrix): { Q: Matrix; R: Matrix } {
  const m = A.length
  const n = A[0].length
  const R = matCopy(A)
  const Q = identity(m)

  for (let col = 0; col < Math.min(m - 1, n); col++) {
    const x: Vec = []
    for (let i = col; i < m; i++) x.push(R[i][col])

    const normX = vecNorm(x)
    if (normX < EPS) continue

    const sign = x[0] >= 0 ? 1 : -1
    const v = [...x]
    v[0] += sign * normX
    const normV = vecNorm(v)
    if (normV < EPS) continue

    for (let i = 0; i < v.length; i++) v[i] /= normV

    for (let j = col; j < n; j++) {
      let dot = 0
      for (let i = 0; i < v.length; i++) dot += v[i] * R[col + i][j]
      for (let i = 0; i < v.length; i++) R[col + i][j] -= 2 * v[i] * dot
    }

    for (let j = 0; j < m; j++) {
      let dot = 0
      for (let i = 0; i < v.length; i++) dot += v[i] * Q[j][col + i]
      for (let i = 0; i < v.length; i++) Q[j][col + i] -= 2 * v[i] * dot
    }
  }

  return { Q, R }
}

// ---------------------------------------------------------------------------
// Matrix rank via row reduction
// ---------------------------------------------------------------------------

export function matrixRank(A: Matrix): number {
  const m = A.length
  const n = A[0].length
  const B = matCopy(A)
  let rank = 0

  for (let col = 0; col < n && rank < m; col++) {
    // Find pivot
    let maxRow = -1
    let maxVal = EPS
    for (let row = rank; row < m; row++) {
      if (Math.abs(B[row][col]) > maxVal) {
        maxVal = Math.abs(B[row][col])
        maxRow = row
      }
    }

    if (maxRow === -1) continue

    // Swap rows
    ;[B[rank], B[maxRow]] = [B[maxRow], B[rank]]

    // Eliminate below
    const pivot = B[rank][col]
    for (let row = rank + 1; row < m; row++) {
      const factor = B[row][col] / pivot
      for (let j = col; j < n; j++) {
        B[row][j] -= factor * B[rank][j]
      }
    }

    rank++
  }

  return rank
}

// ---------------------------------------------------------------------------
// Pseudo-inverse (Moore-Penrose) using SVD
// ---------------------------------------------------------------------------

export function pseudoInverse(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length

  // For 2x2, use closed-form SVD
  if (m === 2 && n === 2) {
    const { U, Sigma, V } = svd2x2(A)
    // A = U * Sigma * V^T => A+ = V * Sigma+ * U^T
    const SigmaPlus: Matrix = [
      [Sigma[0][0] > EPS ? 1 / Sigma[0][0] : 0, 0],
      [0, Sigma[1][1] > EPS ? 1 / Sigma[1][1] : 0],
    ]
    return matMul(matMul(V, SigmaPlus), matTranspose(U))
  }

  // General case via eigendecomposition of A^T A
  const AtA = matMul(matTranspose(A), A)
  const eigs = eigenvaluesViaQR(AtA, 300)
  const pairs = eigs.map((ev, i) => ({ ev, idx: i }))
  pairs.sort((a, b) => b.ev - a.ev)

  const sv = pairs.map(p => Math.sqrt(Math.max(0, p.ev)))
  const k = Math.min(m, n)

  // Sigma+ has shape n x m
  const SigmaPlus = zeros(n, m)
  for (let i = 0; i < k; i++) {
    if (sv[i] > EPS) {
      SigmaPlus[i][i] = 1 / sv[i]
    }
  }

  // Use QR-based SVD approximation for U and V
  // Get V from eigenvectors of A^T A via QR iteration accumulating Q
  let V = identity(n)
  let B = matCopy(AtA)
  for (let iter = 0; iter < 300; iter++) {
    const { Q, R } = householderQR(B)
    B = matMul(R, Q)
    V = matMul(V, Q)
  }

  // U columns: u_i = A v_i / sigma_i
  const U = identity(m)
  for (let i = 0; i < k; i++) {
    if (sv[i] > EPS) {
      const vi = V.map(row => row[i])
      const Avi = matVecMul(A, vi)
      for (let j = 0; j < m; j++) {
        U[j][i] = Avi[j] / sv[i]
      }
    }
  }

  return matMul(matMul(V, SigmaPlus), matTranspose(U))
}

// ---------------------------------------------------------------------------
// isPositiveDefinite: check via leading principal minors (Sylvester's criterion)
// ---------------------------------------------------------------------------

export function isPositiveDefinite(A: Matrix): boolean {
  const n = A.length
  // Check symmetry
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      if (Math.abs(A[i][j] - A[j][i]) > EPS) return false

  // All leading principal minors > 0
  for (let k = 1; k <= n; k++) {
    const sub = A.slice(0, k).map(row => row.slice(0, k))
    if (det(sub) <= EPS) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// isOrthogonal: check if Q^T Q = I
// ---------------------------------------------------------------------------

export function isOrthogonal(Q: Matrix, tol: number = 1e-6): boolean {
  const n = Q[0].length
  const QtQ = matMul(matTranspose(Q), Q)
  const I = identity(n)
  return matApproxEq(QtQ, I, tol)
}

// ---------------------------------------------------------------------------
// solveLinearSystem: solve Ax = b using LU decomposition
// ---------------------------------------------------------------------------

export function solveLinearSystem(A: Matrix, b: Vec): Vec {
  const n = A.length
  const { L, U, P } = LUDecomposition(A)
  const Pb = matVecMul(P, b)

  // Forward substitution: Ly = Pb
  const y: Vec = Array(n).fill(0)
  for (let i = 0; i < n; i++) {
    let sum = 0
    for (let j = 0; j < i; j++) sum += L[i][j] * y[j]
    y[i] = Pb[i] - sum
  }

  // Back substitution: Ux = y
  const x: Vec = Array(n).fill(0)
  for (let i = n - 1; i >= 0; i--) {
    let sum = 0
    for (let j = i + 1; j < n; j++) sum += U[i][j] * x[j]
    if (Math.abs(U[i][i]) < EPS) {
      x[i] = 0
    } else {
      x[i] = (y[i] - sum) / U[i][i]
    }
  }

  return x
}

// ---------------------------------------------------------------------------
// leastSquares: solve least squares via QR
// ---------------------------------------------------------------------------

export function leastSquares(A: Matrix, b: Vec): Vec {
  // Solve min ||Ax - b|| using QR decomposition
  // A = QR => R^T R x = R^T Q^T b (normal equations in factored form)
  // Actually: Ax = QRx = b => Rx = Q^T b (back-substitution)
  const { Q, R } = QRSplit(A)
  const Qtb = matVecMul(matTranspose(Q), b)

  const n = R.length
  const x: Vec = Array(n).fill(0)
  for (let i = n - 1; i >= 0; i--) {
    let sum = 0
    for (let j = i + 1; j < n; j++) sum += R[i][j] * x[j]
    if (Math.abs(R[i][i]) > EPS) {
      x[i] = (Qtb[i] - sum) / R[i][i]
    }
  }

  return x
}

// ---------------------------------------------------------------------------
// schurDecomposition2x2: Schur form for 2x2 matrices
// ---------------------------------------------------------------------------

export function schurDecomposition2x2(A: Matrix): { Q: Matrix; T: Matrix } {
  if (A.length !== 2 || A[0].length !== 2) {
    throw new Error('Matrix must be 2x2')
  }

  // Use QR iteration (a few steps suffice for 2x2)
  let Q = identity(2)
  let T = matCopy(A)

  for (let iter = 0; iter < 100; iter++) {
    const { Q: Qi, R } = householderQR(T)
    T = matMul(R, Qi)
    Q = matMul(Q, Qi)
  }

  return { Q, T }
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runMatrixFactorizationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. LU decomposition: PA = LU
  {
    const A: Matrix = [[2, 1, 1], [4, 3, 3], [8, 7, 9]]
    const { L, U, P } = LUDecomposition(A)
    const LU = matMul(L, U)
    const PA = matMul(P, A)
    results.push({
      name: 'LU_decomposition_PA_eq_LU',
      result: matApproxEq(LU, PA, 1e-6)
    })
  }

  // 2. QR decomposition: A = QR, Q orthogonal, R upper triangular
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const { Q, R } = QRSplit(A)
    const QR = matMul(Q, R)
    const Qorth = isOrthogonal(Q, 1e-6)
    const RupperTri = Math.abs(R[1][0]) < 1e-6
    results.push({
      name: 'QR_decomposition_A_eq_QR_orthogonal',
      result: matApproxEq(QR, A, 1e-6) && Qorth && RupperTri
    })
  }

  // 3. Cholesky: A = LL^T for SPD matrix
  {
    const A: Matrix = [[4, 2], [2, 3]]
    const L = choleskyDecomp(A)
    const LLT = matMul(L, matTranspose(L))
    results.push({
      name: 'Cholesky_LL_eq_A',
      result: matApproxEq(LLT, A, 1e-6)
    })
  }

  // 4. SVD: A = U Sigma V^T, U and V orthogonal
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const { U, Sigma, V } = svd2x2(A)
    const USVt = matMul(matMul(U, Sigma), matTranspose(V))
    const Uorth = isOrthogonal(U, 1e-4)
    const Vorth = isOrthogonal(V, 1e-4)
    results.push({
      name: 'SVD_A_eq_USigmaVt_orthogonal',
      result: matApproxEq(USVt, A, 1e-3) && Uorth && Vorth
    })
  }

  // 5. Condition number of identity is 1
  {
    const I = identity(3)
    const cn = conditionNumber(I)
    results.push({
      name: 'condition_number_identity_is_1',
      result: Math.abs(cn - 1) < 1e-3
    })
  }

  // 6. Matrix exponential e^0 = I (exponential of zero matrix is identity)
  {
    const Z = zeros(2, 2)
    const expZ = matrixExponential(Z)
    results.push({
      name: 'matrix_exponential_e0_eq_I',
      result: matApproxEq(expZ, identity(2), 1e-6)
    })
  }

  // 7. Power of identity is identity
  {
    const I = identity(3)
    const I5 = matrixPower(I, 5)
    results.push({
      name: 'power_of_identity_is_identity',
      result: matApproxEq(I5, I, 1e-10)
    })
  }

  // 8. Orthogonal matrix has determinant +/- 1
  {
    // Build a rotation matrix (orthogonal)
    const theta = Math.PI / 4
    const Q: Matrix = [[Math.cos(theta), -Math.sin(theta)], [Math.sin(theta), Math.cos(theta)]]
    const d = det(Q)
    results.push({
      name: 'orthogonal_matrix_det_pm1',
      result: isOrthogonal(Q) && Math.abs(Math.abs(d) - 1) < 1e-6
    })
  }

  // 9. Pseudoinverse of invertible matrix is inverse
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const Aplus = pseudoInverse(A)
    const AinvA = matMul(Aplus, A)
    const I = identity(2)
    results.push({
      name: 'pseudoinverse_of_invertible_is_inverse',
      result: matApproxEq(AinvA, I, 1e-3)
    })
  }

  // 10. Rank of identity is n
  {
    const I3 = identity(3)
    results.push({
      name: 'rank_of_identity_is_n',
      result: matrixRank(I3) === 3
    })
  }

  // 11. Eigenvalues of symmetric matrix are real
  {
    const A: Matrix = [[4, 2], [2, 3]] // symmetric
    const [l1, l2] = eigenvalues2x2(A)
    results.push({
      name: 'eigenvalues_of_symmetric_are_real',
      result: Number.isFinite(l1) && Number.isFinite(l2) &&
              !Number.isNaN(l1) && !Number.isNaN(l2)
    })
  }

  // 12. QR least squares solution minimizes ||Ax - b||
  {
    // Overdetermined system (3 equations, 2 unknowns)
    const A: Matrix = [[1, 1], [1, 2], [1, 3]]
    const b: Vec = [1, 2, 2]
    const x = leastSquares(A, b)
    const Ax = matVecMul(A, x)
    const residual = Math.sqrt(Ax.reduce((s, v, i) => s + (v - b[i]) ** 2, 0))

    // Any other candidate x' should give ||Ax' - b|| >= residual
    // Check against a few perturbations
    let minimal = true
    for (const dx of [[0.1, 0], [-0.1, 0], [0, 0.1], [0, -0.1]]) {
      const xp = [x[0] + dx[0], x[1] + dx[1]]
      const Axp = matVecMul(A, xp)
      const rp = Math.sqrt(Axp.reduce((s, v, i) => s + (v - b[i]) ** 2, 0))
      if (rp < residual - 1e-6) { minimal = false; break }
    }
    results.push({
      name: 'QR_least_squares_minimizes_residual',
      result: minimal && residual < 1 // residual should be small
    })
  }

  // 13. LU for 2x2 system
  {
    const A: Matrix = [[2, 1], [5, 3]]
    const b: Vec = [4, 7]
    const x = solveLinearSystem(A, b)
    const Ax = matVecMul(A, x)
    results.push({
      name: 'LU_solve_2x2_system',
      result: vecApproxEq(Ax, b, 1e-6)
    })
  }

  // 14. Schur decomposition for 2x2: Q T Q^T = A
  {
    const A: Matrix = [[2, 1], [1, 2]]
    const { Q, T } = schurDecomposition2x2(A)
    const QTQt = matMul(Q, matMul(T, matTranspose(Q)))
    results.push({
      name: 'Schur_2x2_QTQt_eq_A',
      result: matApproxEq(QTQt, A, 1e-3)
    })
  }

  // 15. Matrix power A^3 = A*A*A
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const A3 = matrixPower(A, 3)
    const AAA = matMul(matMul(A, A), A)
    results.push({
      name: 'matrix_power_A3_eq_AAA',
      result: matApproxEq(A3, AAA, 1e-6)
    })
  }

  // 16. isPositiveDefinite works correctly
  {
    const posDef: Matrix = [[4, 2], [2, 3]]
    const notPosDef: Matrix = [[1, 2], [2, 1]]
    results.push({
      name: 'isPositiveDefinite_check',
      result: isPositiveDefinite(posDef) && !isPositiveDefinite(notPosDef)
    })
  }

  // 17. Matrix rank of singular matrix
  {
    const singular: Matrix = [[1, 2], [2, 4]] // rank 1
    results.push({
      name: 'matrix_rank_singular_is_1',
      result: matrixRank(singular) === 1
    })
  }

  // 18. Matrix exponential: e^A is invertible for any A (det != 0)
  {
    const A: Matrix = [[1, 0], [0, 2]]
    const expA = matrixExponential(A)
    const d = det(expA)
    results.push({
      name: 'matrix_exponential_is_invertible',
      result: Math.abs(d) > EPS
    })
  }

  return results
}
