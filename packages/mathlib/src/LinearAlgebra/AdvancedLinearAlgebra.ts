/**
 * Advanced Linear Algebra: Tensor Products, Dual Spaces, Bilinear Forms,
 * SVD, LU/Cholesky Decomposition, Schur Form
 * Inspired by mathlib4's LinearAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export type Matrix = number[][]
export type Vec = number[]

export function createAdvancedLinearAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('TensorProduct', eSort(lvlSucc(lvlZero)))
  env.axiom('DualSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('BilinearForm', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

const EPS = 1e-8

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

function matTranspose(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const T = matZero(n, m)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      T[j][i] = A[i][j]
  return T
}

function matMul(A: Matrix, B: Matrix): Matrix {
  const m = A.length
  const n = B[0].length
  const p = B.length
  const C = matZero(m, n)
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

// Determinant via LU (cofactor for small, recursive for general)
function det(A: Matrix): number {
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
// Tensor product (Kronecker product of matrices)
// ---------------------------------------------------------------------------

export function tensorProduct(A: Matrix, B: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const p = B.length
  const q = B[0].length
  const C = matZero(m * p, n * q)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      for (let r = 0; r < p; r++)
        for (let s = 0; s < q; s++)
          C[i * p + r][j * q + s] = A[i][j] * B[r][s]
  return C
}

// Tensor product of vectors (outer product -> matrix)
export function tensorProductVec(a: Vec, b: Vec): Matrix {
  const m = a.length
  const n = b.length
  const C = matZero(m, n)
  for (let i = 0; i < m; i++)
    for (let j = 0; j < n; j++)
      C[i][j] = a[i] * b[j]
  return C
}

// ---------------------------------------------------------------------------
// Dual basis
// ---------------------------------------------------------------------------

export function dualBasis(basis: Matrix): Matrix {
  // Given a matrix whose rows form a basis, compute the dual basis (rows of
  // the inverse transpose). If basis is B (rows = basis vectors), dual basis
  // rows D satisfy D * B^T = I.
  const B = matTranspose(basis) // columns = basis vectors
  // We need D such that D * B = I, so D = B^{-1}
  const invB = invertMatrix(B)
  return invB
}

// Matrix inversion via Gauss-Jordan
function invertMatrix(A: Matrix): Matrix {
  const n = A.length
  const aug = A.map((row, i) => [...row, ...Array(n).fill(0).map((_, j) => i === j ? 1 : 0)])

  for (let col = 0; col < n; col++) {
    // Find pivot
    let maxRow = col
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(aug[row][col]) > Math.abs(aug[maxRow][col])) maxRow = row
    }
    ;[aug[col], aug[maxRow]] = [aug[maxRow], aug[col]]

    const pivot = aug[col][col]
    if (Math.abs(pivot) < EPS) throw new Error('Matrix is singular')
    for (let j = 0; j < 2 * n; j++) aug[col][j] /= pivot

    for (let row = 0; row < n; row++) {
      if (row === col) continue
      const factor = aug[row][col]
      for (let j = 0; j < 2 * n; j++) aug[row][j] -= factor * aug[col][j]
    }
  }

  return aug.map(row => row.slice(n))
}

// ---------------------------------------------------------------------------
// Bilinear forms
// ---------------------------------------------------------------------------

export function bilinearForm(M: Matrix, u: Vec, v: Vec): number {
  // B(u, v) = u^T M v
  const Mv = matVecMul(M, v)
  return vecDot(u, Mv)
}

export function isSymmetricBilinear(M: Matrix): boolean {
  const n = M.length
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      if (Math.abs(M[i][j] - M[j][i]) > EPS) return false
  return true
}

// Sylvester's criterion: A symmetric matrix is positive definite iff all
// leading principal minors are positive.
export function isPositiveDefinite(M: Matrix): boolean {
  if (!isSymmetricBilinear(M)) return false
  const n = M.length
  for (let k = 1; k <= n; k++) {
    const sub = M.slice(0, k).map(row => row.slice(0, k))
    if (det(sub) <= EPS) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Gram matrix
// ---------------------------------------------------------------------------

export function gramMatrix(vectors: Matrix, innerProduct: Matrix): Matrix {
  // G_{ij} = v_i^T M v_j  where M is the inner product matrix
  const n = vectors.length
  const G = matZero(n, n)
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++)
      G[i][j] = bilinearForm(innerProduct, vectors[i], vectors[j])
  return G
}

// ---------------------------------------------------------------------------
// QR decomposition via Householder reflections (more numerically stable)
// ---------------------------------------------------------------------------

function qrDecompose(A: Matrix): { Q: Matrix; R: Matrix } {
  const m = A.length
  const n = A[0].length
  const R = matCopy(A)
  const Q = matIdentity(m)

  for (let col = 0; col < Math.min(m - 1, n); col++) {
    // Extract column below diagonal
    const x: Vec = []
    for (let i = col; i < m; i++) x.push(R[i][col])

    const normX = Math.sqrt(vecDot(x, x))
    if (normX < EPS) continue

    // Householder vector: v = x + sign(x[0]) * ||x|| * e1
    const sign = x[0] >= 0 ? 1 : -1
    const v = [...x]
    v[0] += sign * normX
    const normV = Math.sqrt(vecDot(v, v))
    if (normV < EPS) continue

    for (let i = 0; i < v.length; i++) v[i] /= normV

    // Apply H = I - 2*v*v^T to R[col:, :]
    for (let j = col; j < n; j++) {
      let dot = 0
      for (let i = 0; i < v.length; i++) dot += v[i] * R[col + i][j]
      for (let i = 0; i < v.length; i++) R[col + i][j] -= 2 * v[i] * dot
    }

    // Apply H to Q[:, col:]
    for (let j = 0; j < m; j++) {
      let dot = 0
      for (let i = 0; i < v.length; i++) dot += v[i] * Q[j][col + i]
      for (let i = 0; i < v.length; i++) Q[j][col + i] -= 2 * v[i] * dot
    }
  }

  return { Q, R }
}

// ---------------------------------------------------------------------------
// Eigendecomposition of symmetric matrix via shifted QR iteration
// Returns eigenvalues and eigenvectors (as rows of the returned matrix)
// ---------------------------------------------------------------------------

function eigenSymmetric(A: Matrix, iterations: number = 300): { eigenvalues: number[]; eigenvectors: Matrix } {
  const n = A.length
  let B = matCopy(A)
  let V = matIdentity(n)

  for (let iter = 0; iter < iterations; iter++) {
    // Wilkinson shift: eigenvalue of bottom-right 2x2 closer to B[n-1][n-1]
    const a = B[n - 2][n - 2]
    const b = B[n - 2][n - 1]
    const c = B[n - 1][n - 2]
    const d = B[n - 1][n - 1]
    const trace = a + d
    const detAC = a * d - b * c
    const disc = Math.sqrt(Math.max(0, trace * trace - 4 * detAC))
    const mu1 = (trace + disc) / 2
    const mu2 = (trace - disc) / 2
    const shift = Math.abs(mu1 - d) < Math.abs(mu2 - d) ? mu1 : mu2

    // Shift
    const shifted = matCopy(B)
    for (let i = 0; i < n; i++) shifted[i][i] -= shift

    const { Q, R } = qrDecompose(shifted)
    B = matMul(R, Q)
    // Unshift
    for (let i = 0; i < n; i++) B[i][i] += shift
    V = matMul(V, Q)
  }

  const eigenvalues = B.map((row, i) => row[i])
  return { eigenvalues, eigenvectors: V }
}

// ---------------------------------------------------------------------------
// SVD: singular values via eigendecomposition of A^T A
// ---------------------------------------------------------------------------

export function svd(A: Matrix): { singularValues: number[]; U: Matrix; Sigma: Matrix; V: Matrix } {
  const m = A.length
  const n = A[0].length
  const AtA = matMul(matTranspose(A), A)

  const { eigenvalues, eigenvectors: Vt } = eigenSymmetric(AtA, 300)

  // Pair eigenvalues with eigenvectors and sort by eigenvalue descending
  const pairs = eigenvalues.map((ev, i) => ({ ev, vec: Vt.map((row) => row[i]) }))
  pairs.sort((a, b) => b.ev - a.ev)

  const sortedEigenvalues = pairs.map(p => p.ev)
  const sv = sortedEigenvalues.map(e => Math.sqrt(Math.max(0, e)))

  // V columns = sorted eigenvectors
  const V = matZero(n, n)
  for (let j = 0; j < n; j++) {
    const vec = pairs[j].vec
    for (let i = 0; i < n; i++) V[i][j] = vec[i]
  }

  const k = Math.min(m, n)
  const Sigma = matZero(m, n)
  for (let i = 0; i < k; i++) Sigma[i][i] = sv[i]

  // U columns: for nonzero singular values, u_i = A v_i / sigma_i
  const U = matIdentity(m)
  for (let i = 0; i < k; i++) {
    if (sv[i] > EPS) {
      const vi = V.map(row => row[i])
      const Avi = matVecMul(A, vi)
      for (let j = 0; j < m; j++) {
        U[j][i] = Avi[j] / sv[i]
      }
    }
  }

  return { singularValues: sv, U, Sigma, V }
}

// ---------------------------------------------------------------------------
// Pseudoinverse via SVD
// ---------------------------------------------------------------------------

export function pseudoInverse(A: Matrix): Matrix {
  const m = A.length
  const n = A[0].length
  const { singularValues, U, V } = svd(A)

  // A = U * Sigma * V^T, so A+ = V * Sigma+ * U^T
  // Sigma+ has shape n x m, with 1/sigma_i on diagonal where sigma_i > EPS
  const SigmaPlus = matZero(n, m)
  const k = Math.min(m, n)
  for (let i = 0; i < k; i++) {
    if (singularValues[i] > EPS) {
      SigmaPlus[i][i] = 1 / singularValues[i]
    }
  }

  const UT = matTranspose(U)
  return matMul(matMul(V, SigmaPlus), UT)
}

// ---------------------------------------------------------------------------
// Rank via SVD (count singular values > EPS)
// ---------------------------------------------------------------------------

export function rank(A: Matrix): number {
  const { singularValues } = svd(A)
  if (singularValues.length === 0) return 0
  const maxSv = Math.max(...singularValues)
  const tol = maxSv * 1e-6
  let r = 0
  for (const s of singularValues) {
    if (s > tol) r++
  }
  return r
}

// ---------------------------------------------------------------------------
// Condition number
// ---------------------------------------------------------------------------

export function conditionNumber(A: Matrix): number {
  const { singularValues } = svd(A)
  const nonzero = singularValues.filter(s => s > EPS)
  if (nonzero.length === 0) return Infinity
  return nonzero[0] / nonzero[nonzero.length - 1]
}

// ---------------------------------------------------------------------------
// Schur decomposition verification
// ---------------------------------------------------------------------------

export function schurDecomposition(A: Matrix): { Q: Matrix; T: Matrix; verified: boolean } {
  // Compute approximate Schur form via QR iteration: A = Q T Q^T
  const n = A.length
  let Q = matIdentity(n)
  let T = matCopy(A)

  for (let iter = 0; iter < 200; iter++) {
    const { Q: Qi, R } = qrDecompose(T)
    T = matMul(R, Qi)
    Q = matMul(Q, Qi)
  }

  // Verify: Q T Q^T should approximate A
  const reconstructed = matMul(Q, matMul(T, matTranspose(Q)))
  const verified = matApproxEq(reconstructed, A, 1e-4)

  return { Q, T, verified }
}

// ---------------------------------------------------------------------------
// LU decomposition with partial pivoting
// ---------------------------------------------------------------------------

export function luDecompose(A: Matrix): { L: Matrix; U: Matrix; P: Matrix } {
  const n = A.length
  const U = matCopy(A)
  const L = matIdentity(n)
  // P tracks row swaps as a permutation matrix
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

    // Swap rows in U, L, and perm
    if (maxRow !== col) {
      ;[U[col], U[maxRow]] = [U[maxRow], U[col]]
      ;[perm[col], perm[maxRow]] = [perm[maxRow], perm[col]]
      // Also swap L entries for rows below current column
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
  const P = matZero(n, n)
  for (let i = 0; i < n; i++) P[i][perm[i]] = 1

  return { L, U, P }
}

// ---------------------------------------------------------------------------
// Cholesky decomposition for positive definite matrices
// ---------------------------------------------------------------------------

export function choleskyDecompose(A: Matrix): Matrix {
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
        if (val <= 0) throw new Error('Matrix is not positive definite')
        L[i][j] = Math.sqrt(val)
      } else {
        L[i][j] = (A[i][j] - sum) / L[j][j]
      }
    }
  }

  return L
}

// ---------------------------------------------------------------------------
// Solve Ax = b using LU decomposition
// ---------------------------------------------------------------------------

export function solveLinearSystem(A: Matrix, b: Vec): Vec {
  const n = A.length
  const { L, U, P } = luDecompose(A)

  // Pb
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
      x[i] = 0 // singular case
    } else {
      x[i] = (y[i] - sum) / U[i][i]
    }
  }

  return x
}

// ---------------------------------------------------------------------------
// Theorem tests
// ---------------------------------------------------------------------------

export function runAdvancedLinearAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Tensor product dimension check
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const B: Matrix = [[5, 6], [7, 8]]
    const C = tensorProduct(A, B)
    results.push({
      name: 'tensor_product_dimensions',
      result: C.length === 4 && C[0].length === 4
    })
  }

  // 2. Tensor product values
  {
    const A: Matrix = [[1, 2]]
    const B: Matrix = [[3], [4]]
    const C = tensorProduct(A, B)
    // 1x2 kron 2x1 = 2x2: [[1*3, 2*3],[1*4, 2*4]] = [[3,6],[4,8]]
    results.push({
      name: 'tensor_product_values',
      result: Math.abs(C[0][0] - 3) < EPS && Math.abs(C[0][1] - 6) < EPS &&
              Math.abs(C[1][0] - 4) < EPS && Math.abs(C[1][1] - 8) < EPS
    })
  }

  // 3. Tensor product vector
  {
    const a: Vec = [1, 2]
    const b: Vec = [3, 4]
    const C = tensorProductVec(a, b)
    // Expected: [[3,4],[6,8]]
    results.push({
      name: 'tensor_product_vec',
      result: Math.abs(C[0][0] - 3) < EPS && Math.abs(C[0][1] - 4) < EPS &&
              Math.abs(C[1][0] - 6) < EPS && Math.abs(C[1][1] - 8) < EPS
    })
  }

  // 4. LU decomposition: L*U = P*A
  {
    const A: Matrix = [[2, 1, 1], [4, 3, 3], [8, 7, 9]]
    const { L, U, P } = luDecompose(A)
    const LU = matMul(L, U)
    const PA = matMul(P, A)
    results.push({
      name: 'lu_decomposition_LU_eq_PA',
      result: matApproxEq(LU, PA, 1e-6)
    })
  }

  // 5. Cholesky: L*L^T = A for positive definite A
  {
    const A: Matrix = [[4, 2], [2, 3]]
    const L = choleskyDecompose(A)
    const LLT = matMul(L, matTranspose(L))
    results.push({
      name: 'cholesky_LL_eq_A',
      result: matApproxEq(LLT, A, 1e-6)
    })
  }

  // 6. SVD: singular values are non-negative
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const { singularValues } = svd(A)
    results.push({
      name: 'svd_nonnegative_singular_values',
      result: singularValues.every(s => s >= -EPS)
    })
  }

  // 7. Pseudoinverse: A * A+ * A ≈ A
  {
    const A: Matrix = [[1, 2], [3, 4]]
    const Aplus = pseudoInverse(A)
    const AAplusA = matMul(matMul(A, Aplus), A)
    results.push({
      name: 'pseudoinverse_AAplusA_eq_A',
      result: matApproxEq(AAplusA, A, 1e-3)
    })
  }

  // 8. Condition number of identity is 1
  {
    const I = matIdentity(3)
    const cn = conditionNumber(I)
    results.push({
      name: 'condition_number_identity',
      result: Math.abs(cn - 1) < 1e-3
    })
  }

  // 9. Gram matrix is symmetric
  {
    const vectors: Matrix = [[1, 0], [0, 1], [1, 1]]
    const inner: Matrix = [[1, 0], [0, 1]]
    const G = gramMatrix(vectors, inner)
    results.push({
      name: 'gram_matrix_symmetric',
      result: isSymmetricBilinear(G)
    })
  }

  // 10. Gram matrix of orthonormal basis is identity
  {
    const e1: Vec = [1, 0, 0]
    const e2: Vec = [0, 1, 0]
    const e3: Vec = [0, 0, 1]
    const I3 = matIdentity(3)
    const G = gramMatrix([e1, e2, e3], I3)
    results.push({
      name: 'gram_matrix_orthonormal_is_identity',
      result: matApproxEq(G, I3, 1e-6)
    })
  }

  // 11. Linear system solving: Ax = b
  {
    const A: Matrix = [[2, 1], [5, 3]]
    const b: Vec = [4, 7]
    const x = solveLinearSystem(A, b)
    const Ax = matVecMul(A, x)
    results.push({
      name: 'solve_linear_system',
      result: vecApproxEq(Ax, b, 1e-6)
    })
  }

  // 12. Positive definite check
  {
    const posDef: Matrix = [[4, 2], [2, 3]]
    const notPosDef: Matrix = [[1, 2], [2, 1]]
    results.push({
      name: 'positive_definite_check',
      result: isPositiveDefinite(posDef) && !isPositiveDefinite(notPosDef)
    })
  }

  // 13. Bilinear form symmetry for symmetric matrix
  {
    const M: Matrix = [[2, 1], [1, 3]]
    const u: Vec = [1, 2]
    const v: Vec = [3, 4]
    const buv = bilinearForm(M, u, v)
    const bvu = bilinearForm(M, v, u)
    results.push({
      name: 'bilinear_form_symmetric',
      result: Math.abs(buv - bvu) < EPS
    })
  }

  // 14. Dual basis correctness: D * B^T = I
  {
    const basis: Matrix = [[1, 0], [1, 1]]
    const D = dualBasis(basis)
    const BT = matTranspose(basis)
    const DBT = matMul(D, BT)
    results.push({
      name: 'dual_basis_correctness',
      result: matApproxEq(DBT, matIdentity(2), 1e-6)
    })
  }

  // 15. LU for 3x3 system solve
  {
    const A: Matrix = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]
    const b: Vec = [3, 6, 9]
    const x = solveLinearSystem(A, b)
    const Ax = matVecMul(A, x)
    results.push({
      name: 'solve_3x3_system',
      result: vecApproxEq(Ax, b, 1e-6)
    })
  }

  // 16. Rank of identity
  {
    results.push({
      name: 'rank_of_identity',
      result: rank(matIdentity(3)) === 3
    })
  }

  // 17. Rank of zero matrix
  {
    results.push({
      name: 'rank_of_zero_matrix',
      result: rank(matZero(3, 3)) === 0
    })
  }

  return results
}
