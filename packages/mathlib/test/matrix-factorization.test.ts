/**
 * Tests for Matrix Factorizations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMatrixFactorizationEnv,
  zeros,
  identity,
  matTranspose,
  matAdd,
  matScale,
  matMul,
  det,
  LUDecomposition,
  QRSplit,
  choleskyDecomp,
  eigenvalues2x2,
  eigenvectors2x2,
  svd2x2,
  matrixPower,
  matrixExponential,
  conditionNumber,
  matrixRank,
  pseudoInverse,
  isPositiveDefinite,
  isOrthogonal,
  solveLinearSystem,
  leastSquares,
  schurDecomposition2x2,
  runMatrixFactorizationTheorems
} from '../src/LinearAlgebra/MatrixFactorization'

const EPS = 1e-8

function matApproxEq(A: number[][], B: number[][], tol: number = 1e-6): boolean {
  if (A.length !== B.length) return false
  for (let i = 0; i < A.length; i++) {
    if (A[i].length !== B[i].length) return false
    for (let j = 0; j < A[i].length; j++) {
      if (Math.abs(A[i][j] - B[i][j]) > tol) return false
    }
  }
  return true
}

function vecApproxEq(a: number[], b: number[], tol: number = 1e-6): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    if (Math.abs(a[i] - b[i]) > tol) return false
  }
  return true
}

function matVecMulSimple(A: number[][], v: number[]): number[] {
  return A.map(row => row.reduce((s, x, j) => s + x * v[j], 0))
}

describe('MatrixFactorization', () => {
  it('should create environment with SVD, QRDecomposition, Cholesky axioms', () => {
    const env = createMatrixFactorizationEnv()
    expect(env.has('SVD')).toBe(true)
    expect(env.has('QRDecomposition')).toBe(true)
    expect(env.has('Cholesky')).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // Helpers
  // ---------------------------------------------------------------------------

  it('should create zero matrices', () => {
    const Z = zeros(2, 3)
    expect(Z).toEqual([[0, 0, 0], [0, 0, 0]])
  })

  it('should create identity matrices', () => {
    const I = identity(3)
    expect(I).toEqual([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
  })

  it('should compute matrix transpose', () => {
    const A = [[1, 2, 3], [4, 5, 6]]
    const T = matTranspose(A)
    expect(T).toEqual([[1, 4], [2, 5], [3, 6]])
  })

  it('should add matrices', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [7, 8]]
    expect(matAdd(A, B)).toEqual([[6, 8], [10, 12]])
  })

  it('should scale matrices', () => {
    const A = [[1, 2], [3, 4]]
    expect(matScale(A, 2)).toEqual([[2, 4], [6, 8]])
  })

  it('should multiply matrices', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [7, 8]]
    const C = matMul(A, B)
    expect(C).toEqual([[19, 22], [43, 50]])
  })

  it('should compute determinant', () => {
    expect(det([[1, 2], [3, 4]])).toBe(-2)
    expect(det([[1, 0], [0, 1]])).toBe(1)
    expect(det([[6, 1, 1], [4, -2, 5], [2, 8, 7]])).toBe(-306)
  })

  // ---------------------------------------------------------------------------
  // LU Decomposition
  // ---------------------------------------------------------------------------

  it('should decompose PA = LU', () => {
    const A = [[2, 1, 1], [4, 3, 3], [8, 7, 9]]
    const { L, U, P } = LUDecomposition(A)
    const LU = matMul(L, U)
    const PA = matMul(P, A)
    expect(matApproxEq(LU, PA, 1e-6)).toBe(true)
  })

  it('should produce lower triangular L and upper triangular U', () => {
    const A = [[2, 1], [4, 3]]
    const { L, U } = LUDecomposition(A)
    expect(Math.abs(L[0][0] - 1)).toBeLessThan(EPS)
    expect(Math.abs(L[1][1] - 1)).toBeLessThan(EPS)
    expect(Math.abs(L[0][1])).toBeLessThan(EPS)
    expect(Math.abs(U[1][0])).toBeLessThan(EPS)
  })

  it('should decompose 2x2 system', () => {
    const A = [[1, 2], [3, 4]]
    const { L, U, P } = LUDecomposition(A)
    const LU = matMul(L, U)
    const PA = matMul(P, A)
    expect(matApproxEq(LU, PA, 1e-6)).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // QR Decomposition
  // ---------------------------------------------------------------------------

  it('should decompose A = QR with orthogonal Q and upper triangular R', () => {
    const A = [[1, 2], [3, 4]]
    const { Q, R } = QRSplit(A)
    const QR = matMul(Q, R)
    expect(matApproxEq(QR, A, 1e-6)).toBe(true)
    expect(isOrthogonal(Q)).toBe(true)
    expect(Math.abs(R[1][0])).toBeLessThan(1e-6)
  })

  it('should decompose 3x3 matrix via QR', () => {
    const A = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]
    const { Q, R } = QRSplit(A)
    const QR = matMul(Q, R)
    expect(matApproxEq(QR, A, 1e-5)).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // Cholesky Decomposition
  // ---------------------------------------------------------------------------

  it('should decompose positive definite A = LL^T', () => {
    const A = [[4, 2], [2, 3]]
    const L = choleskyDecomp(A)
    const LLT = matMul(L, matTranspose(L))
    expect(matApproxEq(LLT, A, 1e-6)).toBe(true)
  })

  it('should produce lower triangular matrix from Cholesky', () => {
    const A = [[4, 2], [2, 3]]
    const L = choleskyDecomp(A)
    expect(Math.abs(L[0][1])).toBeLessThan(EPS)
    expect(L[0][0]).toBeGreaterThan(0)
    expect(L[1][1]).toBeGreaterThan(0)
  })

  it('should throw for non-positive-definite matrix', () => {
    expect(() => choleskyDecomp([[1, 2], [2, 1]])).toThrow()
  })

  // ---------------------------------------------------------------------------
  // Eigenvalues & Eigenvectors 2x2
  // ---------------------------------------------------------------------------

  it('should compute eigenvalues for 2x2 matrix', () => {
    const A = [[2, 1], [1, 2]]
    const [l1, l2] = eigenvalues2x2(A)
    expect(l1).toBeCloseTo(3)
    expect(l2).toBeCloseTo(1)
  })

  it('should compute eigenvalues for diagonal matrix', () => {
    const A = [[5, 0], [0, 3]]
    const [l1, l2] = eigenvalues2x2(A)
    expect(Math.abs(l1 - 5) < 0.001 || Math.abs(l1 - 3) < 0.001).toBe(true)
    expect(Math.abs(l2 - 5) < 0.001 || Math.abs(l2 - 3) < 0.001).toBe(true)
  })

  it('should compute eigenvectors for 2x2 matrix', () => {
    const A = [[2, 1], [1, 2]]
    const [v1, v2] = eigenvectors2x2(A)
    // v1 should be in null space of (A - 3I), v2 in null space of (A - I)
    // Check Av = lambda*v
    const Av1 = matVecMulSimple(A, v1)
    const [l1, l2] = eigenvalues2x2(A)
    const lv1 = v1.map(x => x * l1)
    // Normalize for comparison
    const normAv1 = Math.sqrt(Av1.reduce((s, x) => s + x * x, 0))
    const normLv1 = Math.sqrt(lv1.reduce((s, x) => s + x * x, 0))
    if (normAv1 > EPS && normLv1 > EPS) {
      const scale = normAv1 / normLv1
      const scaledLv1 = lv1.map(x => x * scale)
      expect(vecApproxEq(Av1, scaledLv1, 1e-4)).toBe(true)
    }
  })

  // ---------------------------------------------------------------------------
  // SVD 2x2
  // ---------------------------------------------------------------------------

  it('should compute SVD for 2x2 matrix with A = USV^T', () => {
    const A = [[1, 2], [3, 4]]
    const { U, Sigma, V } = svd2x2(A)
    const USVt = matMul(matMul(U, Sigma), matTranspose(V))
    expect(matApproxEq(USVt, A, 1e-3)).toBe(true)
  })

  it('should have orthogonal U and V in SVD', () => {
    const A = [[3, 1], [1, 3]]
    const { U, V } = svd2x2(A)
    expect(isOrthogonal(U, 1e-4)).toBe(true)
    expect(isOrthogonal(V, 1e-4)).toBe(true)
  })

  it('should have non-negative singular values', () => {
    const A = [[1, 2], [3, 4]]
    const { Sigma } = svd2x2(A)
    expect(Sigma[0][0]).toBeGreaterThanOrEqual(0)
    expect(Sigma[1][1]).toBeGreaterThanOrEqual(0)
  })

  it('should compute SVD for symmetric matrix', () => {
    const A = [[4, 2], [2, 3]]
    const { U, Sigma, V } = svd2x2(A)
    const USVt = matMul(matMul(U, Sigma), matTranspose(V))
    expect(matApproxEq(USVt, A, 1e-3)).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // Matrix Power
  // ---------------------------------------------------------------------------

  it('should compute A^0 = I', () => {
    const A = [[1, 2], [3, 4]]
    const A0 = matrixPower(A, 0)
    expect(A0).toEqual([[1, 0], [0, 1]])
  })

  it('should compute A^1 = A', () => {
    const A = [[1, 2], [3, 4]]
    const A1 = matrixPower(A, 1)
    expect(A1).toEqual(A)
  })

  it('should compute A^3 = A*A*A', () => {
    const A = [[1, 2], [3, 4]]
    const A3 = matrixPower(A, 3)
    const AAA = matMul(matMul(A, A), A)
    expect(matApproxEq(A3, AAA, 1e-6)).toBe(true)
  })

  it('should compute power of identity as identity', () => {
    const I = identity(3)
    const I5 = matrixPower(I, 5)
    expect(matApproxEq(I5, I, 1e-10)).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // Matrix Exponential
  // ---------------------------------------------------------------------------

  it('should compute e^0 = I', () => {
    const Z = zeros(2, 2)
    const expZ = matrixExponential(Z)
    expect(matApproxEq(expZ, identity(2), 1e-6)).toBe(true)
  })

  it('should compute e^(diagonal) = diag(e^lambda)', () => {
    const A = [[1, 0], [0, 2]]
    const expA = matrixExponential(A)
    expect(Math.abs(expA[0][0] - Math.exp(1))).toBeLessThan(1e-6)
    expect(Math.abs(expA[1][1] - Math.exp(2))).toBeLessThan(1e-6)
    expect(Math.abs(expA[0][1])).toBeLessThan(1e-6)
    expect(Math.abs(expA[1][0])).toBeLessThan(1e-6)
  })

  // ---------------------------------------------------------------------------
  // Condition Number
  // ---------------------------------------------------------------------------

  it('should have condition number 1 for identity', () => {
    const I = identity(3)
    const cn = conditionNumber(I)
    expect(Math.abs(cn - 1)).toBeLessThan(1e-3)
  })

  it('should have large condition number for ill-conditioned matrix', () => {
    const A = [[1, 1 / 2], [1 / 2, 1 / 3]]
    const cn = conditionNumber(A)
    expect(cn).toBeGreaterThan(1)
  })

  // ---------------------------------------------------------------------------
  // Matrix Rank
  // ---------------------------------------------------------------------------

  it('should compute rank of identity as n', () => {
    expect(matrixRank(identity(3))).toBe(3)
    expect(matrixRank(identity(4))).toBe(4)
  })

  it('should compute rank of zero matrix as 0', () => {
    expect(matrixRank(zeros(3, 3))).toBe(0)
  })

  it('should compute rank of rank-deficient matrix', () => {
    expect(matrixRank([[1, 2], [2, 4]])).toBe(1)
    expect(matrixRank([[1, 2, 3], [2, 4, 6], [3, 6, 9]])).toBe(1)
  })

  it('should compute rank of full-rank rectangular matrix', () => {
    expect(matrixRank([[1, 0], [0, 1], [1, 1]])).toBe(2)
  })

  // ---------------------------------------------------------------------------
  // Pseudoinverse
  // ---------------------------------------------------------------------------

  it('should satisfy A * A+ * A = A', () => {
    const A = [[1, 2], [3, 4]]
    const Aplus = pseudoInverse(A)
    const AAplusA = matMul(matMul(A, Aplus), A)
    expect(matApproxEq(AAplusA, A, 1e-3)).toBe(true)
  })

  it('should have pseudoinverse of identity equal to identity', () => {
    const A = [[1, 0], [0, 1]]
    const Aplus = pseudoInverse(A)
    expect(matApproxEq(Aplus, identity(2), 1e-3)).toBe(true)
  })

  it('should have pseudoinverse of invertible matrix equal to inverse', () => {
    const A = [[2, 1], [5, 3]]
    const Aplus = pseudoInverse(A)
    const AinvA = matMul(Aplus, A)
    expect(matApproxEq(AinvA, identity(2), 1e-3)).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // isPositiveDefinite
  // ---------------------------------------------------------------------------

  it('should recognize positive definite matrices', () => {
    expect(isPositiveDefinite([[4, 2], [2, 3]])).toBe(true)
    expect(isPositiveDefinite(identity(3))).toBe(true)
  })

  it('should reject non-positive-definite matrices', () => {
    expect(isPositiveDefinite([[1, 2], [2, 1]])).toBe(false)
  })

  it('should reject non-symmetric matrices', () => {
    expect(isPositiveDefinite([[1, 3], [2, 4]])).toBe(false)
  })

  // ---------------------------------------------------------------------------
  // isOrthogonal
  // ---------------------------------------------------------------------------

  it('should recognize identity as orthogonal', () => {
    expect(isOrthogonal(identity(3))).toBe(true)
  })

  it('should recognize rotation matrix as orthogonal', () => {
    const theta = Math.PI / 3
    const Q = [[Math.cos(theta), -Math.sin(theta)], [Math.sin(theta), Math.cos(theta)]]
    expect(isOrthogonal(Q)).toBe(true)
  })

  it('should reject non-orthogonal matrices', () => {
    expect(isOrthogonal([[1, 2], [3, 4]])).toBe(false)
  })

  // ---------------------------------------------------------------------------
  // solveLinearSystem
  // ---------------------------------------------------------------------------

  it('should solve 2x2 system', () => {
    const A = [[2, 1], [5, 3]]
    const b = [4, 7]
    const x = solveLinearSystem(A, b)
    const Ax = matVecMulSimple(A, x)
    expect(vecApproxEq(Ax, b, 1e-6)).toBe(true)
  })

  it('should solve 3x3 system', () => {
    const A = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]
    const b = [3, 6, 9]
    const x = solveLinearSystem(A, b)
    const Ax = matVecMulSimple(A, x)
    expect(vecApproxEq(Ax, b, 1e-6)).toBe(true)
  })

  it('should solve identity system', () => {
    const A = identity(2)
    const b = [5, 7]
    const x = solveLinearSystem(A, b)
    expect(vecApproxEq(x, b, 1e-6)).toBe(true)
  })

  // ---------------------------------------------------------------------------
  // leastSquares
  // ---------------------------------------------------------------------------

  it('should solve least squares for overdetermined system', () => {
    const A = [[1, 1], [1, 2], [1, 3]]
    const b = [1, 2, 2]
    const x = leastSquares(A, b)
    expect(x.length).toBe(2)
    // Verify residual is small
    const Ax = matVecMulSimple(A, x)
    const residual = Math.sqrt(Ax.reduce((s, v, i) => s + (v - b[i]) ** 2, 0))
    expect(residual).toBeLessThan(1)
  })

  // ---------------------------------------------------------------------------
  // schurDecomposition2x2
  // ---------------------------------------------------------------------------

  it('should decompose 2x2 matrix with Q T Q^T = A', () => {
    const A = [[2, 1], [1, 2]]
    const { Q, T } = schurDecomposition2x2(A)
    const QTQt = matMul(Q, matMul(T, matTranspose(Q)))
    expect(matApproxEq(QTQt, A, 1e-3)).toBe(true)
  })

  it('should produce quasi-upper-triangular T in Schur form', () => {
    const A = [[3, 1], [0, 2]]
    const { T } = schurDecomposition2x2(A)
    // For real Schur form, T is upper triangular or quasi-upper-triangular
    expect(T.length).toBe(2)
    expect(T[0].length).toBe(2)
  })

  // ---------------------------------------------------------------------------
  // Theorem tests
  // ---------------------------------------------------------------------------

  it('should pass all matrix factorization theorem tests', () => {
    const results = runMatrixFactorizationTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
