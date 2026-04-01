/**
 * Tests for Numerical Linear Algebra
 */

import { describe, it, expect } from 'vitest'
import {
  createNumericalLinearAlgebraEnv,
  type Matrix,
  qrDecomposition,
  qrEigenvalues,
  jacobiSVD,
  singularValues,
  conditionNumber,
  lanczos,
  tridiagEigenvalues,
  sparseFromDense,
  sparseToDense,
  sparseMatVecMul,
  sparseAdd,
  sparseTranspose,
  sparseMatMul,
  runNumericalLinearAlgebraTheorems,
} from '../src/LinearAlgebra/NumericalLinearAlgebra'

describe('Numerical Linear Algebra', () => {
  it('should create environment', () => {
    const env = createNumericalLinearAlgebraEnv()
    expect(env.has('QRDecomposition')).toBe(true)
    expect(env.has('SVD')).toBe(true)
    expect(env.has('KrylovSubspace')).toBe(true)
  })

  // --- QR decomposition ---

  it('should compute QR decomposition correctly', () => {
    const A: Matrix = [
      [12, -51, 4],
      [6, 167, -68],
      [-4, 24, -41],
    ]
    const [Q, R] = qrDecomposition(A)

    // Check Q*R = A
    const QR = Q.map((row, i) =>
      row.map((_, j) =>
        row.reduce((sum, qVal, k) => sum + qVal * R[k][j], 0)
      )
    )
    for (let i = 0; i < 3; i++)
      for (let j = 0; j < 3; j++)
        expect(Math.abs(QR[i][j] - A[i][j])).toBeLessThan(1e-8)
  })

  it('should produce orthogonal Q', () => {
    const A: Matrix = [
      [12, -51, 4],
      [6, 167, -68],
      [-4, 24, -41],
    ]
    const [Q, _R] = qrDecomposition(A)

    // Q^T * Q = I
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        let dot = 0
        for (let k = 0; k < 3; k++) dot += Q[k][i] * Q[k][j]
        const expected = i === j ? 1 : 0
        expect(Math.abs(dot - expected)).toBeLessThan(1e-8)
      }
    }
  })

  it('should produce upper triangular R', () => {
    const A: Matrix = [
      [12, -51, 4],
      [6, 167, -68],
      [-4, 24, -41],
    ]
    const [_Q, R] = qrDecomposition(A)

    // R should be upper triangular
    for (let i = 0; i < 3; i++)
      for (let j = 0; j < i; j++)
        expect(Math.abs(R[i][j])).toBeLessThan(1e-8)
  })

  // --- QR eigenvalues ---

  it('should compute eigenvalues of symmetric matrix', () => {
    const A: Matrix = [
      [4, 1],
      [1, 3],
    ]
    const eigs = qrEigenvalues(A, 500)
    const e1 = (7 - Math.sqrt(5)) / 2
    const e2 = (7 + Math.sqrt(5)) / 2
    expect(Math.abs(eigs[0] - e1)).toBeLessThan(1e-4)
    expect(Math.abs(eigs[1] - e2)).toBeLessThan(1e-4)
  })

  it('should compute eigenvalues of diagonal matrix', () => {
    const A: Matrix = [[5, 0, 0], [0, 3, 0], [0, 0, 1]]
    const eigs = qrEigenvalues(A, 100)
    expect(Math.abs(eigs[0] - 1)).toBeLessThan(1e-4)
    expect(Math.abs(eigs[1] - 3)).toBeLessThan(1e-4)
    expect(Math.abs(eigs[2] - 5)).toBeLessThan(1e-4)
  })

  // --- Jacobi SVD ---

  it('should compute eigenvalues via Jacobi', () => {
    const A: Matrix = [
      [4, 1],
      [1, 3],
    ]
    const { eigenvalues } = jacobiSVD(A)
    const e1 = (7 - Math.sqrt(5)) / 2
    const e2 = (7 + Math.sqrt(5)) / 2
    expect(Math.abs(eigenvalues[0] - e1)).toBeLessThan(1e-6)
    expect(Math.abs(eigenvalues[1] - e2)).toBeLessThan(1e-6)
  })

  it('should compute eigenvectors via Jacobi', () => {
    const A: Matrix = [
      [4, 1],
      [1, 3],
    ]
    const { eigenvalues, eigenvectors } = jacobiSVD(A)

    // Verify A*v = lambda*v for each eigenpair
    for (let k = 0; k < 2; k++) {
      const v = [eigenvectors[0][k], eigenvectors[1][k]]
      const Av = [
        A[0][0] * v[0] + A[0][1] * v[1],
        A[1][0] * v[0] + A[1][1] * v[1],
      ]
      const lambda = eigenvalues[k]
      expect(Math.abs(Av[0] - lambda * v[0])).toBeLessThan(1e-4)
      expect(Math.abs(Av[1] - lambda * v[1])).toBeLessThan(1e-4)
    }
  })

  // --- Singular values ---

  it('should compute singular values', () => {
    const A: Matrix = [[3, 0], [0, 4]]
    const sv = singularValues(A)
    expect(Math.abs(sv[0] - 3)).toBeLessThan(1e-6)
    expect(Math.abs(sv[1] - 4)).toBeLessThan(1e-6)
  })

  it('should compute singular values of general matrix', () => {
    const A: Matrix = [[1, 2], [3, 4]]
    const sv = singularValues(A)
    // Singular values should be positive and sorted
    expect(sv[0]).toBeGreaterThan(0)
    expect(sv[1]).toBeGreaterThan(0)
    expect(sv[0]).toBeLessThanOrEqual(sv[1])
  })

  // --- Condition number ---

  it('should compute condition number of identity as 1', () => {
    const I: Matrix = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    expect(Math.abs(conditionNumber(I) - 1)).toBeLessThan(1e-8)
  })

  it('should detect ill-conditioned matrices', () => {
    const A: Matrix = [[1, 2], [2, 4]] // rank 1
    expect(conditionNumber(A)).toBeGreaterThan(1e10)
  })

  // --- Lanczos ---

  it('should compute Lanczos tridiagonalization', () => {
    const A: Matrix = [
      [4, 1, 0],
      [1, 3, 1],
      [0, 1, 2],
    ]
    const { alpha, beta } = lanczos(A, 3)
    expect(alpha.length).toBe(3)
    expect(beta.length).toBe(3)
  })

  it('should approximate eigenvalues via Lanczos', () => {
    const A: Matrix = [
      [4, 1, 0],
      [1, 3, 1],
      [0, 1, 2],
    ]
    const { alpha, beta } = lanczos(A, 3)
    const eigs = tridiagEigenvalues(alpha, beta)
    const qrEigs = qrEigenvalues(A, 300)
    for (let i = 0; i < eigs.length; i++) {
      expect(Math.abs(eigs[i] - qrEigs[i])).toBeLessThan(0.1)
    }
  })

  // --- Sparse matrix operations ---

  it('should convert sparse to/from dense', () => {
    const A: Matrix = [[1, 0, 2], [0, 3, 0], [4, 0, 5]]
    const SA = sparseFromDense(A)
    const DA = sparseToDense(SA)
    for (let i = 0; i < 3; i++)
      for (let j = 0; j < 3; j++)
        expect(Math.abs(DA[i][j] - A[i][j])).toBeLessThan(1e-10)
  })

  it('should perform sparse matrix-vector multiplication', () => {
    const A: Matrix = [[1, 0, 2], [0, 3, 0], [4, 0, 5]]
    const SA = sparseFromDense(A)
    const v = [1, 2, 3]
    const result = sparseMatVecMul(SA, v)
    // [1*1 + 2*3, 3*2, 4*1 + 5*3] = [7, 6, 19]
    expect(Math.abs(result[0] - 7)).toBeLessThan(1e-10)
    expect(Math.abs(result[1] - 6)).toBeLessThan(1e-10)
    expect(Math.abs(result[2] - 19)).toBeLessThan(1e-10)
  })

  it('should add sparse matrices', () => {
    const A = sparseFromDense([[1, 0], [0, 2]])
    const B = sparseFromDense([[0, 3], [4, 0]])
    const C = sparseAdd(A, B)
    const DC = sparseToDense(C)
    expect(DC[0][0]).toBe(1)
    expect(DC[0][1]).toBe(3)
    expect(DC[1][0]).toBe(4)
    expect(DC[1][1]).toBe(2)
  })

  it('should multiply sparse matrices', () => {
    const A = sparseFromDense([[1, 2], [3, 4]])
    const B = sparseFromDense([[5, 6], [7, 8]])
    const C = sparseMatMul(A, B)
    const DC = sparseToDense(C)
    expect(DC[0][0]).toBe(19)
    expect(DC[0][1]).toBe(22)
    expect(DC[1][0]).toBe(43)
    expect(DC[1][1]).toBe(50)
  })

  it('should transpose sparse matrices', () => {
    const A = sparseFromDense([[1, 2, 3], [4, 5, 6]])
    const AT = sparseTranspose(A)
    const DAT = sparseToDense(AT)
    expect(DAT[0][0]).toBe(1)
    expect(DAT[0][1]).toBe(4)
    expect(DAT[1][0]).toBe(2)
    expect(DAT[1][1]).toBe(5)
    expect(DAT[2][0]).toBe(3)
    expect(DAT[2][1]).toBe(6)
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runNumericalLinearAlgebraTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) console.log('Failed:', failed.map(r => r.name))
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
