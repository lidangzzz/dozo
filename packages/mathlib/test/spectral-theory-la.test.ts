/**
 * Tests for Linear Algebra Spectral Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createSpectralTheoryEnv,
  powerIteration,
  rayleighQuotient,
  isSymmetric,
  spectralRadius,
  gershgorinDisks,
  isPositiveDefinite,
  isPositiveSemiDefinite,
  choleskyDecomposition,
  tridiagonalize,
  qrAlgorithmEigenvalues,
  svd2x2,
  runSpectralTheoryTheorems,
} from '../src/LinearAlgebra/SpectralTheory.js'

const EPS = 1e-6

describe('Spectral Theory (LinearAlgebra)', () => {
  it('should create spectral theory environment', () => {
    const env = createSpectralTheoryEnv()
    expect(env.has('SpectralMeasure')).toBe(true)
    expect(env.has('Eigenvalue')).toBe(true)
    expect(env.has('SpectralDecomposition')).toBe(true)
    expect(env.has('SpectralTheorem')).toBe(true)
  })

  it('should detect symmetric matrices', () => {
    expect(isSymmetric([[1, 2], [2, 3]])).toBe(true)
    expect(isSymmetric([[1, 2], [3, 4]])).toBe(false)
    expect(isSymmetric([[5]])).toBe(true)
    expect(isSymmetric([[1, 0, 0], [0, 1, 0], [0, 0, 1]])).toBe(true)
    expect(isSymmetric([[1, 2, 3], [2, 4, 5], [3, 5, 6]])).toBe(true)
    expect(isSymmetric([[1, 2, 3], [2, 4, 5], [3, 5, 7]])).toBe(true)
    expect(isSymmetric([[1, 2, 3], [2, 4, 5], [7, 5, 6]])).toBe(false)
  })

  it('should compute Rayleigh quotient', () => {
    const A = [[2, 0], [0, 5]]
    // For eigenvector [1,0], RQ = 2
    expect(rayleighQuotient(A, [1, 0])).toBeCloseTo(2, 8)
    // For eigenvector [0,1], RQ = 5
    expect(rayleighQuotient(A, [0, 1])).toBeCloseTo(5, 8)
    // For identity matrix and any normalized vector, RQ = 1
    expect(rayleighQuotient([[1, 0], [0, 1]], [1, 0])).toBeCloseTo(1, 8)
  })

  it('should find dominant eigenvalue via power iteration', () => {
    // Diagonal matrix: dominant eigenvalue is 5
    const A = [[2, 0], [0, 5]]
    const result = powerIteration(A)
    expect(Math.abs(result.eigenvalue)).toBeCloseTo(5, 4)

    // Another test: [[1,1],[0,3]], dominant eigenvalue = 3
    const B = [[1, 1], [0, 3]]
    const r2 = powerIteration(B, 500)
    expect(r2.eigenvalue).toBeCloseTo(3, 2)
  })

  it('should compute spectral radius', () => {
    expect(spectralRadius([[1, 0], [0, 1]])).toBeCloseTo(1, 4)
    expect(spectralRadius([[2, 0], [0, 3]])).toBeCloseTo(3, 4)
    expect(spectralRadius([[-4, 0], [0, 2]])).toBeCloseTo(4, 4)
    expect(spectralRadius([[0, 0], [0, 0]])).toBeCloseTo(0, 4)
  })

  it('should compute Gershgorin disks', () => {
    const A = [[4, 1], [1, 3]]
    const disks = gershgorinDisks(A)
    expect(disks.length).toBe(2)
    expect(disks[0].center).toBe(4)
    expect(disks[0].radius).toBe(1)
    expect(disks[1].center).toBe(3)
    expect(disks[1].radius).toBe(1)

    // Diagonal matrix: all disks have radius 0
    const D = [[2, 0], [0, 5]]
    const dDisks = gershgorinDisks(D)
    expect(dDisks[0].radius).toBe(0)
    expect(dDisks[1].radius).toBe(0)
  })

  it('should check positive definiteness', () => {
    // Identity is positive definite
    expect(isPositiveDefinite([[1, 0], [0, 1]])).toBe(true)
    // Diagonal with positive entries
    expect(isPositiveDefinite([[2, 0], [0, 3]])).toBe(true)
    // [[4,1],[1,3]] is SPD
    expect(isPositiveDefinite([[4, 1], [1, 3]])).toBe(true)
    // Not symmetric
    expect(isPositiveDefinite([[1, 2], [3, 4]])).toBe(false)
    // [[0,1],[1,0]] is not PD
    expect(isPositiveDefinite([[0, 1], [1, 0]])).toBe(false)
    // Negative diagonal
    expect(isPositiveDefinite([[-1, 0], [0, 1]])).toBe(false)
  })

  it('should check positive semi-definiteness', () => {
    expect(isPositiveSemiDefinite([[1, 0], [0, 1]])).toBe(true)
    expect(isPositiveSemiDefinite([[4, 1], [1, 3]])).toBe(true)
    // [[1,-1],[-1,1]] is PSD (eigenvalues 0, 2)
    expect(isPositiveSemiDefinite([[1, -1], [-1, 1]])).toBe(true)
    // Not symmetric
    expect(isPositiveSemiDefinite([[1, 2], [3, 4]])).toBe(false)
  })

  it('should perform Cholesky decomposition', () => {
    const A = [[4, 2], [2, 3]]
    const L = choleskyDecomposition(A)
    // Check L * L^T = A
    const LLT = L[0].map((_, j) =>
      L.map((row, i) => {
        let sum = 0
        for (let k = 0; k < L.length; k++) sum += L[j][k] * L[i][k]
        return sum
      })
    )
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        expect(LLT[i][j]).toBeCloseTo(A[i][j], 8)
      }
    }

    // L should be lower triangular
    expect(L[0][1]).toBeCloseTo(0, 8)
  })

  it('should tridiagonalize a symmetric matrix', () => {
    const A = [[4, -1, 0], [-1, 4, -1], [0, -1, 4]]
    const T = tridiagonalize(A)
    // Check tridiagonal (off-tridiagonal elements near 0)
    expect(Math.abs(T[0][2])).toBeLessThan(1e-8)
    expect(Math.abs(T[2][0])).toBeLessThan(1e-8)
    // Check symmetry preserved
    expect(T[0][1]).toBeCloseTo(T[1][0], 6)
    expect(T[1][2]).toBeCloseTo(T[2][1], 6)
    // Trace preserved
    const traceA = 4 + 4 + 4
    const traceT = T[0][0] + T[1][1] + T[2][2]
    expect(traceT).toBeCloseTo(traceA, 4)
  })

  it('should compute eigenvalues via QR algorithm', () => {
    // Diagonal: eigenvalues are exactly the diagonal entries
    const eigs1 = qrAlgorithmEigenvalues([[3, 0], [0, 7]])
    expect(eigs1[0]).toBeCloseTo(3, 4)
    expect(eigs1[1]).toBeCloseTo(7, 4)

    // [[4,1],[1,3]]: eigenvalues = 4+sqrt(2)/2+2... let's check sum = trace = 7
    const eigs2 = qrAlgorithmEigenvalues([[4, 1], [1, 3]])
    const sum = eigs2.reduce((a, b) => a + b, 0)
    expect(sum).toBeCloseTo(7, 4)

    // Identity: all eigenvalues = 1
    const eigs3 = qrAlgorithmEigenvalues([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    eigs3.forEach(e => expect(e).toBeCloseTo(1, 4))
  })

  it('should compute SVD for 2x2 matrix', () => {
    // SVD of identity
    const svdId = svd2x2([[1, 0], [0, 1]])
    expect(Math.abs(svdId.S[0][0])).toBeCloseTo(1, 6)
    expect(Math.abs(svdId.S[1][1])).toBeCloseTo(1, 6)

    // SVD of [[2,0],[0,3]]
    const svdDiag = svd2x2([[2, 0], [0, 3]])
    const sigma1 = Math.abs(svdDiag.S[0][0])
    const sigma2 = Math.abs(svdDiag.S[1][1])
    expect(Math.max(sigma1, sigma2)).toBeCloseTo(3, 4)
    expect(Math.min(sigma1, sigma2)).toBeCloseTo(2, 4)

    // Verify A = U * S * Vt
    const A = [[1, 2], [3, 4]]
    const svd = svd2x2(A)
    const US = [
      [svd.U[0][0] * svd.S[0][0] + svd.U[0][1] * svd.S[1][0], svd.U[0][0] * svd.S[0][1] + svd.U[0][1] * svd.S[1][1]],
      [svd.U[1][0] * svd.S[0][0] + svd.U[1][1] * svd.S[1][0], svd.U[1][0] * svd.S[0][1] + svd.U[1][1] * svd.S[1][1]],
    ]
    const USVt = [
      [US[0][0] * svd.Vt[0][0] + US[0][1] * svd.Vt[1][0], US[0][0] * svd.Vt[0][1] + US[0][1] * svd.Vt[1][1]],
      [US[1][0] * svd.Vt[0][0] + US[1][1] * svd.Vt[1][0], US[1][0] * svd.Vt[0][1] + US[1][1] * svd.Vt[1][1]],
    ]
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        expect(USVt[i][j]).toBeCloseTo(A[i][j], 4)
      }
    }
  })

  it('should pass all spectral theory theorem tests', () => {
    const results = runSpectralTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
