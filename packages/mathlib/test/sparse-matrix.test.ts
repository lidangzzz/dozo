/**
 * Tests for Linear Algebra Sparse Matrix operations
 */

import { describe, it, expect } from 'vitest'
import {
  createSparseMatrixEnv,
  sparseFromDense,
  sparseToDense,
  sparseAdd,
  sparseMul,
  sparseTranspose,
  sparseScale,
  sparseGaussianElim,
  sparseSolve,
  sparseIdentity,
  sparseDiagonal,
  sparseTrace,
  sparsity,
  compressCSR,
  runSparseMatrixTheorems,
} from '../src/LinearAlgebra/SparseMatrix.js'

describe('Sparse Matrix (LinearAlgebra)', () => {
  it('should create sparse matrix environment', () => {
    const env = createSparseMatrixEnv()
    expect(env.has('SparseMatrix')).toBe(true)
    expect(env.has('CompressedStorage')).toBe(true)
    expect(env.has('SparseSolve')).toBe(true)
  })

  it('should convert dense to sparse and back', () => {
    const dense = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]
    const sp = sparseFromDense(dense)
    expect(sp.rows).toBe(3)
    expect(sp.cols).toBe(3)
    expect(sp.entries.length).toBe(3)
    const back = sparseToDense(sp)
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        expect(back[i][j]).toBeCloseTo(dense[i][j], 10)
      }
    }
  })

  it('should create sparse identity', () => {
    const I = sparseIdentity(4)
    expect(I.rows).toBe(4)
    expect(I.cols).toBe(4)
    expect(I.entries.length).toBe(4)
    for (const e of I.entries) {
      expect(e.row).toBe(e.col)
      expect(e.val).toBe(1)
    }
    const dense = sparseToDense(I)
    for (let i = 0; i < 4; i++) {
      for (let j = 0; j < 4; j++) {
        expect(dense[i][j]).toBe(i === j ? 1 : 0)
      }
    }
  })

  it('should create sparse diagonal', () => {
    const D = sparseDiagonal([2, 0, 5])
    expect(D.rows).toBe(3)
    expect(D.entries.length).toBe(2) // 0 is skipped
    const dense = sparseToDense(D)
    expect(dense[0][0]).toBe(2)
    expect(dense[1][1]).toBe(0)
    expect(dense[2][2]).toBe(5)
  })

  it('should add sparse matrices', () => {
    const A = sparseFromDense([[1, 2], [0, 3]])
    const B = sparseFromDense([[4, 0], [5, 6]])
    const C = sparseAdd(A, B)
    const dense = sparseToDense(C)
    expect(dense[0][0]).toBeCloseTo(5, 10)
    expect(dense[0][1]).toBeCloseTo(2, 10)
    expect(dense[1][0]).toBeCloseTo(5, 10)
    expect(dense[1][1]).toBeCloseTo(9, 10)
  })

  it('should multiply sparse matrices', () => {
    // [[1,0],[0,2]] * [[3,0],[0,4]] = [[3,0],[0,8]]
    const A = sparseDiagonal([1, 2])
    const B = sparseDiagonal([3, 4])
    const C = sparseMul(A, B)
    const dense = sparseToDense(C)
    expect(dense[0][0]).toBeCloseTo(3, 10)
    expect(dense[1][1]).toBeCloseTo(8, 10)
    expect(dense[0][1]).toBeCloseTo(0, 10)
    expect(dense[1][0]).toBeCloseTo(0, 10)
  })

  it('should multiply non-diagonal sparse matrices', () => {
    const A = sparseFromDense([[1, 2], [3, 4]])
    const B = sparseFromDense([[5, 6], [7, 8]])
    const C = sparseMul(A, B)
    const dense = sparseToDense(C)
    expect(dense[0][0]).toBeCloseTo(19, 10) // 1*5 + 2*7
    expect(dense[0][1]).toBeCloseTo(22, 10) // 1*6 + 2*8
    expect(dense[1][0]).toBeCloseTo(43, 10) // 3*5 + 4*7
    expect(dense[1][1]).toBeCloseTo(50, 10) // 3*6 + 4*8
  })

  it('should transpose sparse matrices', () => {
    const A = sparseFromDense([[1, 2, 3], [4, 5, 6]])
    const At = sparseTranspose(A)
    expect(At.rows).toBe(3)
    expect(At.cols).toBe(2)
    const dense = sparseToDense(At)
    expect(dense[0][0]).toBe(1)
    expect(dense[0][1]).toBe(4)
    expect(dense[1][0]).toBe(2)
    expect(dense[1][1]).toBe(5)
    expect(dense[2][0]).toBe(3)
    expect(dense[2][1]).toBe(6)
  })

  it('should scale sparse matrices', () => {
    const A = sparseFromDense([[1, 0], [0, 2]])
    const B = sparseScale(A, 3)
    const dense = sparseToDense(B)
    expect(dense[0][0]).toBeCloseTo(3, 10)
    expect(dense[1][1]).toBeCloseTo(6, 10)
    expect(dense[0][1]).toBeCloseTo(0, 10)
  })

  it('should compute sparse trace', () => {
    const A = sparseDiagonal([1, 2, 3])
    expect(sparseTrace(A)).toBeCloseTo(6, 10)

    const I = sparseIdentity(5)
    expect(sparseTrace(I)).toBeCloseTo(5, 10)
  })

  it('should compute sparsity', () => {
    // 4x4 identity: 4 non-zero out of 16, sparsity = 12/16 = 0.75
    const I = sparseIdentity(4)
    expect(sparsity(I)).toBeCloseTo(0.75, 10)

    // Dense 2x2: sparsity = 0
    const dense = sparseFromDense([[1, 2], [3, 4]])
    expect(sparsity(dense)).toBeCloseTo(0, 10)

    // All zeros: sparsity = 1
    const zeros = sparseFromDense([[0, 0], [0, 0]])
    expect(sparsity(zeros)).toBeCloseTo(1, 10)
  })

  it('should compress to CSR format', () => {
    const A = sparseDiagonal([1, 2, 3])
    const csr = compressCSR(A)
    expect(csr.values).toEqual([1, 2, 3])
    expect(csr.colIndices).toEqual([0, 1, 2])
    expect(csr.rowPtr).toEqual([0, 1, 2, 3])

    // Test with off-diagonal entries
    const B = sparseFromDense([[1, 2], [3, 4]])
    const csrB = compressCSR(B)
    expect(csrB.values).toEqual([1, 2, 3, 4])
    expect(csrB.colIndices).toEqual([0, 1, 0, 1])
    expect(csrB.rowPtr).toEqual([0, 2, 4])
  })

  it('should solve sparse linear systems via Gaussian elimination', () => {
    // Identity system: Ix = b
    const I = sparseIdentity(3)
    const x = sparseSolve(I, [1, 2, 3])
    expect(x[0]).toBeCloseTo(1, 8)
    expect(x[1]).toBeCloseTo(2, 8)
    expect(x[2]).toBeCloseTo(3, 8)

    // [[2,1],[1,3]] x = b where x = [1,2]
    const A = sparseFromDense([[2, 1], [1, 3]])
    const b = [4, 7] // 2*1+1*2=4, 1*1+3*2=7
    const sol = sparseSolve(A, b)
    expect(sol[0]).toBeCloseTo(1, 6)
    expect(sol[1]).toBeCloseTo(2, 6)
  })

  it('should perform sparse Gaussian elimination', () => {
    // 3x3 system: [[1,0,0],[0,2,0],[0,0,3]] x = [1,2,3]
    const A = sparseDiagonal([1, 2, 3])
    const x = sparseGaussianElim(A, [1, 2, 3])
    expect(x[0]).toBeCloseTo(1, 8)
    expect(x[1]).toBeCloseTo(1, 8)
    expect(x[2]).toBeCloseTo(1, 8)
  })

  it('should pass all sparse matrix theorem tests', () => {
    const results = runSparseMatrixTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
