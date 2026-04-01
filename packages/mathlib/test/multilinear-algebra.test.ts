/**
 * Tests for Multilinear Algebra
 */

import { describe, it, expect } from 'vitest'
import {
  createMultilinearAlgebraEnv,
  tensorProduct,
  wedgeProduct,
  symmetricProduct,
  determinantViaExterior,
  tensorRank,
} from '../src/LinearAlgebra/MultilinearAlgebra'

describe('Multilinear Algebra', () => {
  it('should create environment', () => {
    const env = createMultilinearAlgebraEnv()
    expect(env.has('TensorProduct')).toBe(true)
    expect(env.has('ExteriorAlgebra')).toBe(true)
    expect(env.has('SymmetricAlgebra')).toBe(true)
    expect(env.has('Determinant')).toBe(true)
  })

  it('should compute tensor (Kronecker) product', () => {
    const tp = tensorProduct([1, 2], [3, 4])
    expect(tp).toEqual([3, 4, 6, 8])
  })

  it('should produce tensor product of correct size', () => {
    expect(tensorProduct([1, 2, 3], [4, 5]).length).toBe(6)
    expect(tensorProduct([1], [2, 3, 4]).length).toBe(3)
  })

  it('should compute zero tensor product', () => {
    const tp = tensorProduct([0, 0], [1, 2])
    expect(tp).toEqual([0, 0, 0, 0])
  })

  it('should compute wedge product with antisymmetry', () => {
    // u ∧ u = 0
    const wp = wedgeProduct([1, 2, 3], [1, 2, 3])
    expect(wp.every(x => Math.abs(x) < 1e-10)).toBe(true)
  })

  it('should compute wedge product with skew-symmetry', () => {
    const wp1 = wedgeProduct([1, 2, 3], [4, 5, 6])
    const wp2 = wedgeProduct([4, 5, 6], [1, 2, 3])
    expect(wp1.every((x, i) => Math.abs(x + wp2[i]) < 1e-10)).toBe(true)
  })

  it('should compute wedge product as 2D cross product in R^2', () => {
    // [1,2] ∧ [3,4] = 1*4 - 2*3 = -2
    const wp = wedgeProduct([1, 2], [3, 4])
    expect(wp.length).toBe(1)
    expect(wp[0]).toBe(-2)
  })

  it('should compute e1 ∧ e2 in R^3', () => {
    const wp = wedgeProduct([1, 0, 0], [0, 1, 0])
    // Upper triangular: (0,1)=1, (0,2)=0, (1,2)=0
    expect(Math.abs(wp[0] - 1)).toBeLessThan(1e-10)
    expect(Math.abs(wp[1])).toBeLessThan(1e-10)
    expect(Math.abs(wp[2])).toBeLessThan(1e-10)
  })

  it('should compute symmetric product that is commutative', () => {
    const sp1 = symmetricProduct([1, 2, 3], [4, 5, 6])
    const sp2 = symmetricProduct([4, 5, 6], [1, 2, 3])
    expect(sp1.every((x, i) => Math.abs(x - sp2[i]) < 1e-10)).toBe(true)
  })

  it('should compute symmetric product of self equals tensor product', () => {
    const sp = symmetricProduct([1, 2], [1, 2])
    // (0,0)=1, (0,1)=2, (1,1)=4
    expect(sp[0]).toBe(1)
    expect(sp[1]).toBe(2)
    expect(sp[2]).toBe(4)
  })

  it('should compute determinant of identity matrix', () => {
    expect(determinantViaExterior([[1, 0], [0, 1]])).toBe(1)
    expect(determinantViaExterior([[1, 0, 0], [0, 1, 0], [0, 0, 1]])).toBe(1)
  })

  it('should compute determinant of 2x2 matrix', () => {
    expect(determinantViaExterior([[1, 2], [3, 4]])).toBe(-2)
  })

  it('should compute determinant of 3x3 matrix', () => {
    // |1 2 3|
    // |4 5 6| = 1(0-48) - 2(0-42) + 3(32-35) = -48 + 84 - 9 = 27
    // |7 8 0|
    expect(Math.abs(determinantViaExterior([[1, 2, 3], [4, 5, 6], [7, 8, 0]]) - 27)).toBeLessThan(1e-8)
  })

  it('should compute zero determinant for singular matrix', () => {
    expect(Math.abs(determinantViaExterior([[1, 2], [2, 4]]))).toBeLessThan(1e-8)
  })

  it('should satisfy det(A*B) = det(A)*det(B)', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[2, 1], [1, 3]]
    const AB = [[4, 7], [10, 15]]
    const detA = determinantViaExterior(A)
    const detB = determinantViaExterior(B)
    const detAB = determinantViaExterior(AB)
    expect(Math.abs(detAB - detA * detB)).toBeLessThan(1e-6)
  })

  it('should compute tensor rank of zero tensor as 0', () => {
    expect(tensorRank([0, 0, 0, 0])).toBe(0)
  })

  it('should compute tensor rank of pure outer product as 1', () => {
    // [1, 3] ⊗ [1, 2] = [1, 2, 3, 6]
    expect(tensorRank([1, 2, 3, 6])).toBe(1)
  })

  it('should compute tensor rank of nonzero vector as 1', () => {
    expect(tensorRank([1, 2, 3])).toBe(1)
  })
})
