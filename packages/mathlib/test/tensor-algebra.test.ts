/**
 * Tests for Tensor Algebra
 */

import { describe, it, expect } from 'vitest'
import {
  createTensorAlgebraEnv,
  createTensor,
  tensorShape,
  tensorRank,
  tensorAdd,
  tensorScale,
  tensorMatmul,
  tensorTranspose,
  tensorReshape,
  tensorContract,
  kroneckerProduct,
  tensorNorm,
  tensorTrace,
  outerProduct,
  determinant2x2,
  isOrthogonal,
  runTensorAlgebraTheorems,
} from '../src/LinearAlgebra/TensorAlgebra'

describe('Tensor Algebra', () => {
  it('should create a tensor algebra environment', () => {
    const env = createTensorAlgebraEnv()
    expect(env).toBeDefined()
  })

  it('should create tensors and report shape/rank', () => {
    const t = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    expect(tensorShape(t)).toEqual([2, 3])
    expect(tensorRank(t)).toBe(2)
    expect(t.data).toEqual([1, 2, 3, 4, 5, 6])
  })

  it('should create a scalar (rank-0) tensor', () => {
    const t = createTensor([], [42])
    expect(tensorShape(t)).toEqual([])
    expect(tensorRank(t)).toBe(0)
    expect(t.data).toEqual([42])
  })

  it('should create a vector (rank-1) tensor', () => {
    const t = createTensor([4], [10, 20, 30, 40])
    expect(tensorShape(t)).toEqual([4])
    expect(tensorRank(t)).toBe(1)
    expect(t.data).toEqual([10, 20, 30, 40])
  })

  it('should throw on mismatched data length', () => {
    expect(() => createTensor([2, 3], [1, 2, 3])).toThrow()
  })

  it('should perform tensor addition', () => {
    const a = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    const b = createTensor([2, 3], [7, 8, 9, 10, 11, 12])
    const c = tensorAdd(a, b)
    expect(tensorShape(c)).toEqual([2, 3])
    expect(c.data).toEqual([8, 10, 12, 14, 16, 18])
  })

  it('should throw on tensor addition with different shapes', () => {
    const a = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    const b = createTensor([3, 2], [1, 2, 3, 4, 5, 6])
    expect(() => tensorAdd(a, b)).toThrow()
  })

  it('should perform scalar multiplication', () => {
    const t = createTensor([2, 2], [1, 2, 3, 4])
    const s = tensorScale(3, t)
    expect(s.data).toEqual([3, 6, 9, 12])
    expect(tensorShape(s)).toEqual([2, 2])
  })

  it('should multiply matrices via tensorMatmul', () => {
    const a = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    const b = createTensor([3, 2], [7, 8, 9, 10, 11, 12])
    const c = tensorMatmul(a, b, [1])
    expect(tensorShape(c)).toEqual([2, 2])
    // [1*7+2*9+3*11, 1*8+2*10+3*12] = [58, 64]
    // [4*7+5*9+6*11, 4*8+5*10+6*12] = [139, 154]
    expect(c.data).toEqual([58, 64, 139, 154])
  })

  it('should multiply 2x2 matrices via tensorMatmul', () => {
    const a = createTensor([2, 2], [1, 2, 3, 4])
    const b = createTensor([2, 2], [5, 6, 7, 8])
    const c = tensorMatmul(a, b, [1])
    expect(tensorShape(c)).toEqual([2, 2])
    // [1*5+2*7, 1*6+2*8] = [19, 22]
    // [3*5+4*7, 3*6+4*8] = [43, 50]
    expect(c.data).toEqual([19, 22, 43, 50])
  })

  it('should transpose a 2x3 tensor', () => {
    const t = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    const tp = tensorTranspose(t, [1, 0])
    expect(tensorShape(tp)).toEqual([3, 2])
    // row-major: [[1,2,3],[4,5,6]] transposed => [[1,4],[2,5],[3,6]]
    // flat row-major: [1,4,2,5,3,6]
    expect(tp.data).toEqual([1, 4, 2, 5, 3, 6])
  })

  it('should transpose a 1D tensor (no-op with [0])', () => {
    const t = createTensor([4], [1, 2, 3, 4])
    const tp = tensorTranspose(t, [0])
    expect(tensorShape(tp)).toEqual([4])
    expect(tp.data).toEqual([1, 2, 3, 4])
  })

  it('should reshape a tensor', () => {
    const t = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    const r = tensorReshape(t, [3, 2])
    expect(tensorShape(r)).toEqual([3, 2])
    expect(r.data).toEqual([1, 2, 3, 4, 5, 6])
  })

  it('should reshape a tensor to 1D and back', () => {
    const t = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    const flat = tensorReshape(t, [6])
    expect(tensorShape(flat)).toEqual([6])
    expect(flat.data).toEqual([1, 2, 3, 4, 5, 6])
    const back = tensorReshape(flat, [2, 3])
    expect(tensorShape(back)).toEqual([2, 3])
    expect(back.data).toEqual([1, 2, 3, 4, 5, 6])
  })

  it('should throw on invalid reshape', () => {
    const t = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    expect(() => tensorReshape(t, [2, 4])).toThrow()
  })

  it('should contract a square matrix (trace)', () => {
    const m = createTensor([2, 2], [1, 2, 3, 4])
    const c = tensorContract(m, 0, 1)
    expect(c.data[0]).toBe(5) // 1 + 4 = 5 (trace)
  })

  it('should contract a 3x3 matrix', () => {
    const m = createTensor([3, 3], [1, 0, 0, 0, 2, 0, 0, 0, 3])
    const c = tensorContract(m, 0, 1)
    expect(c.data[0]).toBe(6) // 1 + 2 + 3
  })

  it('should compute Kronecker product of vectors', () => {
    const a = createTensor([2], [1, 2])
    const b = createTensor([3], [3, 4, 5])
    const k = kroneckerProduct(a, b)
    expect(tensorShape(k)).toEqual([6])
    expect(k.data).toEqual([3, 4, 5, 6, 8, 10])
  })

  it('should compute Kronecker product of 2x2 matrices', () => {
    const a = createTensor([2, 2], [1, 2, 3, 4])
    const b = createTensor([2, 2], [0, 5, 6, 7])
    const k = kroneckerProduct(a, b)
    expect(tensorShape(k)).toEqual([4, 4])
    // [[1*0,1*5,2*0,2*5],[1*6,1*7,2*6,2*7],[3*0,3*5,4*0,4*5],[3*6,3*7,4*6,4*7]]
    // = [[0,5,0,10],[6,7,12,14],[0,15,0,20],[18,21,24,28]]
    expect(k.data).toEqual([0, 5, 0, 10, 6, 7, 12, 14, 0, 15, 0, 20, 18, 21, 24, 28])
  })

  it('should compute Frobenius norm (default p=2)', () => {
    const t = createTensor([2, 2], [1, 2, 3, 4])
    const norm = tensorNorm(t)
    expect(norm).toBeCloseTo(Math.sqrt(1 + 4 + 9 + 16))
  })

  it('should compute 1-norm', () => {
    const t = createTensor([2, 2], [1, -2, 3, -4])
    expect(tensorNorm(t, 1)).toBeCloseTo(10) // |1|+|2|+|3|+|4|
  })

  it('should compute infinity-norm', () => {
    const t = createTensor([2, 2], [1, -5, 3, 4])
    expect(tensorNorm(t, Infinity)).toBe(5)
  })

  it('should compute norm of zero tensor as 0', () => {
    const t = createTensor([2, 2], [0, 0, 0, 0])
    expect(tensorNorm(t)).toBe(0)
  })

  it('should compute tensor trace', () => {
    const m = createTensor([2, 2], [1, 2, 3, 4])
    expect(tensorTrace(m)).toBe(5) // 1 + 4
  })

  it('should compute trace of identity tensor', () => {
    const m = createTensor([3, 3], [1, 0, 0, 0, 1, 0, 0, 0, 1])
    expect(tensorTrace(m)).toBe(3)
  })

  it('should throw on trace of non-square tensor', () => {
    const m = createTensor([2, 3], [1, 2, 3, 4, 5, 6])
    expect(() => tensorTrace(m)).toThrow()
  })

  it('should compute outer product of vectors', () => {
    const a = createTensor([3], [1, 2, 3])
    const b = createTensor([2], [4, 5])
    const o = outerProduct(a, b)
    expect(tensorShape(o)).toEqual([3, 2])
    expect(o.data).toEqual([4, 5, 8, 10, 12, 15])
  })

  it('should throw on outer product of non-vectors', () => {
    const a = createTensor([2, 2], [1, 2, 3, 4])
    const b = createTensor([2], [1, 2])
    expect(() => outerProduct(a, b)).toThrow()
  })

  it('should compute 2x2 determinant', () => {
    expect(determinant2x2([[1, 2], [3, 4]])).toBe(-2)
    expect(determinant2x2([[1, 0], [0, 1]])).toBe(1)
    expect(determinant2x2([[2, 3], [5, 7]])).toBe(-1)
  })

  it('should compute 2x2 determinant of singular matrix', () => {
    expect(determinant2x2([[1, 2], [2, 4]])).toBe(0)
  })

  it('should detect orthogonal matrices', () => {
    // Rotation by 90 degrees
    expect(isOrthogonal([[0, -1], [1, 0]])).toBe(true)
    // Identity matrix
    expect(isOrthogonal([[1, 0], [0, 1]])).toBe(true)
    // Reflection
    expect(isOrthogonal([[1, 0], [0, -1]])).toBe(true)
  })

  it('should detect non-orthogonal matrices', () => {
    expect(isOrthogonal([[1, 2], [3, 4]])).toBe(false)
    expect(isOrthogonal([[1, 1], [0, 1]])).toBe(false)
  })

  it('should detect orthogonal 3x3 matrix (rotation around z-axis)', () => {
    const cos = Math.cos(Math.PI / 3)
    const sin = Math.sin(Math.PI / 3)
    const rot = [
      [cos, -sin, 0],
      [sin, cos, 0],
      [0, 0, 1],
    ]
    expect(isOrthogonal(rot)).toBe(true)
  })

  it('should reject non-square matrix', () => {
    expect(isOrthogonal([[1, 0, 0], [0, 1, 0]])).toBe(false)
  })

  it('should pass all tensor algebra theorem tests', () => {
    const results = runTensorAlgebraTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
