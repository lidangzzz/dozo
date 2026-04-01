/**
 * Tests for Linear Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  vecAdd,
  vecSub,
  vecScale,
  vecNeg,
  vecDot,
  vecMagnitude,
  vecNormalize,
  vecCross,
  matrixAdd,
  matrixScale,
  matrixMul,
  matrixTranspose,
  matrixVecMul,
  matrixDet,
  matrixTrace,
  matrixRank,
  matrixIdentity,
  matrixZero,
  runLinearAlgebraTheorems
} from '../src/LinearAlgebra/Basic'

describe('Linear Algebra', () => {
  it('should perform vector operations', () => {
    const v1 = [1, 2, 3]
    const v2 = [4, 5, 6]
    expect(vecAdd(v1, v2)).toEqual([5, 7, 9])
    expect(vecSub(v1, v2)).toEqual([-3, -3, -3])
    expect(vecScale(2, v1)).toEqual([2, 4, 6])
    expect(vecNeg(v1)).toEqual([-1, -2, -3])
    expect(vecDot(v1, v2)).toBe(32)
  })

  it('should compute vector magnitude', () => {
    expect(vecMagnitude([3, 4])).toBeCloseTo(5)
    expect(vecMagnitude([0, 0, 0])).toBe(0)
  })

  it('should normalize vectors', () => {
    const n = vecNormalize([3, 4])
    expect(vecMagnitude(n)).toBeCloseTo(1)
  })

  it('should compute cross products', () => {
    const i = [1, 0, 0]
    const j = [0, 1, 0]
    const k = vecCross(i, j)
    expect(k).toEqual([0, 0, 1])
  })

  it('should perform matrix operations', () => {
    const m1 = [[1, 2], [3, 4]]
    const m2 = [[5, 6], [7, 8]]
    expect(matrixAdd(m1, m2)).toEqual([[6, 8], [10, 12]])
    expect(matrixScale(2, m1)).toEqual([[2, 4], [6, 8]])
  })

  it('should multiply matrices', () => {
    const m1 = [[1, 2], [3, 4]]
    const m2 = [[5, 6], [7, 8]]
    expect(matrixMul(m1, m2)).toEqual([[19, 22], [43, 50]])
  })

  it('should transpose matrices', () => {
    expect(matrixTranspose([[1, 2, 3], [4, 5, 6]])).toEqual([[1, 4], [2, 5], [3, 6]])
  })

  it('should multiply matrix by vector', () => {
    expect(matrixVecMul([[1, 2], [3, 4]], [5, 6])).toEqual([17, 39])
  })

  it('should compute determinant', () => {
    expect(matrixDet([[1, 2], [3, 4]])).toBe(-2)
    expect(matrixDet([[1, 0], [0, 1]])).toBe(1)
    expect(matrixDet([[2, 0, 0], [0, 3, 0], [0, 0, 5]])).toBe(30)
  })

  it('should compute trace', () => {
    expect(matrixTrace([[1, 2], [3, 4]])).toBe(5)
  })

  it('should compute rank', () => {
    expect(matrixRank([[1, 0], [0, 1]])).toBe(2)
    expect(matrixRank([[1, 2], [2, 4]])).toBe(1)
    expect(matrixRank([[0, 0], [0, 0]])).toBe(0)
  })

  it('should create identity and zero matrices', () => {
    expect(matrixIdentity(3)).toEqual([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    expect(matrixZero(2, 3)).toEqual([[0, 0, 0], [0, 0, 0]])
  })

  it('should pass all linear algebra theorem tests', () => {
    const results = runLinearAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
