/**
 * Tests for Abelian Categories (inspired by mathlib4's CategoryTheory.Abelian.*)
 */

import { describe, it, expect } from 'vitest'
import {
  createAbelianCategoryEnv,
  abelianObject,
  abelianMorphism,
  zeroMatrix,
  identityMatrix,
  matrixAdd,
  matrixSubtract,
  matrixMultiply,
  matrixTranspose,
  matrixEqual,
  biproduct,
  injection,
  projection,
  verifyAdditiveStructure,
  kernel,
  cokernel,
  computeRank,
  isExactAt,
  isShortExactSequence,
  ext0,
  ext1,
  extN,
  yonedaEval,
  yonedaLemma,
  verifyYonedaAdditive,
  runAbelianCategoryTheorems,
} from '../src/Category/AbelianCategory'

describe('Abelian Category', () => {
  it('should create environment', () => {
    const env = createAbelianCategoryEnv()
    expect(env.has('AbelianCategory')).toBe(true)
    expect(env.has('ExactSequence')).toBe(true)
    expect(env.has('DerivedFunctor')).toBe(true)
  })

  // Matrix Operations
  describe('Matrix Operations', () => {
    it('should create zero matrices', () => {
      const m = zeroMatrix(3, 4)
      expect(m.length).toBe(3)
      expect(m[0].length).toBe(4)
      expect(m.every(row => row.every(x => x === 0))).toBe(true)
    })

    it('should create identity matrices', () => {
      const m = identityMatrix(3)
      expect(matrixEqual(m, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])).toBe(true)
    })

    it('should add matrices', () => {
      const a = [[1, 2], [3, 4]]
      const b = [[5, 6], [7, 8]]
      const c = matrixAdd(a, b)
      expect(matrixEqual(c, [[6, 8], [10, 12]])).toBe(true)
    })

    it('should subtract matrices', () => {
      const a = [[5, 6], [7, 8]]
      const b = [[1, 2], [3, 4]]
      const c = matrixSubtract(a, b)
      expect(matrixEqual(c, [[4, 4], [4, 4]])).toBe(true)
    })

    it('should multiply matrices', () => {
      const a = [[1, 2], [3, 4]]
      const b = [[5, 6], [7, 8]]
      const c = matrixMultiply(a, b)
      expect(matrixEqual(c, [[19, 22], [43, 50]])).toBe(true)
    })

    it('should transpose matrices', () => {
      const m = [[1, 2, 3], [4, 5, 6]]
      const t = matrixTranspose(m)
      expect(matrixEqual(t, [[1, 4], [2, 5], [3, 6]])).toBe(true)
    })
  })

  // Additive Category
  describe('Additive Category', () => {
    it('should create biproducts', () => {
      const a = abelianObject(2)
      const b = abelianObject(3)
      const sum = biproduct(a, b)
      expect(sum.dimension).toBe(5)
    })

    it('should verify additive structure', () => {
      expect(verifyAdditiveStructure(abelianObject(2), abelianObject(3))).toBe(true)
    })

    it('should create correct injection morphisms', () => {
      const a = abelianObject(2)
      const b = abelianObject(3)
      const i1 = injection(a, b, 'first')
      expect(i1.target.dimension).toBe(5)
      expect(i1.source.dimension).toBe(2)
    })
  })

  // Kernel
  describe('Kernel', () => {
    it('should compute kernel of zero map', () => {
      const a = abelianObject(2)
      const b = abelianObject(2)
      const zero = abelianMorphism(a, b, zeroMatrix(2, 2))
      const k = kernel(zero)
      expect(k.source.dimension).toBe(2)
    })

    it('should compute kernel of identity', () => {
      const a = abelianObject(3)
      const id = abelianMorphism(a, a, identityMatrix(3))
      const k = kernel(id)
      expect(k.source.dimension).toBe(0)
    })

    it('should compute kernel of projection', () => {
      const f = abelianMorphism(
        abelianObject(3),
        abelianObject(2),
        [[1, 0, 0], [0, 1, 0]]
      )
      const k = kernel(f)
      // Kernel should be 1-dimensional
      expect(k.source.dimension).toBe(1)
      // Verify: f . kernel = 0
      const fk = matrixMultiply(f.matrix, k.matrix)
      expect(matrixEqual(fk, zeroMatrix(2, 1))).toBe(true)
    })
  })

  // Cokernel
  describe('Cokernel', () => {
    it('should compute cokernel of injection', () => {
      const f = abelianMorphism(
        abelianObject(1),
        abelianObject(3),
        [[1], [0], [0]]
      )
      const c = cokernel(f)
      expect(c.target.dimension).toBe(2)
      // Verify: cokernel . f = 0
      const cf = matrixMultiply(c.matrix, f.matrix)
      expect(matrixEqual(cf, zeroMatrix(2, 1))).toBe(true)
    })
  })

  // Rank
  describe('Rank', () => {
    it('should compute rank of identity', () => {
      expect(computeRank(identityMatrix(3))).toBe(3)
    })

    it('should compute rank of zero matrix', () => {
      expect(computeRank(zeroMatrix(3, 4))).toBe(0)
    })

    it('should compute rank of general matrix', () => {
      expect(computeRank([[1, 2, 3], [4, 5, 6]])).toBe(2)
    })

    it('should compute rank of rank-deficient matrix', () => {
      // Rows are multiples: [1,2,3] and [2,4,6]
      expect(computeRank([[1, 2, 3], [2, 4, 6]])).toBe(1)
    })
  })

  // Exact Sequences
  describe('Exact Sequences', () => {
    it('should verify short exact sequence', () => {
      const f = abelianMorphism(
        abelianObject(1),
        abelianObject(2),
        [[1], [0]]
      )
      const g = abelianMorphism(
        abelianObject(2),
        abelianObject(1),
        [[0, 1]]
      )
      expect(isShortExactSequence(f, g)).toBe(true)
    })

    it('should reject non-exact sequences', () => {
      const f = abelianMorphism(
        abelianObject(2),
        abelianObject(2),
        identityMatrix(2)
      )
      const g = abelianMorphism(
        abelianObject(2),
        abelianObject(2),
        identityMatrix(2)
      )
      expect(isExactAt(f, g)).toBe(false)
    })
  })

  // Ext Groups
  describe('Ext Groups', () => {
    it('should compute Ext^0 as Hom dimension', () => {
      expect(ext0(abelianObject(2), abelianObject(3))).toBe(6)
    })

    it('should have Ext^1 vanish for vector spaces', () => {
      expect(ext1(abelianObject(2), abelianObject(3))).toBe(0)
    })

    it('should have higher Ext vanish for vector spaces', () => {
      expect(extN(2, abelianObject(3), abelianObject(4))).toBe(0)
    })
  })

  // Yoneda
  describe('Yoneda Embedding', () => {
    it('should verify Yoneda lemma', () => {
      const result = yonedaLemma(abelianObject(2), abelianObject(3))
      expect(result.holds).toBe(true)
      expect(result.leftSide).toBe(6)
      expect(result.rightSide).toBe(6)
    })

    it('should verify Yoneda additivity', () => {
      expect(verifyYonedaAdditive(
        abelianObject(2),
        abelianObject(3),
        abelianObject(4)
      )).toBe(true)
    })

    it('should compute Yoneda evaluation correctly', () => {
      expect(yonedaEval(abelianObject(3), abelianObject(4)).dimension).toBe(12)
    })
  })

  // Run all theorems
  it('should pass all abelian category theorem tests', () => {
    const results = runAbelianCategoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
