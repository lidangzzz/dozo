/**
 * Tests for Lattice Basis Reduction module (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLatticeBasisReductionEnv,
  dot,
  normSquared,
  norm,
  gramSchmidt,
  lllReduce,
  gramMatrix,
  latticeDeterminant,
  orthogonalityDefect,
  shortestVector,
  minkowskiBound,
  checkLovaszCondition,
  isSizeReduced,
  runLatticeBasisReductionTheorems,
} from '../src/Algebra/LatticeBasisReduction'

describe('LatticeBasisReduction', () => {
  it('should create environment with all axioms', () => {
    const env = createLatticeBasisReductionEnv()
    expect(env.has('LatticeBasis')).toBe(true)
    expect(env.has('LLLReduction')).toBe(true)
    expect(env.has('ShortestVector')).toBe(true)
  })

  // --- Vector Operations ---

  describe('vector operations', () => {
    it('should compute dot product', () => {
      expect(dot([1, 2, 3], [4, 5, 6])).toBe(32)
    })

    it('should compute norm squared', () => {
      expect(normSquared([3, 4])).toBe(25)
    })

    it('should compute norm', () => {
      expect(norm([3, 4])).toBe(5)
    })
  })

  // --- Gram-Schmidt ---

  describe('gramSchmidt', () => {
    it('should produce orthogonal vectors', () => {
      const basis = [[1, 1], [1, 2]]
      const { BStar } = gramSchmidt(basis)
      const ortho = Math.abs(dot(BStar[0], BStar[1]))
      expect(ortho).toBeLessThan(1e-10)
    })

    it('should preserve first vector', () => {
      const basis = [[2, 0], [1, 3]]
      const { BStar } = gramSchmidt(basis)
      expect(BStar[0][0]).toBeCloseTo(2, 10)
      expect(BStar[0][1]).toBeCloseTo(0, 10)
    })
  })

  // --- LLL Reduction ---

  describe('lllReduce', () => {
    it('should preserve lattice determinant', () => {
      const basis = [[1, 1], [1, -1]]
      const reduced = lllReduce(basis)
      const det1 = latticeDeterminant(basis)
      const det2 = latticeDeterminant(reduced)
      expect(Math.abs(det1 - det2)).toBeLessThan(1e-6)
    })

    it('should improve or maintain shortest vector', () => {
      const basis = [[4, 1], [1, 3]]
      const reduced = lllReduce(basis)
      const shortNorm = normSquared(shortestVector(reduced))
      const originalShort = Math.min(normSquared(basis[0]), normSquared(basis[1]))
      expect(shortNorm).toBeLessThanOrEqual(originalShort + 1e-10)
    })

    it('should not change already reduced identity basis', () => {
      const basis = [[1, 0], [0, 1]]
      const reduced = lllReduce(basis)
      expect(Math.abs(reduced[0][0] - 1)).toBeLessThan(1e-10)
      expect(Math.abs(reduced[1][1] - 1)).toBeLessThan(1e-10)
    })
  })

  // --- Gram Matrix ---

  describe('gramMatrix', () => {
    it('should compute identity gram matrix for orthonormal basis', () => {
      const basis = [[1, 0], [0, 1]]
      const G = gramMatrix(basis)
      expect(G[0][0]).toBe(1)
      expect(G[0][1]).toBe(0)
      expect(G[1][0]).toBe(0)
      expect(G[1][1]).toBe(1)
    })
  })

  // --- Lattice Determinant ---

  describe('latticeDeterminant', () => {
    it('should compute det(Z^2) = 1', () => {
      const basis = [[1, 0], [0, 1]]
      expect(latticeDeterminant(basis)).toBeCloseTo(1, 10)
    })

    it('should compute determinant for scaled lattice', () => {
      const basis = [[2, 0], [0, 2]]
      expect(latticeDeterminant(basis)).toBeCloseTo(4, 10)
    })
  })

  // --- Orthogonality Defect ---

  describe('orthogonalityDefect', () => {
    it('should be 1 for orthonormal basis', () => {
      const basis = [[1, 0], [0, 1]]
      expect(orthogonalityDefect(basis)).toBeCloseTo(1, 10)
    })

    it('should be > 1 for non-orthogonal basis', () => {
      const basis = [[1, 0], [1, 1]]
      expect(orthogonalityDefect(basis)).toBeGreaterThan(1)
    })
  })

  // --- Shortest Vector ---

  describe('shortestVector', () => {
    it('should find the shortest vector', () => {
      const basis = [[10, 0], [0, 1]]
      const sv = shortestVector(basis)
      expect(normSquared(sv)).toBeCloseTo(1, 10)
    })
  })

  // --- Minkowski Bound ---

  describe('minkowskiBound', () => {
    it('should compute bound for Z^2', () => {
      const basis = [[1, 0], [0, 1]]
      const bound = minkowskiBound(basis)
      expect(bound).toBeCloseTo(Math.sqrt(2), 10)
    })

    it('should be respected by shortest vector', () => {
      const basis = [[3, 0], [1, 2]]
      const bound = minkowskiBound(basis)
      const shortest = Math.sqrt(normSquared(shortestVector(basis)))
      expect(shortest).toBeLessThanOrEqual(bound + 1e-10)
    })
  })

  // --- Lovasz Condition ---

  describe('checkLovaszCondition', () => {
    it('should pass for LLL-reduced basis', () => {
      const basis = [[1, 0], [0, 1]]
      expect(checkLovaszCondition(basis)).toBe(true)
    })
  })

  // --- Size Reduced ---

  describe('isSizeReduced', () => {
    it('should pass for identity basis', () => {
      const basis = [[1, 0], [0, 1]]
      expect(isSizeReduced(basis)).toBe(true)
    })
  })

  // --- Theorems ---

  it('should pass all lattice basis reduction theorem tests', () => {
    const results = runLatticeBasisReductionTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
