/**
 * Tests for Inner Product Space (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createInnerProductSpaceEnv,
  innerProduct,
  norm,
  distance,
  normalize,
  angle,
  isOrthogonal,
  isOrthogonalSet,
  isOrthonormalSet,
  gramSchmidt,
  projection,
  orthogonalComponent,
  orthonormalize,
  standardBasis,
  coordinatesInBasis,
  reconstructFromBasis,
  adjoint,
  isSymmetric,
  isOrthogonalMatrix,
  isPositiveDefiniteMatrix,
  determinant,
  qrDecomposition,
  runInnerProductSpaceTheorems
} from '../src/Analysis/InnerProductSpace'

describe('Inner Product Space', () => {
  describe('Inner Product', () => {
    it('should compute inner product', () => {
      const v = [1, 2, 3]
      const w = [4, 5, 6]
      expect(innerProduct(v, w)).toBe(1*4 + 2*5 + 3*6)
    })

    it('should be symmetric', () => {
      const v = [1, 2, 3]
      const w = [4, 5, 6]
      expect(innerProduct(v, w)).toBe(innerProduct(w, v))
    })

    it('should be positive definite', () => {
      const v = [1, 2, 3]
      expect(innerProduct(v, v)).toBeGreaterThan(0)
    })

    it('should be zero for zero vector', () => {
      const v = [0, 0, 0]
      expect(innerProduct(v, v)).toBe(0)
    })
  })

  describe('Norm', () => {
    it('should compute norm', () => {
      const v = [3, 4]
      expect(norm(v)).toBe(5)
    })

    it('should satisfy triangle inequality', () => {
      const u = [1, 2, 3]
      const v = [4, 5, 6]
      const sum = u.map((ui, i) => ui + v[i])
      expect(norm(sum)).toBeLessThanOrEqual(norm(u) + norm(v) + 1e-10)
    })

    it('should satisfy scalar multiplication', () => {
      const v = [1, 2, 3]
      const scaled = v.map(x => 2 * x)
      expect(norm(scaled)).toBe(2 * norm(v))
    })
  })

  describe('Distance', () => {
    it('should compute distance', () => {
      const v = [1, 0, 0]
      const w = [0, 1, 0]
      expect(distance(v, w)).toBeCloseTo(Math.sqrt(2), 10)
    })
  })

  describe('Normalize', () => {
    it('should normalize to unit length', () => {
      const v = [3, 4]
      const n = normalize(v)
      expect(norm(n)).toBeCloseTo(1, 10)
    })

    it('should preserve direction', () => {
      const v = [3, 4]
      const n = normalize(v)
      const ratio = n[0] / v[0]
      expect(n[1] / v[1]).toBeCloseTo(ratio, 10)
    })
  })

  describe('Angle', () => {
    it('should compute 90 degree angle', () => {
      const v = [1, 0, 0]
      const w = [0, 1, 0]
      expect(angle(v, w)).toBeCloseTo(Math.PI / 2, 10)
    })

    it('should compute 0 degree angle', () => {
      const v = [1, 0, 0]
      const w = [2, 0, 0]
      expect(angle(v, w)).toBeCloseTo(0, 10)
    })

    it('should compute 180 degree angle', () => {
      const v = [1, 0, 0]
      const w = [-1, 0, 0]
      expect(angle(v, w)).toBeCloseTo(Math.PI, 10)
    })
  })

  describe('Orthogonality', () => {
    it('should detect orthogonal vectors', () => {
      expect(isOrthogonal([1, 0, 0], [0, 1, 0])).toBe(true)
      expect(isOrthogonal([1, 1, 0], [1, -1, 0])).toBe(true)
    })

    it('should detect non-orthogonal vectors', () => {
      expect(isOrthogonal([1, 1, 0], [1, 0, 0])).toBe(false)
    })

    it('should check orthogonal set', () => {
      const basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      expect(isOrthogonalSet(basis)).toBe(true)
    })

    it('should check orthonormal set', () => {
      const basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      expect(isOrthonormalSet(basis)).toBe(true)
    })
  })

  describe('Gram-Schmidt', () => {
    it('should produce orthogonal set', () => {
      const vectors = [[1, 1, 0], [1, 0, 1]]
      const ortho = gramSchmidt(vectors)
      expect(isOrthogonalSet(ortho)).toBe(true)
    })

    it('should produce orthonormal set after normalization', () => {
      const vectors = [[1, 1, 0], [1, 0, 1]]
      const orthon = orthonormalize(vectors)
      expect(isOrthonormalSet(orthon)).toBe(true)
    })
  })

  describe('Projection', () => {
    it('should project onto axis', () => {
      const v = [3, 4, 5]
      const w = [1, 0, 0]
      const proj = projection(v, w)
      expect(proj[0]).toBeCloseTo(3, 10)
      expect(proj[1]).toBeCloseTo(0, 10)
      expect(proj[2]).toBeCloseTo(0, 10)
    })

    it('should produce orthogonal component', () => {
      const v = [3, 4, 5]
      const w = [1, 0, 0]
      const proj = projection(v, w)
      const ortho = orthogonalComponent(v, w)
      expect(isOrthogonal(proj, ortho)).toBe(true)
    })

    it('should sum to original', () => {
      const v = [3, 4, 5]
      const w = [1, 0, 0]
      const proj = projection(v, w)
      const ortho = orthogonalComponent(v, w)
      const sum = proj.map((p, i) => p + ortho[i])
      sum.forEach((s, i) => expect(s).toBeCloseTo(v[i], 10))
    })
  })

  describe('Standard Basis', () => {
    it('should create orthonormal basis', () => {
      const basis = standardBasis(3)
      expect(isOrthonormalSet(basis)).toBe(true)
    })

    it('should have correct dimension', () => {
      const basis = standardBasis(3)
      expect(basis.length).toBe(3)
      expect(basis[0].length).toBe(3)
    })
  })

  describe('Coordinates in Basis', () => {
    it('should compute coordinates', () => {
      const v = [3, 4, 5]
      const basis = standardBasis(3)
      const coords = coordinatesInBasis(v, basis)
      expect(coords[0]).toBeCloseTo(3, 10)
      expect(coords[1]).toBeCloseTo(4, 10)
      expect(coords[2]).toBeCloseTo(5, 10)
    })

    it('should reconstruct vector', () => {
      const v = [3, 4, 5]
      const basis = standardBasis(3)
      const coords = coordinatesInBasis(v, basis)
      const reconstructed = reconstructFromBasis(coords, basis)
      reconstructed.forEach((r, i) => expect(r).toBeCloseTo(v[i], 10))
    })
  })

  describe('Adjoint', () => {
    it('should compute transpose', () => {
      const matrix = [[1, 2, 3], [4, 5, 6]]
      const adj = adjoint(matrix)
      expect(adj[0]).toEqual([1, 4])
      expect(adj[1]).toEqual([2, 5])
      expect(adj[2]).toEqual([3, 6])
    })
  })

  describe('Symmetric Matrices', () => {
    it('should detect symmetric matrix', () => {
      const sym = [[1, 2], [2, 3]]
      expect(isSymmetric(sym)).toBe(true)
    })

    it('should reject non-symmetric matrix', () => {
      const nonsym = [[1, 2], [3, 4]]
      expect(isSymmetric(nonsym)).toBe(false)
    })
  })

  describe('Orthogonal Matrices', () => {
    it('should detect identity as orthogonal', () => {
      const I = [[1, 0], [0, 1]]
      expect(isOrthogonalMatrix(I)).toBe(true)
    })

    it('should detect rotation as orthogonal', () => {
      const theta = Math.PI / 4
      const rotation = [
        [Math.cos(theta), -Math.sin(theta)],
        [Math.sin(theta), Math.cos(theta)]
      ]
      expect(isOrthogonalMatrix(rotation)).toBe(true)
    })
  })

  describe('Positive Definite Matrices', () => {
    it('should detect positive definite matrix', () => {
      const pd = [[2, 1], [1, 2]]
      expect(isPositiveDefiniteMatrix(pd)).toBe(true)
    })

    it('should reject indefinite matrix', () => {
      const indefinite = [[1, 0], [0, -1]]
      expect(isPositiveDefiniteMatrix(indefinite)).toBe(false)
    })
  })

  describe('Determinant', () => {
    it('should compute determinant of 2x2', () => {
      const m = [[1, 2], [3, 4]]
      expect(determinant(m)).toBe(-2)
    })

    it('should compute determinant of identity', () => {
      const I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      expect(determinant(I)).toBe(1)
    })
  })

  describe('QR Decomposition', () => {
    it('should produce orthogonal Q', () => {
      const A = [[1, 2], [3, 4]]
      const { Q } = qrDecomposition(A)
      expect(isOrthogonalMatrix(Q)).toBe(true)
    })

    it('should produce upper triangular R', () => {
      const A = [[1, 2], [3, 4]]
      const { R } = qrDecomposition(A)
      // R[1][0] should be 0 (or very small)
      expect(Math.abs(R[1][0])).toBeLessThan(1e-10)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createInnerProductSpaceEnv()
      expect(env.has('InnerProductSpace')).toBe(true)
      expect(env.has('HilbertSpace')).toBe(true)
      expect(env.has('OrthonormalBasis')).toBe(true)
      expect(env.has('OrthogonalProjection')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runInnerProductSpaceTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
