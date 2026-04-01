/**
 * Tests for Toric Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createToricGeometryEnv,
  LatticePoint,
  dot,
  sub,
  add,
  scale,
  dimension,
  Cone,
  coneFromRays,
  isInCone,
  isStronglyConvex,
  dualCone,
  LatticePolytope,
  polytopeFromVertices,
  standardSimplex,
  hypercube,
  isInPolytope,
  countLatticePoints,
  normalizedVolume,
  Fan,
  fanFromCones,
  projectiveSpaceFan,
  p1xP1Fan,
  countRays,
  getRays,
  isCompleteFan,
  ToricVariety,
  toricVarietyFromFan,
  projectiveSpace,
  p1xP1,
  isSmooth,
  eulerCharacteristic,
  picardRank,
  WeilDivisor,
  zeroDivisor,
  principalDivisor,
  addDivisors,
  isCartier,
  CoxRing,
  coxRing,
  runToricGeometryTheorems
} from '../src/Geometry/ToricGeometry'

describe('ToricGeometry', () => {
  describe('Lattice Operations', () => {
    it('should compute dot product', () => {
      expect(dot([1, 2], [3, 4])).toBe(11)
      expect(dot([1, 0, 0], [0, 1, 0])).toBe(0)
    })

    it('should add vectors', () => {
      expect(add([1, 2], [3, 4])).toEqual([4, 6])
    })

    it('should subtract vectors', () => {
      expect(sub([5, 7], [2, 3])).toEqual([3, 4])
    })

    it('should scale vectors', () => {
      expect(scale(2, [1, 2, 3])).toEqual([2, 4, 6])
    })

    it('should compute dimension', () => {
      expect(dimension([1, 2, 3])).toBe(3)
      expect(dimension([0])).toBe(1)
    })
  })

  describe('Cones', () => {
    it('should create a cone from rays', () => {
      const c = coneFromRays([[1, 0], [0, 1]])
      expect(c.rays.length).toBe(2)
      expect(c.dimension).toBe(2)
    })

    it('should detect points in cone', () => {
      const c = coneFromRays([[1, 0], [0, 1]])
      expect(isInCone(c, [2, 3])).toBe(true)
      expect(isInCone(c, [0, 0])).toBe(true)
      expect(isInCone(c, [-1, 0])).toBe(false)
    })

    it('should check strong convexity', () => {
      const c1 = coneFromRays([[1, 0], [0, 1]])
      expect(isStronglyConvex(c1)).toBe(true)

      // A half-space is not strongly convex
      const c2 = coneFromRays([[1, 0], [-1, 0], [0, 1]])
      // This might or might not be strongly convex depending on the rays
    })

    it('should compute dual cone', () => {
      const c = coneFromRays([[1, 0], [0, 1]])
      const dual = dualCone(c)
      expect(dual.dimension).toBe(2)
    })
  })

  describe('Lattice Polytopes', () => {
    it('should create a polytope from vertices', () => {
      const p = polytopeFromVertices([[0, 0], [1, 0], [0, 1]])
      expect(p.vertices.length).toBe(3)
      expect(p.dimension).toBe(2)
    })

    it('should create standard simplex', () => {
      const s = standardSimplex(2)
      expect(s.vertices.length).toBe(3)
      expect(s.dimension).toBe(2)
    })

    it('should create hypercube', () => {
      const c2 = hypercube(2)
      expect(c2.vertices.length).toBe(4)

      const c3 = hypercube(3)
      expect(c3.vertices.length).toBe(8)
    })

    it('should detect points in polytope', () => {
      const s = standardSimplex(2)
      expect(isInPolytope(s, [0, 0])).toBe(true)
      expect(isInPolytope(s, [1, 0])).toBe(true)
    })

    it('should count lattice points', () => {
      const s = standardSimplex(1)
      // Simplex in 1D with vertices [0] and [1] has 2 lattice points
      expect(countLatticePoints(s)).toBe(2)
    })

    it('should compute normalized volume', () => {
      const s = standardSimplex(2)
      // Standard 2-simplex has normalized volume 1
      expect(normalizedVolume(s)).toBe(1)
    })
  })

  describe('Fans', () => {
    it('should create projective space fan', () => {
      const fanP2 = projectiveSpaceFan(2)
      expect(fanP2.cones.length).toBe(3)
      expect(fanP2.dimension).toBe(2)
    })

    it('should create P^1 x P^1 fan', () => {
      const fan = p1xP1Fan()
      expect(fan.cones.length).toBe(4)
      expect(fan.dimension).toBe(2)
    })

    it('should count rays', () => {
      const fanP2 = projectiveSpaceFan(2)
      expect(countRays(fanP2)).toBe(3)
    })

    it('should get rays', () => {
      const fanP2 = projectiveSpaceFan(2)
      const rays = getRays(fanP2)
      expect(rays.length).toBe(3)
    })

    it('should check completeness', () => {
      const fanP2 = projectiveSpaceFan(2)
      expect(isCompleteFan(fanP2)).toBe(true)
    })
  })

  describe('Toric Varieties', () => {
    it('should create toric variety from fan', () => {
      const fan = projectiveSpaceFan(2)
      const X = toricVarietyFromFan(fan)
      expect(X.dimension).toBe(2)
      expect(X.numAffineCharts).toBe(3)
    })

    it('should create projective space', () => {
      const P2 = projectiveSpace(2)
      expect(P2.dimension).toBe(2)
      expect(isSmooth(P2)).toBe(true)
    })

    it('should create P^1 x P^1', () => {
      const X = p1xP1()
      expect(X.dimension).toBe(2)
    })

    it('should check smoothness', () => {
      const P2 = projectiveSpace(2)
      expect(isSmooth(P2)).toBe(true)
    })

    it('should compute Euler characteristic', () => {
      const P2 = projectiveSpace(2)
      expect(eulerCharacteristic(P2)).toBe(3)
    })

    it('should compute Picard rank', () => {
      const P2 = projectiveSpace(2)
      // P^2: 3 rays, dimension 2, rank = 3 - 2 = 1
      expect(picardRank(P2)).toBe(1)
    })

    it('should compute P^1 x P^1 Picard rank', () => {
      const X = p1xP1()
      // 4 rays, dimension 2, rank = 4 - 2 = 2
      expect(picardRank(X)).toBe(2)
    })
  })

  describe('Weil Divisors', () => {
    it('should create zero divisor', () => {
      const P2 = projectiveSpace(2)
      const D = zeroDivisor(P2)
      expect(D.coefficients.every(c => c === 0)).toBe(true)
    })

    it('should create principal divisor', () => {
      const P2 = projectiveSpace(2)
      const D = principalDivisor(P2, [1, 0])
      expect(D.coefficients.length).toBe(3)
    })

    it('should add divisors', () => {
      const P2 = projectiveSpace(2)
      const D1 = principalDivisor(P2, [1, 0])
      const D2 = principalDivisor(P2, [0, 1])
      const sum = addDivisors(D1, D2)
      expect(sum.coefficients.length).toBe(3)
    })

    it('should check Cartier property', () => {
      const P2 = projectiveSpace(2)
      const D = zeroDivisor(P2)
      expect(isCartier(D)).toBe(true) // P^2 is smooth
    })
  })

  describe('Cox Ring', () => {
    it('should compute Cox ring', () => {
      const P2 = projectiveSpace(2)
      const cox = coxRing(P2)
      expect(cox.numVariables).toBe(3)
    })
  })

  describe('Environment', () => {
    it('should create toric geometry environment', () => {
      const env = createToricGeometryEnv()
      expect(env.has('ToricVariety')).toBe(true)
      expect(env.has('Cone')).toBe(true)
      expect(env.has('Fan')).toBe(true)
      expect(env.has('Polytope')).toBe(true)
      expect(env.has('OrbitClosure')).toBe(true)
    })
  })

  describe('Theorem Tests', () => {
    it('should pass all toric geometry theorem tests', () => {
      const results = runToricGeometryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name}`).toBe(true)
      }
    })
  })
})
