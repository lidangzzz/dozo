/**
 * Tests for Riemann Surfaces: branched covers, uniformization,
 * meromorphic functions, genus computation.
 */

import { describe, it, expect } from 'vitest'
import {
  createRiemannSurfacesEnv,
  genusByRiemannHurwitz,
  genusFromEulerCharacteristic,
  genusFromCanonicalDegree,
  algebraicBranchedCover,
  uniformizationType,
  universalCover,
  riemannRoch,
  canonicalDivisorDegree,
  holomorphicDifferentialDimension,
  meromorphicOnSphere,
  weierstrassGapSequence,
  isWeierstrassGap,
  weierstrassWeight,
  runRiemannSurfacesTheorems,
} from '../src/Geometry/RiemannSurfaces'

describe('Riemann Surfaces', () => {
  it('should create environment', () => {
    const env = createRiemannSurfacesEnv()
    expect(env.has('RiemannSurface')).toBe(true)
    expect(env.has('BranchedCover')).toBe(true)
    expect(env.has('Uniformization')).toBe(true)
  })

  // --- Genus Computation ---
  describe('Genus by Riemann-Hurwitz', () => {
    it('should compute genus 0 for identity cover of the sphere', () => {
      expect(genusByRiemannHurwitz(1, [])).toBe(0)
    })

    it('should compute genus 1 for elliptic curve (w^2 = z(z-1)(z-a))', () => {
      // Double cover with 4 branch points, each index 2
      // 2g - 2 = -2*2 + 4*(2-1) = 0 => g = 1
      expect(genusByRiemannHurwitz(2, [2, 2, 2, 2])).toBe(1)
    })

    it('should compute genus 2 for w^2 with 6 branch points', () => {
      // 2g - 2 = -2*2 + 6*(2-1) = 2 => g = 2
      expect(genusByRiemannHurwitz(2, [2, 2, 2, 2, 2, 2])).toBe(2)
    })

    it('should compute genus 3 for higher degree covers', () => {
      // w^2 with 8 branch points: 2g-2 = -4 + 8 = 4 => g = 3
      expect(genusByRiemannHurwitz(2, [2, 2, 2, 2, 2, 2, 2, 2])).toBe(3)
    })
  })

  describe('Genus from Euler Characteristic', () => {
    it('should compute genus 0 for tetrahedron', () => {
      // V=4, E=6, F=4 => chi=2 => g=0
      expect(genusFromEulerCharacteristic(4, 6, 4)).toBe(0)
    })

    it('should compute genus 0 for cube', () => {
      // V=8, E=12, F=6 => chi=2 => g=0
      expect(genusFromEulerCharacteristic(8, 12, 6)).toBe(0)
    })

    it('should compute genus 0 for octahedron', () => {
      // V=6, E=12, F=8 => chi=2 => g=0
      expect(genusFromEulerCharacteristic(6, 12, 8)).toBe(0)
    })

    it('should compute genus 1 for torus-like triangulation', () => {
      // chi=0 => g=1
      expect(genusFromEulerCharacteristic(9, 27, 18)).toBe(1)
    })
  })

  describe('Genus from Canonical Degree', () => {
    it('should compute genus from canonical divisor degree', () => {
      // g = (degK + 2) / 2
      expect(genusFromCanonicalDegree(-2)).toBe(0)  // sphere
      expect(genusFromCanonicalDegree(0)).toBe(1)   // torus
      expect(genusFromCanonicalDegree(2)).toBe(2)   // genus 2
    })
  })

  // --- Branched Covers ---
  describe('Branched Covers', () => {
    it('should create algebraic branched cover', () => {
      const cover = algebraicBranchedCover(2, [{ point: 0, multiplicity: 1 }])
      expect(cover.sheets).toBe(2)
      expect(cover.name).toBe('w^2 cover')
      expect(cover.branchPoints).toEqual([0])
    })

    it('should compute genus for branched cover', () => {
      const cover = algebraicBranchedCover(2, [
        { point: 0, multiplicity: 1 },
        { point: 1, multiplicity: 1 },
        { point: 2, multiplicity: 1 },
        { point: 3, multiplicity: 1 },
      ])
      // Ramification index for each: 2 / gcd(2, 1) = 2
      // Genus = 1 - 2 + (4 * (2-1)) / 2 = -1 + 2 = 1
      expect(cover.genus).toBe(1)
    })
  })

  // --- Uniformization ---
  describe('Uniformization', () => {
    it('should return sphere for genus 0', () => {
      expect(uniformizationType(0)).toBe('sphere')
    })

    it('should return plane for genus 1', () => {
      expect(uniformizationType(1)).toBe('plane')
    })

    it('should return disc for genus >= 2', () => {
      expect(uniformizationType(2)).toBe('disc')
      expect(uniformizationType(3)).toBe('disc')
      expect(uniformizationType(10)).toBe('disc')
    })
  })

  // --- Universal Cover ---
  describe('Universal Cover', () => {
    it('should give sphere cover for genus 0', () => {
      const uc = universalCover(0)
      expect(uc.cover).toBe('sphere')
      expect(uc.groupType).toBe('trivial')
    })

    it('should give plane cover for genus 1', () => {
      const uc = universalCover(1)
      expect(uc.cover).toBe('plane')
      expect(uc.groupType).toBe('lattice')
    })

    it('should give disc cover for genus >= 2', () => {
      const uc = universalCover(2)
      expect(uc.cover).toBe('disc')
      expect(uc.groupType).toBe('fuchsian')
    })
  })

  // --- Riemann-Roch ---
  describe('Riemann-Roch', () => {
    it('should compute l(D) = deg(D) + 1 for genus 0', () => {
      expect(riemannRoch(0, 3)).toBe(4)
      expect(riemannRoch(0, 0)).toBe(1)
    })

    it('should compute l(D) for genus 1', () => {
      // For g=1 and deg(D) > 0: l(D) = deg(D)
      expect(riemannRoch(1, 3)).toBe(3)
    })

    it('should return 0 for negative divisor degree', () => {
      expect(riemannRoch(1, -1)).toBe(0)
      expect(riemannRoch(0, -1)).toBe(0)
    })
  })

  // --- Canonical Divisor ---
  describe('Canonical Divisor', () => {
    it('should compute canonical divisor degree', () => {
      expect(canonicalDivisorDegree(0)).toBe(-2)
      expect(canonicalDivisorDegree(1)).toBe(0)
      expect(canonicalDivisorDegree(2)).toBe(2)
      expect(canonicalDivisorDegree(3)).toBe(4)
    })
  })

  // --- Holomorphic Differentials ---
  describe('Holomorphic Differentials', () => {
    it('should have dimension equal to genus', () => {
      expect(holomorphicDifferentialDimension(0)).toBe(0)
      expect(holomorphicDifferentialDimension(1)).toBe(1)
      expect(holomorphicDifferentialDimension(3)).toBe(3)
    })
  })

  // --- Meromorphic Functions ---
  describe('Meromorphic Functions on Sphere', () => {
    it('should evaluate f(z) = (z-1)/(z-2) at z=3', () => {
      const val = meromorphicOnSphere([1], [2], 3)
      expect(val).toBeCloseTo(2, 10)
    })

    it('should return Infinity at a pole', () => {
      const val = meromorphicOnSphere([1], [2], 2)
      expect(val).toBe(Infinity)
    })

    it('should handle multiple zeros and poles', () => {
      // f(z) = (z-0)(z-1) / (z-3)(z-4) at z=2
      const val = meromorphicOnSphere([0, 1], [3, 4], 2)
      // (2-0)(2-1) / ((2-3)(2-4)) = 2 / (1 * (-1) * (-2)) = 2/2 = 1
      expect(val).toBeCloseTo(1, 10)
    })

    it('should evaluate to zero at a zero', () => {
      const val = meromorphicOnSphere([5], [10], 5)
      expect(val).toBeCloseTo(0, 10)
    })
  })

  // --- Weierstrass Points ---
  describe('Weierstrass Points', () => {
    it('should return empty gap sequence for genus 0', () => {
      expect(weierstrassGapSequence(0)).toEqual([])
    })

    it('should return {1} for genus 1', () => {
      expect(weierstrassGapSequence(1)).toEqual([1])
    })

    it('should return {1,2,3} for genus 3', () => {
      expect(weierstrassGapSequence(3)).toEqual([1, 2, 3])
    })

    it('should identify Weierstrass gaps correctly', () => {
      expect(isWeierstrassGap(0, 1)).toBe(false)
      expect(isWeierstrassGap(1, 1)).toBe(true)
      expect(isWeierstrassGap(3, 2)).toBe(true)
      expect(isWeierstrassGap(3, 4)).toBe(false)
    })

    it('should compute Weierstrass weight for generic gaps', () => {
      // Generic gaps for genus 2: {1, 2}
      // If actual gaps match, weight = 0
      expect(weierstrassWeight([1, 2], 2)).toBe(0)
      // If actual gaps differ, weight > 0
      expect(weierstrassWeight([1, 3], 2)).toBe(1) // 3 is non-generic for g=2
    })
  })

  // --- Theorem Tests ---
  it('should pass all Riemann surfaces theorem tests', () => {
    const results = runRiemannSurfacesTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
