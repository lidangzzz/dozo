/**
 * Tests for Algebraic Topology Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicTopologyGeometryEnv,
  eulerCharacteristic,
  eulerCharacteristicPolyhedron,
  simplicialHomology,
  isManifold,
  fundamentalGroupAbelianization,
} from '../src/Geometry/AlgebraicTopologyGeometry'

describe('Algebraic Topology Geometry', () => {
  it('should create environment with axioms', () => {
    const env = createAlgebraicTopologyGeometryEnv()
    expect(env.has('SimplicialComplex')).toBe(true)
    expect(env.has('ChainComplex')).toBe(true)
    expect(env.has('HomologyGroup')).toBe(true)
  })

  describe('Euler Characteristic', () => {
    it('should compute chi for tetrahedron: V=4, E=6, F=4 => 2', () => {
      expect(eulerCharacteristic(4, 6, 4)).toBe(2)
    })

    it('should compute chi for cube: V=8, E=12, F=6 => 2', () => {
      expect(eulerCharacteristic(8, 12, 6)).toBe(2)
    })

    it('should compute chi for triangle: V=3, E=3, F=1 => 1', () => {
      expect(eulerCharacteristic(3, 3, 1)).toBe(1)
    })

    it('should compute chi for edge: V=2, E=1, F=0 => 1', () => {
      expect(eulerCharacteristic(2, 1, 0)).toBe(1)
    })

    it('should compute chi for empty: V=0, E=0, F=0 => 0', () => {
      expect(eulerCharacteristic(0, 0, 0)).toBe(0)
    })

    it('should compute chi for single point: V=1, E=0, F=0 => 1', () => {
      expect(eulerCharacteristic(1, 0, 0)).toBe(1)
    })
  })

  describe('Euler Characteristic from Face List', () => {
    it('should compute chi for tetrahedron from faces', () => {
      const faces = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
      expect(eulerCharacteristicPolyhedron(faces)).toBe(2)
    })

    it('should compute chi for cube from faces', () => {
      const cube = [
        [0, 1, 2, 3],
        [4, 5, 6, 7],
        [0, 1, 5, 4],
        [2, 3, 7, 6],
        [0, 3, 7, 4],
        [1, 2, 6, 5],
      ]
      expect(eulerCharacteristicPolyhedron(cube)).toBe(2)
    })

    it('should compute chi for single triangle', () => {
      expect(eulerCharacteristicPolyhedron([[0, 1, 2]])).toBe(1)
    })

    it('should compute chi for two triangles sharing an edge', () => {
      // Two triangles: [0,1,2] and [1,2,3]
      // V=4, E=5, F=2 => chi=1
      expect(eulerCharacteristicPolyhedron([[0, 1, 2], [1, 2, 3]])).toBe(1)
    })
  })

  describe('Simplicial Homology (Betti Numbers)', () => {
    it('should give Betti [1] for a single point', () => {
      const betti = simplicialHomology([[[0]]])
      expect(betti[0]).toBe(1)
    })

    it('should give Betti [1, 1] for triangle boundary (S^1)', () => {
      const betti = simplicialHomology([
        [[0], [1], [2]],
        [[0, 1], [1, 2], [0, 2]],
      ])
      expect(betti[0]).toBe(1)
      expect(betti[1]).toBe(1)
    })

    it('should give Betti [1, 0] for solid triangle (disk)', () => {
      const betti = simplicialHomology([
        [[0], [1], [2]],
        [[0, 1], [1, 2], [0, 2]],
        [[0, 1, 2]],
      ])
      expect(betti[0]).toBe(1)
      expect(betti[1]).toBe(0)
    })

    it('should give Betti [1, 0, 1] for tetrahedron surface (S^2)', () => {
      const betti = simplicialHomology([
        [[0], [1], [2], [3]],
        [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
      ])
      expect(betti[0]).toBe(1)
      expect(betti[1]).toBe(0)
      expect(betti[2]).toBe(1)
    })

    it('should give Betti [1, 0, 0] for solid tetrahedron (3-ball)', () => {
      const betti = simplicialHomology([
        [[0], [1], [2], [3]],
        [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
        [[0, 1, 2, 3]],
      ])
      expect(betti[0]).toBe(1)
      expect(betti[1]).toBe(0)
      expect(betti[2]).toBe(0)
    })

    it('should give Betti [2, 0] for two disjoint points', () => {
      const betti = simplicialHomology([[[0], [1]]])
      expect(betti[0]).toBe(2)
    })

    it('should give Betti [1, 0] for single edge', () => {
      const betti = simplicialHomology([
        [[0], [1]],
        [[0, 1]],
      ])
      expect(betti[0]).toBe(1)
      expect(betti[1]).toBe(0)
    })
  })

  describe('Manifold Check', () => {
    it('should identify tetrahedron surface as manifold', () => {
      const simplices = [
        [[0], [1], [2], [3]],
        [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
      ]
      expect(isManifold(simplices)).toBe(true)
    })

    it('should identify a single edge as manifold', () => {
      const simplices = [
        [[0], [1]],
        [[0, 1]],
      ]
      expect(isManifold(simplices)).toBe(true)
    })

    it('should reject non-manifold: three triangles sharing one edge', () => {
      // Three 2-simplices sharing edge [0,1]
      const simplices = [
        [[0], [1], [2], [3], [4]],
        [[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4]],
        [[0, 1, 2], [0, 1, 3], [0, 1, 4]],
      ]
      // Edge [0,1] is shared by 3 triangles, which violates manifold condition
      expect(isManifold(simplices)).toBe(false)
    })
  })

  describe('Fundamental Group Abelianization', () => {
    it('should return Betti numbers for abelianization', () => {
      expect(fundamentalGroupAbelianization([1, 1])).toEqual([1, 1])
      expect(fundamentalGroupAbelianization([1, 0])).toEqual([1, 0])
      expect(fundamentalGroupAbelianization([1, 0, 1])).toEqual([1, 0, 1])
    })

    it('should clamp negative values to 0', () => {
      expect(fundamentalGroupAbelianization([-1, 2])).toEqual([0, 2])
    })
  })
})
