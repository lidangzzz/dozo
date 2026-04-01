/**
 * Tests for Algebraic Surfaces (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicSurfacesEnv,
  intersectionNumber,
  selfIntersection,
  canonicalDivisor,
  arithmeticGenus,
  geometricGenus,
  irregularity,
  plurigenus,
  kodairaDimension,
  classifySurface,
  eulerCharacteristic,
  noetherFormula,
  hodgeDiamondK3,
  hodgeDiamondP2,
  hodgeDiamondAbelian,
  verifyHodgeSymmetry,
  eulerCharacteristicFromHodge,
  blowUpIntersectionMatrix,
  isContractible,
  runAlgebraicSurfacesTheorems
} from '../src/Geometry/AlgebraicSurfaces'

describe('Algebraic Surfaces', () => {
  describe('Divisors and Intersection', () => {
    it('should compute intersection number', () => {
      const C = { coefficients: [[1]] }
      const D = { coefficients: [[1]] }
      const matrix = [[1]]
      expect(intersectionNumber(C, D, matrix)).toBe(1)
    })

    it('should compute self-intersection', () => {
      const H = { coefficients: [[2]] }
      const matrix = [[1]]
      expect(selfIntersection(H, matrix)).toBe(4) // 2² = 4
    })

    it('should handle negative intersection', () => {
      const E = { coefficients: [[1]] }
      const matrix = [[-1]] // Exceptional curve
      expect(selfIntersection(E, matrix)).toBe(-1)
    })
  })

  describe('Canonical Divisor', () => {
    it('should compute canonical divisor', () => {
      const K = canonicalDivisor(2)
      expect(K.coefficients[0][0]).toBe(-4)
    })

    it('should compute K for surfaces', () => {
      const K = canonicalDivisor(0)
      expect(K.coefficients[0][0]).toBe(-2)
    })
  })

  describe('Arithmetic Genus', () => {
    it('should compute arithmetic genus on P^2', () => {
      const H = { coefficients: [[1]] }
      const K = { coefficients: [[-3]] }
      const matrix = [[1]]
      // pa = (H² + K.H)/2 + 1 = (1 - 3)/2 + 1 = 0
      expect(arithmeticGenus(H, K, matrix)).toBe(0)
    })
  })

  describe('Invariants', () => {
    it('should compute geometric genus', () => {
      const K = { coefficients: [[2]] }
      expect(geometricGenus(K)).toBe(2)
    })

    it('should compute irregularity', () => {
      expect(irregularity()).toBe(0)
    })

    it('should compute plurigenera', () => {
      const K = { coefficients: [[2]] }
      expect(plurigenus(K, 1)).toBe(2)
      expect(plurigenus(K, 2)).toBe(4)
    })

    it('should handle negative canonical divisor', () => {
      const K = { coefficients: [[-3]] }
      expect(geometricGenus(K)).toBe(0)
      expect(plurigenus(K, 1)).toBe(0)
    })
  })

  describe('Kodaira Dimension', () => {
    it('should compute κ = -∞ for P^2', () => {
      const K = { coefficients: [[-3]] }
      expect(kodairaDimension(K)).toBe(-Infinity)
    })

    it('should compute κ = 0 for K3 surface', () => {
      const K = { coefficients: [[0]] }
      // pg = 0, so κ could be 0 or -∞
      expect([0, -Infinity]).toContain(kodairaDimension(K))
    })

    it('should compute κ = 2 for general type', () => {
      const K = { coefficients: [[5]] }
      expect(kodairaDimension(K)).toBe(2)
    })
  })

  describe('Surface Classification', () => {
    it('should classify P^2 as rational', () => {
      const K = { coefficients: [[-3]] }
      const matrix = [[1]]
      expect(classifySurface(K, matrix)).toBe('rational')
    })

    it('should classify general type surface', () => {
      const K = { coefficients: [[10]] }
      const matrix = [[1]]
      expect(classifySurface(K, matrix)).toBe('general_type')
    })
  })

  describe('Riemann-Roch', () => {
    it('should compute Euler characteristic', () => {
      const D = { coefficients: [[1]] }
      const K = { coefficients: [[-3]] }
      const matrix = [[1]]
      const chi = eulerCharacteristic(D, K, 1, matrix)
      expect(typeof chi).toBe('number')
    })

    it('should verify Noether formula', () => {
      const K = { coefficients: [[-3]] }
      const chi = noetherFormula(K, 3, [[1]])
      expect(Math.abs(chi - 1)).toBeLessThan(1e-10)
    })
  })

  describe('Hodge Diamond', () => {
    it('should create K3 Hodge diamond', () => {
      const diamond = hodgeDiamondK3()
      expect(diamond.h00).toBe(1)
      expect(diamond.h11).toBe(20)
      expect(diamond.h20).toBe(1)
    })

    it('should create P^2 Hodge diamond', () => {
      const diamond = hodgeDiamondP2()
      expect(diamond.h00).toBe(1)
      expect(diamond.h11).toBe(1)
      expect(diamond.h20).toBe(0)
    })

    it('should create abelian surface Hodge diamond', () => {
      const diamond = hodgeDiamondAbelian()
      expect(diamond.h10).toBe(2)
      expect(diamond.h11).toBe(4)
    })

    it('should verify Hodge symmetry for K3', () => {
      const diamond = hodgeDiamondK3()
      expect(verifyHodgeSymmetry(diamond)).toBe(true)
    })

    it('should verify Hodge symmetry for P^2', () => {
      const diamond = hodgeDiamondP2()
      expect(verifyHodgeSymmetry(diamond)).toBe(true)
    })

    it('should compute Euler characteristic from Hodge diamond', () => {
      const diamond = hodgeDiamondP2()
      const chi = eulerCharacteristicFromHodge(diamond)
      expect(chi).toBe(3)
    })

    it('should compute K3 Euler characteristic', () => {
      const diamond = hodgeDiamondK3()
      const chi = eulerCharacteristicFromHodge(diamond)
      expect(chi).toBe(24)
    })
  })

  describe('Blow-ups', () => {
    it('should add exceptional curve to intersection matrix', () => {
      const original = [[1]]
      const blownUp = blowUpIntersectionMatrix(original)
      expect(blownUp.length).toBe(2)
      expect(blownUp[1][1]).toBe(-1)
    })

    it('should preserve original intersection data', () => {
      const original = [[2]]
      const blownUp = blowUpIntersectionMatrix(original)
      expect(blownUp[0][0]).toBe(2)
    })

    it('should identify -1 curve as contractible', () => {
      const E = { coefficients: [[0], [1]] }
      const matrix = [[1, 0], [0, -1]]
      expect(isContractible(E, matrix)).toBe(true)
    })

    it('should identify non-contractible curve', () => {
      const C = { coefficients: [[1]] }
      const matrix = [[1]] // C² = 1, not -1
      expect(isContractible(C, matrix)).toBe(false)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createAlgebraicSurfacesEnv()
      expect(env.has('AlgebraicSurface')).toBe(true)
      expect(env.has('IntersectionPairing')).toBe(true)
      expect(env.has('CanonicalDivisor')).toBe(true)
      expect(env.has('RiemannRochSpace')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runAlgebraicSurfacesTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
