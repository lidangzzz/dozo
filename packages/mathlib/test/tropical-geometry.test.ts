/**
 * Tests for Tropical Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createTropicalGeometryEnv,
  tropicalAdd,
  tropicalMul,
  tropicalDiv,
  tropicalPow,
  TROPICAL_ZERO,
  TROPICAL_ONE,
  evalTropicalPoly,
  tropicalRoots,
  newtonPolygon,
  convexHull,
  polygonArea,
  latticeInteriorPoints,
  computeTropicalCurve,
  runTropicalGeometryTheorems
} from '../src/Geometry/TropicalGeometry'

describe('Tropical Geometry', () => {
  it('should create environment', () => {
    const env = createTropicalGeometryEnv()
    expect(env.has('TropicalSemiring')).toBe(true)
    expect(env.has('TropicalCurve')).toBe(true)
    expect(env.has('NewtonPolygon')).toBe(true)
  })

  describe('Tropical Arithmetic', () => {
    it('should compute tropical addition', () => {
      expect(tropicalAdd(3, 5)).toBe(5)
      expect(tropicalAdd(-1, 2)).toBe(2)
    })

    it('should compute tropical multiplication', () => {
      expect(tropicalMul(3, 5)).toBe(8)
      expect(tropicalMul(-2, 3)).toBe(1)
    })

    it('should compute tropical division', () => {
      expect(tropicalDiv(8, 3)).toBe(5)
    })

    it('should compute tropical power', () => {
      expect(tropicalPow(3, 4)).toBe(12)
    })

    it('should have correct identity elements', () => {
      expect(tropicalAdd(3, TROPICAL_ZERO)).toBe(3)
      expect(tropicalMul(3, TROPICAL_ONE)).toBe(3)
    })
  })

  describe('Tropical Polynomials', () => {
    it('should evaluate tropical polynomial', () => {
      const monomials = [
        { coefficient: 0, exponents: [1] },
        { coefficient: 1, exponents: [2] }
      ]
      expect(evalTropicalPoly(monomials, [0])).toBe(1)
      expect(evalTropicalPoly(monomials, [2])).toBe(5)
    })

    it('should find tropical roots', () => {
      const monomials = [
        { coefficient: 0, exponents: [1] },
        { coefficient: 1, exponents: [2] }
      ]
      const roots = tropicalRoots(monomials, [-5, 5], 500)
      expect(roots.length).toBeGreaterThan(0)
    })
  })

  describe('Newton Polygons', () => {
    it('should compute convex hull of triangle', () => {
      const triangle = [[0, 0], [1, 0], [0, 1]]
      const hull = convexHull(triangle)
      expect(hull.length).toBe(3)
    })

    it('should compute Newton polygon', () => {
      const exponents = [[0, 0], [2, 0], [0, 2]]
      const hull = newtonPolygon(exponents)
      expect(hull.length).toBeGreaterThanOrEqual(3)
    })

    it('should compute polygon area', () => {
      const triangle = [[0, 0], [1, 0], [0, 1]]
      expect(polygonArea(triangle)).toBeCloseTo(0.5, 10)
    })

    it('should compute lattice interior via Pick\'s theorem', () => {
      // Unit square: area=1, boundary=4, interior = 1 - 2 + 1 = 0
      const area = 1
      const boundary = 4
      const interior = latticeInteriorPoints(area, boundary)
      expect(interior).toBeCloseTo(0, 10)
    })
  })

  describe('Tropical Curves', () => {
    it('should compute tropical curve', () => {
      const monomials = [
        { coefficient: 0, exponents: [2, 0] },
        { coefficient: 0, exponents: [0, 2] },
        { coefficient: 0, exponents: [1, 1] }
      ]
      const curve = computeTropicalCurve(monomials, 30)
      expect(curve.vertices.length).toBeGreaterThan(0)
    })
  })

  it('should pass all tropical geometry theorem tests', () => {
    const results = runTropicalGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
