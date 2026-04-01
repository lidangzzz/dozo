/**
 * Tests for Discrete Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDiscreteGeometryEnv,
  convexHull,
  polygonArea,
  polygonPerimeter,
  pointInConvexPolygon,
  delaunayTriangulation,
  voronoiDiagram,
  circumcenter,
  verifyDelaunayProperty,
  minkowskiTheoremCheck,
  latticeDeterminant,
  spherePackingDensity,
  distance,
  triangleArea,
  runDiscreteGeometryTheorems
} from '../src/Geometry/DiscreteGeometry'
import type { Point2D } from '../src/Geometry/DiscreteGeometry'

describe('Discrete Geometry', () => {
  it('should create environment', () => {
    const env = createDiscreteGeometryEnv()
    expect(env.has('ConvexHull')).toBe(true)
    expect(env.has('DelaunayTriangulation')).toBe(true)
    expect(env.has('VoronoiDiagram')).toBe(true)
  })

  describe('Convex Hull', () => {
    it('should compute hull of triangle with interior point', () => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0, y: 1 }, { x: 0.25, y: 0.25 }]
      const hull = convexHull(pts)
      expect(hull.length).toBe(3)
    })

    it('should compute hull of square with center', () => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 1, y: 1 }, { x: 0, y: 1 }, { x: 0.5, y: 0.5 }]
      const hull = convexHull(pts)
      expect(hull.length).toBe(4)
    })

    it('should compute correct area', () => {
      const hull = convexHull([{ x: 0, y: 0 }, { x: 3, y: 0 }, { x: 0, y: 4 }])
      expect(polygonArea(hull)).toBeCloseTo(6, 10)
    })

    it('should compute perimeter', () => {
      const square: Point2D[] = [{ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 1, y: 1 }, { x: 0, y: 1 }]
      expect(polygonPerimeter(square)).toBeCloseTo(4, 10)
    })

    it('should detect point inside convex polygon', () => {
      const hull: Point2D[] = [{ x: 0, y: 0 }, { x: 2, y: 0 }, { x: 2, y: 2 }, { x: 0, y: 2 }]
      expect(pointInConvexPolygon({ x: 1, y: 1 }, hull)).toBe(true)
      expect(pointInConvexPolygon({ x: 3, y: 3 }, hull)).toBe(false)
    })
  })

  describe('Delaunay Triangulation', () => {
    it('should triangulate a square', () => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 1, y: 1 }, { x: 0, y: 1 }]
      const tri = delaunayTriangulation(pts)
      expect(tri.length).toBe(2)
    })

    it('should satisfy Delaunay property', () => {
      const pts: Point2D[] = [
        { x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0.5, y: 1 }, { x: 2, y: 0.5 }
      ]
      const tri = delaunayTriangulation(pts)
      expect(verifyDelaunayProperty(pts, tri)).toBe(true)
    })

    it('should handle collinear-adjacent points', () => {
      const pts: Point2D[] = [
        { x: 0, y: 0 }, { x: 1, y: 0 }, { x: 2, y: 0 }, { x: 1, y: 1 }
      ]
      const tri = delaunayTriangulation(pts)
      // Should produce valid triangles
      expect(tri.length).toBeGreaterThanOrEqual(1)
    })
  })

  describe('Voronoi Diagram', () => {
    it('should produce correct number of cells', () => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 2, y: 0 }, { x: 1, y: 2 }]
      const cells = voronoiDiagram(pts)
      expect(cells.length).toBe(3)
    })
  })

  describe('Circumcenter', () => {
    it('should compute circumcenter of equilateral triangle', () => {
      const cc = circumcenter({ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0.5, y: Math.sqrt(3) / 2 })
      expect(cc).not.toBeNull()
      expect(cc!.x).toBeCloseTo(0.5, 10)
      expect(cc!.y).toBeCloseTo(Math.sqrt(3) / 6, 10)
    })

    it('should return null for degenerate triangle', () => {
      const cc = circumcenter({ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 2, y: 0 })
      expect(cc).toBeNull()
    })
  })

  describe('Minkowski Theorem', () => {
    it('should detect sufficient volume', () => {
      expect(minkowskiTheoremCheck(10, 1, 2)).toBe(true)
    })

    it('should detect insufficient volume', () => {
      expect(minkowskiTheoremCheck(3, 1, 2)).toBe(false)
    })
  })

  describe('Lattice', () => {
    it('should compute determinant of unit basis', () => {
      const basis: [Point2D, Point2D] = [{ x: 1, y: 0 }, { x: 0, y: 1 }]
      expect(latticeDeterminant(basis)).toBeCloseTo(1, 10)
    })

    it('should compute 2D sphere packing density', () => {
      const density = spherePackingDensity(Math.sqrt(3) / 2, 0.5, 2)
      expect(density).toBeCloseTo(Math.PI / (2 * Math.sqrt(3)), 8)
    })
  })

  describe('Utilities', () => {
    it('should compute distance', () => {
      expect(distance({ x: 0, y: 0 }, { x: 3, y: 4 })).toBeCloseTo(5, 10)
    })

    it('should compute triangle area', () => {
      expect(triangleArea({ x: 0, y: 0 }, { x: 4, y: 0 }, { x: 0, y: 3 })).toBeCloseTo(6, 10)
    })
  })

  it('should pass all discrete geometry theorem tests', () => {
    const results = runDiscreteGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
