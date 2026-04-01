/**
 * Tests for Computational Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createComputationalGeometryEnv,
  crossProduct2D,
  convexHullGiftWrapping,
  pointInPolygon,
  polygonArea,
  delaunayTriangulation,
  voronoiDiagram,
  closestPair,
} from '../src/Geometry/ComputationalGeometry'

describe('Computational Geometry', () => {
  it('should create environment with axioms', () => {
    const env = createComputationalGeometryEnv()
    expect(env.has('Point')).toBe(true)
    expect(env.has('Polygon')).toBe(true)
    expect(env.has('Triangulation')).toBe(true)
  })

  describe('Cross Product 2D', () => {
    it('should compute cross product of basis vectors', () => {
      expect(crossProduct2D([1, 0], [0, 1])).toBe(1)
      expect(crossProduct2D([0, 1], [1, 0])).toBe(-1)
    })

    it('should return 0 for parallel vectors', () => {
      expect(crossProduct2D([1, 0], [1, 0])).toBe(0)
      expect(crossProduct2D([3, 0], [5, 0])).toBe(0)
    })

    it('should be anti-symmetric', () => {
      expect(crossProduct2D([3, 4], [1, 2])).toBe(-crossProduct2D([1, 2], [3, 4]))
    })

    it('should be bilinear', () => {
      // (2*a) x b = 2 * (a x b)
      const a: [number, number] = [1, 2]
      const b: [number, number] = [3, 4]
      expect(crossProduct2D([2 * a[0], 2 * a[1]], b)).toBe(2 * crossProduct2D(a, b))
    })
  })

  describe('Convex Hull (Gift Wrapping)', () => {
    it('should return hull of triangle', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [0, 1]]
      const hull = convexHullGiftWrapping(pts)
      expect(hull.length).toBe(3)
    })

    it('should return hull of square with interior point', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1], [0.5, 0.5]]
      const hull = convexHullGiftWrapping(pts)
      expect(hull.length).toBe(4)
      expect(Math.abs(polygonArea(hull) - 1)).toBeLessThan(1e-10)
    })

    it('should handle collinear points', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [2, 0]]
      const hull = convexHullGiftWrapping(pts)
      expect(hull.length).toBe(2)
    })

    it('should handle single point', () => {
      const hull = convexHullGiftWrapping([[5, 5]])
      expect(hull.length).toBe(1)
    })

    it('should handle two points', () => {
      const hull = convexHullGiftWrapping([[0, 0], [1, 1]])
      expect(hull.length).toBe(2)
    })

    it('should handle pentagon', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [1.5, 0.5], [1, 1], [0, 1]]
      const hull = convexHullGiftWrapping(pts)
      expect(hull.length).toBe(5)
    })
  })

  describe('Point in Polygon', () => {
    it('should detect point inside square', () => {
      const sq: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      expect(pointInPolygon([0.5, 0.5], sq)).toBe(true)
    })

    it('should detect point outside square', () => {
      const sq: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      expect(pointInPolygon([2, 2], sq)).toBe(false)
    })

    it('should detect point inside triangle', () => {
      const tri: [number, number][] = [[0, 0], [2, 0], [1, 2]]
      expect(pointInPolygon([1, 0.5], tri)).toBe(true)
    })

    it('should detect point outside triangle', () => {
      const tri: [number, number][] = [[0, 0], [2, 0], [1, 2]]
      expect(pointInPolygon([5, 5], tri)).toBe(false)
    })
  })

  describe('Polygon Area (Shoelace)', () => {
    it('should compute area of unit square', () => {
      const sq: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      expect(polygonArea(sq)).toBeCloseTo(1, 10)
    })

    it('should compute area of triangle', () => {
      const tri: [number, number][] = [[0, 0], [1, 0], [0, 1]]
      expect(polygonArea(tri)).toBeCloseTo(0.5, 10)
    })

    it('should compute area of 3-4-5 triangle', () => {
      const tri: [number, number][] = [[0, 0], [4, 0], [0, 3]]
      expect(polygonArea(tri)).toBeCloseTo(6, 10)
    })

    it('should compute area of larger polygon', () => {
      // Rectangle 2x3
      const rect: [number, number][] = [[0, 0], [2, 0], [2, 3], [0, 3]]
      expect(polygonArea(rect)).toBeCloseTo(6, 10)
    })
  })

  describe('Delaunay Triangulation', () => {
    it('should triangulate 3 points into 1 triangle', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [0, 1]]
      const tris = delaunayTriangulation(pts)
      expect(tris.length).toBe(1)
    })

    it('should triangulate 4 points (square) into 2 triangles', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      const tris = delaunayTriangulation(pts)
      expect(tris.length).toBe(2)
    })

    it('should return empty for fewer than 3 points', () => {
      expect(delaunayTriangulation([])).toEqual([])
      expect(delaunayTriangulation([[0, 0]])).toEqual([])
      expect(delaunayTriangulation([[0, 0], [1, 1]])).toEqual([])
    })

    it('should produce valid triangles (all indices in range)', () => {
      const pts: [number, number][] = [[0, 0], [2, 0], [2, 2], [0, 2], [1, 1]]
      const tris = delaunayTriangulation(pts)
      for (const tri of tris) {
        expect(tri.length).toBe(3)
        for (const idx of tri) {
          expect(idx).toBeGreaterThanOrEqual(0)
          expect(idx).toBeLessThan(5)
        }
      }
    })
  })

  describe('Voronoi Diagram', () => {
    it('should produce cells for two points', () => {
      const pts: [number, number][] = [[0, 0], [2, 0]]
      const v = voronoiDiagram(pts, [4, 4])
      expect(v.length).toBe(2)
    })

    it('should handle single point', () => {
      const v = voronoiDiagram([[1, 1]], [4, 4])
      expect(v.length).toBe(1)
      expect(v[0]).toBeNull()
    })

    it('should handle empty input', () => {
      const v = voronoiDiagram([], [4, 4])
      expect(v.length).toBe(0)
    })
  })

  describe('Closest Pair', () => {
    it('should find closest pair among simple points', () => {
      const pts: [number, number][] = [[0, 0], [3, 4], [1, 0], [10, 10]]
      const cp = closestPair(pts)
      expect(cp.i).toBe(0)
      expect(cp.j).toBe(2)
      expect(cp.dist).toBeCloseTo(1, 10)
    })

    it('should handle two points', () => {
      const pts: [number, number][] = [[0, 0], [3, 4]]
      const cp = closestPair(pts)
      expect(cp.dist).toBeCloseTo(5, 10)
    })

    it('should find distance 0 for identical points', () => {
      const pts: [number, number][] = [[1, 1], [1, 1]]
      const cp = closestPair(pts)
      expect(cp.dist).toBeCloseTo(0, 10)
    })

    it('should handle three collinear points', () => {
      const pts: [number, number][] = [[0, 0], [1, 0], [2, 0]]
      const cp = closestPair(pts)
      expect(cp.dist).toBeCloseTo(1, 10)
    })
  })
})
