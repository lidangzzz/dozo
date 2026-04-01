/**
 * Tests for Projective Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createProjectiveGeometryEnv,
  homogeneousToAffine,
  affineToHomogeneous,
  projectiveLine,
  projectiveMeet,
  crossRatio,
  isCollinear,
  isConcurrent,
  perspectiveTransform,
  pappusTheorem,
  desarguesTheorem,
  runProjectiveGeometryTheorems,
} from '../src/Geometry/ProjectiveGeometry'

describe('Projective Geometry', () => {
  it('should create environment', () => {
    const env = createProjectiveGeometryEnv()
    expect(env.has('ProjectiveSpace')).toBe(true)
    expect(env.has('Incidence')).toBe(true)
    expect(env.has('CrossRatio')).toBe(true)
  })

  // --- Coordinate Conversions ---

  describe('Coordinate Conversions', () => {
    it('should convert affine to homogeneous with w=1', () => {
      const result = affineToHomogeneous([2, 3])
      expect(result).toEqual([2, 3, 1])
    })

    it('should convert affine to homogeneous with custom weight', () => {
      const result = affineToHomogeneous([2, 3], 5)
      expect(result).toEqual([2, 3, 5])
    })

    it('should convert homogeneous to affine', () => {
      const result = homogeneousToAffine([4, 6, 2])
      expect(result[0]).toBeCloseTo(2, 10)
      expect(result[1]).toBeCloseTo(3, 10)
    })

    it('should be invariant under homogeneous scaling', () => {
      const pt = [2, 3]
      // Both [2,3,1] and [10,15,5] represent the same affine point (2,3)
      const h1 = affineToHomogeneous(pt, 1)
      const h2 = [2 * 5, 3 * 5, 1 * 5] // scaled by 5
      const a1 = homogeneousToAffine(h1)
      const a2 = homogeneousToAffine(h2)
      expect(a1[0]).toBeCloseTo(a2[0], 10)
      expect(a1[1]).toBeCloseTo(a2[1], 10)
    })

    it('should throw for point at infinity', () => {
      expect(() => homogeneousToAffine([1, 2, 0])).toThrow()
    })
  })

  // --- Line Through Two Points ---

  describe('Projective Line', () => {
    it('should compute line through two points', () => {
      // Points (0,0) and (1,1) => cross product gives line y - x = 0 i.e. [-1, 1, 0]
      const line = projectiveLine([0, 0, 1], [1, 1, 1])
      // Normalize: line is proportional to [-1, 1, 0]
      const norm = Math.sqrt(line[0] * line[0] + line[1] * line[1] + line[2] * line[2])
      expect(line[0] / norm).toBeCloseTo(-1 / Math.SQRT2, 10)
      expect(line[1] / norm).toBeCloseTo(1 / Math.SQRT2, 10)
      expect(line[2] / norm).toBeCloseTo(0, 10)
    })

    it('should produce a line that both points lie on', () => {
      const p1 = [2, 3, 1]
      const p2 = [5, 7, 1]
      const line = projectiveLine(p1, p2)
      const inc1 = line[0] * p1[0] + line[1] * p1[1] + line[2] * p1[2]
      const inc2 = line[0] * p2[0] + line[1] * p2[1] + line[2] * p2[2]
      expect(inc1).toBeCloseTo(0, 10)
      expect(inc2).toBeCloseTo(0, 10)
    })

    it('should compute the x-axis', () => {
      // Line through (0,0) and (1,0) => y = 0 => [0, 1, 0]
      const line = projectiveLine([0, 0, 1], [1, 0, 1])
      // Should be proportional to [0, 1, 0]
      expect(line[0]).toBeCloseTo(0, 10)
      expect(line[2]).toBeCloseTo(0, 10)
      expect(Math.abs(line[1])).toBeGreaterThan(0)
    })
  })

  // --- Meet of Two Lines ---

  describe('Projective Meet', () => {
    it('should compute intersection of x=0 and y=0 as origin', () => {
      const meet = projectiveMeet([1, 0, 0], [0, 1, 0])
      // Should be [0, 0, *], normalize by last coord
      expect(meet[0] / meet[2]).toBeCloseTo(0, 10)
      expect(meet[1] / meet[2]).toBeCloseTo(0, 10)
    })

    it('should compute intersection of x+y=2 and x-y=0 as (1,1)', () => {
      const l1 = [1, 1, -2] // x + y - 2 = 0
      const l2 = [1, -1, 0] // x - y = 0
      const meet = projectiveMeet(l1, l2)
      expect(meet[0] / meet[2]).toBeCloseTo(1, 10)
      expect(meet[1] / meet[2]).toBeCloseTo(1, 10)
    })

    it('should give a point that lies on both lines', () => {
      const l1 = [2, -1, 1]
      const l2 = [1, 3, -2]
      const meet = projectiveMeet(l1, l2)
      const inc1 = l1[0] * meet[0] + l1[1] * meet[1] + l1[2] * meet[2]
      const inc2 = l2[0] * meet[0] + l2[1] * meet[1] + l2[2] * meet[2]
      expect(inc1).toBeCloseTo(0, 10)
      expect(inc2).toBeCloseTo(0, 10)
    })
  })

  // --- Cross Ratio ---

  describe('Cross Ratio', () => {
    it('should compute standard cross ratio (0, inf; 1, t) = 1/t', () => {
      const t = 3
      // (0, inf; 1, t): a2=inf => (a1-a3)/(a1-a4) = (0-1)/(0-t) = 1/t
      const cr = crossRatio([0, 1], [1, 0], [1, 1], [t, 1])
      expect(cr).toBeCloseTo(1 / t, 10)
    })

    it('should be 1 when inner points coincide', () => {
      // (a, b; c, c) = 1
      const a: number[] = [0, 1]
      const b: number[] = [1, 0]
      const c: number[] = [2, 1]
      const cr = crossRatio(a, b, c, c)
      expect(cr).toBeCloseTo(1, 8)
    })

    it('should compute harmonic conjugate cross ratio as -1', () => {
      // (0, inf; 1, -1) = -1
      const cr = crossRatio([0, 1], [1, 0], [1, 1], [-1, 1])
      expect(cr).toBeCloseTo(-1, 10)
    })

    it('should be invariant under projective scaling', () => {
      // Cross ratio should be the same if we scale all points
      const cr1 = crossRatio([1, 1], [3, 1], [2, 1], [4, 1])
      const s = 5
      const cr2 = crossRatio([1 * s, s], [3 * s, s], [2 * s, s], [4 * s, s])
      expect(cr1).toBeCloseTo(cr2, 10)
    })
  })

  // --- Collinearity ---

  describe('Collinearity', () => {
    it('should detect collinear points on a line', () => {
      expect(isCollinear([[0, 0, 1], [1, 1, 1], [2, 2, 1]])).toBe(true)
    })

    it('should detect collinear points on x-axis', () => {
      expect(isCollinear([[0, 0, 1], [1, 0, 1], [5, 0, 1]])).toBe(true)
    })

    it('should detect non-collinear points', () => {
      expect(isCollinear([[0, 0, 1], [1, 0, 1], [0, 1, 1]])).toBe(false)
    })

    it('should return true for fewer than 3 points', () => {
      expect(isCollinear([[1, 2, 1]])).toBe(true)
      expect(isCollinear([[1, 2, 1], [3, 4, 1]])).toBe(true)
    })
  })

  // --- Concurrency ---

  describe('Concurrency', () => {
    it('should detect concurrent lines through origin', () => {
      expect(isConcurrent([[1, 0, 0], [0, 1, 0], [1, 1, 0]])).toBe(true)
    })

    it('should detect concurrent lines through a common point', () => {
      // Lines through (1, 1): (x-1)=0, (y-1)=0, (x-y)=0
      expect(isConcurrent([[1, 0, -1], [0, 1, -1], [1, -1, 0]])).toBe(true)
    })

    it('should detect non-concurrent lines', () => {
      // x=0, y=0, x+y=1 — no common intersection
      expect(isConcurrent([[1, 0, 0], [0, 1, 0], [1, 1, -1]])).toBe(false)
    })

    it('should return true for fewer than 3 lines', () => {
      expect(isConcurrent([[1, 0, 0]])).toBe(true)
      expect(isConcurrent([[1, 0, 0], [0, 1, 0]])).toBe(true)
    })
  })

  // --- Perspective Transform ---

  describe('Perspective Transform', () => {
    it('should project a point onto an image plane', () => {
      const center = [0, 0, 1]
      const point = [2, 4, 1]
      const plane = [1, 0, -1] // x = 1
      const result = perspectiveTransform(point, center, plane)
      expect(result[0] / result[2]).toBeCloseTo(1, 8)
      expect(result[1] / result[2]).toBeCloseTo(2, 8)
    })

    it('should project vertically onto y=0 plane', () => {
      const center = [0, 5, 1]
      const point = [2, 10, 1]
      const plane = [0, 1, 0] // y = 0
      const result = perspectiveTransform(point, center, plane)
      expect(result[1] / result[2]).toBeCloseTo(0, 8)
    })
  })

  // --- Pappus' Theorem ---

  describe('Pappus\' Theorem', () => {
    it('should hold for two distinct lines', () => {
      // Line 1 (y=0): a1=(0,0), a2=(1,0), a3=(2,0)
      // Line 2 (y=1): b1=(0,1), b2=(2,1), b3=(3,1)
      expect(
        pappusTheorem(
          [0, 0, 1], [1, 0, 1], [2, 0, 1],
          [0, 1, 1], [2, 1, 1], [3, 1, 1]
        )
      ).toBe(true)
    })

    it('should hold for lines along the axes', () => {
      // x-axis: (1,0), (2,0), (3,0)
      // y-axis: (0,1), (0,2), (0,3)
      expect(
        pappusTheorem(
          [1, 0, 1], [2, 0, 1], [3, 0, 1],
          [0, 1, 1], [0, 2, 1], [0, 3, 1]
        )
      ).toBe(true)
    })

    it('should hold for generic configuration', () => {
      // Line through (0,0)-(1,1): a1=(0,0), a2=(2,2), a3=(3,3)
      // Line through (0,1)-(1,0): b1=(0,1), b2=(1,0), b3=(2,-1)
      expect(
        pappusTheorem(
          [0, 0, 1], [2, 2, 1], [3, 3, 1],
          [0, 1, 1], [1, 0, 1], [2, -1, 1]
        )
      ).toBe(true)
    })
  })

  // --- Desargues' Theorem ---

  describe('Desargues\' Theorem', () => {
    it('should hold for centrally perspective triangles', () => {
      // Triangle 1: (0,0), (1,0), (0,1)
      // Triangle 2: (0,0), (2,0), (0,2) — scaled from origin
      expect(
        desarguesTheorem(
          [0, 0, 1], [1, 0, 1], [0, 1, 1],
          [0, 0, 1], [2, 0, 1], [0, 2, 1]
        )
      ).toBe(true)
    })

    it('should hold for translated triangles (parallel perspective)', () => {
      // Triangle 1: (0,0), (2,0), (0,2)
      // Triangle 2: (1,1), (3,1), (1,3) — translated by (1,1)
      expect(
        desarguesTheorem(
          [0, 0, 1], [2, 0, 1], [0, 2, 1],
          [1, 1, 1], [3, 1, 1], [1, 3, 1]
        )
      ).toBe(true)
    })

    it('should hold for perspective from a point', () => {
      // Center of perspective: (1, 1)
      // Triangle 1: (1,0), (0,1), (2,1)
      // Triangle 2: (1,-1), (-1,1), (3,1)
      expect(
        desarguesTheorem(
          [1, 0, 1], [0, 1, 1], [2, 1, 1],
          [1, -1, 1], [-1, 1, 1], [3, 1, 1]
        )
      ).toBe(true)
    })
  })

  // --- Theorem Runner ---

  it('should pass all projective geometry theorem tests', () => {
    const results = runProjectiveGeometryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
