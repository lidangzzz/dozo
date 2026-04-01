/**
 * Tests for Convex Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createConvexAnalysisEnv,
  isConvexSet,
  convexHull2D,
  pointInConvexPolygon,
  convexPolygonArea,
  isConvexFunction,
  isConcaveFunction,
  isStrictlyConvex,
  jensenInequality,
  numericalSubgradient,
  gradientDescent,
  projectedGradientDescent,
  supportingHyperplane,
  verifySupportingHyperplane,
  fenchelConjugate,
  fenchelYoungInequality,
  isStronglyConvex,
  runConvexAnalysisTheorems,
} from '../src/Analysis/ConvexAnalysis'

describe('Convex Analysis', () => {
  it('should create environment with axioms', () => {
    const env = createConvexAnalysisEnv()
    expect(env.has('ConvexSet')).toBe(true)
    expect(env.has('ConvexFunction')).toBe(true)
    expect(env.has('Subgradient')).toBe(true)
  })

  // --- Convex Sets ---
  describe('convex sets', () => {
    it('should detect unit disk as convex', () => {
      const pts: number[][] = [[0, 0], [0.5, 0], [0, 0.5], [-0.5, 0]]
      const inDisk = (p: number[]) => p[0] ** 2 + p[1] ** 2 <= 1
      expect(isConvexSet(pts, inDisk)).toBe(true)
    })

    it('should compute convex hull of triangle', () => {
      const hull = convexHull2D([[0, 0], [1, 0], [0, 1], [0.5, 0.5]])
      expect(hull.length).toBe(3)
    })

    it('should compute convex hull of square', () => {
      const hull = convexHull2D([[0, 0], [1, 0], [1, 1], [0, 1], [0.5, 0.5]])
      expect(hull.length).toBe(4)
    })

    it('should detect point inside convex polygon', () => {
      const square: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      expect(pointInConvexPolygon([0.5, 0.5], square)).toBe(true)
    })

    it('should detect point outside convex polygon', () => {
      const square: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      expect(pointInConvexPolygon([2, 2], square)).toBe(false)
    })

    it('should compute polygon area', () => {
      const square: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
      expect(convexPolygonArea(square)).toBeCloseTo(1, 10)
    })

    it('should compute triangle area', () => {
      const tri: [number, number][] = [[0, 0], [4, 0], [0, 3]]
      expect(convexPolygonArea(tri)).toBeCloseTo(6, 10)
    })
  })

  // --- Convex Functions ---
  describe('convex functions', () => {
    it('should verify x^2 is convex', () => {
      expect(isConvexFunction(x => x * x, [-10, 10])).toBe(true)
    })

    it('should verify e^x is convex', () => {
      expect(isConvexFunction(Math.exp, [-2, 2])).toBe(true)
    })

    it('should verify -log(x) is convex', () => {
      expect(isConvexFunction(x => -Math.log(x), [0.1, 10])).toBe(true)
    })

    it('should verify log(x) is concave', () => {
      expect(isConcaveFunction(Math.log, [0.1, 10])).toBe(true)
    })

    it('should verify x^2 is strictly convex', () => {
      expect(isStrictlyConvex(x => x * x, [-5, 5], 30)).toBe(true)
    })

    it('should verify |x| is NOT strictly convex', () => {
      expect(isStrictlyConvex(Math.abs, [-5, 5], 30)).toBe(false)
    })

    it('should verify |x| IS convex', () => {
      expect(isConvexFunction(Math.abs, [-5, 5])).toBe(true)
    })

    it('should verify linear function is both convex and concave', () => {
      const f = (x: number) => 3 * x + 2
      expect(isConvexFunction(f, [-10, 10])).toBe(true)
      expect(isConcaveFunction(f, [-10, 10])).toBe(true)
    })
  })

  // --- Jensen's Inequality ---
  describe("Jensen's inequality", () => {
    it('should hold for convex x^2', () => {
      expect(jensenInequality(x => x * x, [1, 3, 5], [1, 1, 1])).toBe(true)
    })

    it('should hold for concave sqrt', () => {
      expect(jensenInequality(Math.sqrt, [1, 4, 9], [1, 1, 1], false)).toBe(true)
    })

    it('should hold for convex e^x', () => {
      expect(jensenInequality(Math.exp, [-1, 0, 1], [1, 1, 1])).toBe(true)
    })
  })

  // --- Gradient Descent ---
  describe('gradient descent', () => {
    it('should minimize x^2', () => {
      const { x, converged } = gradientDescent(x => x * x, 5, 0.1, 100)
      expect(converged).toBe(true)
      expect(Math.abs(x)).toBeLessThan(0.01)
    })

    it('should minimize (x-3)^2 at x=3', () => {
      const { x, converged } = gradientDescent(x => (x - 3) ** 2, 0, 0.1, 200)
      expect(converged).toBe(true)
      expect(Math.abs(x - 3)).toBeLessThan(0.01)
    })

    it('should project onto feasible set', () => {
      const { x } = projectedGradientDescent(x => x * x, 5, 1, 3, 0.1, 100)
      expect(x).toBeCloseTo(1, 2)
    })
  })

  // --- Supporting Hyperplane ---
  describe('supporting hyperplane', () => {
    it('should verify supporting hyperplane for x^2', () => {
      expect(verifySupportingHyperplane(x => x * x, 2, [-5, 5])).toBe(true)
    })

    it('should compute correct subgradient for x^2', () => {
      const grad = numericalSubgradient(x => x * x, 3)
      expect(grad).toBeCloseTo(6, 4)
    })
  })

  // --- Fenchel Conjugate ---
  describe('Fenchel conjugate', () => {
    it('should satisfy Fenchel-Young inequality', () => {
      expect(fenchelYoungInequality(x => x * x, 3, 6)).toBe(true)
    })

    it('should compute conjugate of x^2/2', () => {
      const conj = fenchelConjugate(x => x * x / 2, 3)
      expect(Math.abs(conj - 4.5)).toBeLessThan(0.5)
    })
  })

  // --- Strong Convexity ---
  describe('strong convexity', () => {
    it('should verify x^2 is strongly convex with mu=1.5', () => {
      expect(isStronglyConvex(x => x * x, [-5, 5], 1.5)).toBe(true)
    })
  })

  // --- Theorems ---
  it('should pass all convex analysis theorem tests', () => {
    const results = runConvexAnalysisTheorems()
    expect(results.length).toBeGreaterThanOrEqual(14)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
