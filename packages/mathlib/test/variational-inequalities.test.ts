/**
 * Tests for Variational Inequalities: obstacle problems, free boundary problems,
 * American options pricing.
 */

import { describe, it, expect } from 'vitest'
import {
  createVariationalInequalitiesEnv,
  solveObstacleProblem,
  solveVariationalInequality,
  americanPutOption,
  americanCallOption,
  detectFreeBoundary,
  verifyComplementarity,
  runVariationalInequalitiesTheorems,
} from '../src/Analysis/VariationalInequalities'

describe('Variational Inequalities', () => {
  it('should create environment', () => {
    const env = createVariationalInequalitiesEnv()
    expect(env.has('VariationalInequality')).toBe(true)
    expect(env.has('ObstacleProblem')).toBe(true)
    expect(env.has('FreeBoundary')).toBe(true)
  })

  // --- Obstacle Problem ---
  describe('Obstacle Problem', () => {
    it('should solve zero obstacle with zero boundaries', () => {
      const xGrid = Array.from({ length: 21 }, (_, i) => i * 0.1)
      const result = solveObstacleProblem(
        (_x) => 0,
        xGrid,
        0,
        0,
        5000,
        1e-10
      )
      const maxVal = Math.max(...result.solution)
      expect(maxVal).toBeLessThan(1e-6)
      expect(result.converged).toBe(true)
    })

    it('should solve parabolic obstacle problem', () => {
      const xGrid = Array.from({ length: 51 }, (_, i) => i * 0.04)
      const obs = (x: number) => 1 - (x - 1) * (x - 1)
      const result = solveObstacleProblem(
        obs,
        xGrid,
        0,
        0,
        5000,
        1e-10
      )
      expect(result.converged).toBe(true)
      // Solution should be >= obstacle
      const allAbove = result.solution.every((v, i) => v >= obs(xGrid[i]) - 1e-4)
      expect(allAbove).toBe(true)
    })

    it('should produce a contact set', () => {
      const xGrid = Array.from({ length: 51 }, (_, i) => i * 0.04)
      const result = solveObstacleProblem(
        (x) => 1 - (x - 1) * (x - 1),
        xGrid,
        0,
        0,
        5000,
        1e-10
      )
      const hasContact = result.contactSet.some(c => c)
      expect(hasContact).toBe(true)
    })
  })

  // --- Variational Inequality Solver ---
  describe('Variational Inequality Solver', () => {
    it('should solve box-constrained VI', () => {
      const result = solveVariationalInequality(
        (u) => u.map((v, i) => v - (i + 1)),
        new Array(5).fill(0),
        new Array(5).fill(10),
        [2, 3, 4, 5, 6],
        5000,
        0.1,
        1e-8
      )
      expect(result.converged).toBe(true)
    })

    it('should project solution onto feasible set', () => {
      const result = solveVariationalInequality(
        (u) => u.map(() => 1), // constant positive gradient -> pushes toward lower bound
        new Array(3).fill(2),  // lower bound = 2
        new Array(3).fill(5),  // upper bound = 5
        [4, 4, 4],
        2000,
        0.1,
        1e-8
      )
      // All values should be within bounds
      result.solution.forEach(v => {
        expect(v).toBeGreaterThanOrEqual(2 - 1e-4)
        expect(v).toBeLessThanOrEqual(5 + 1e-4)
      })
    })
  })

  // --- American Options ---
  describe('American Options Pricing', () => {
    it('should price American put option with positive price', () => {
      const ap = americanPutOption(100, 100, 1, 0.05, 0.2, 50)
      expect(ap.price).toBeGreaterThan(0)
      expect(ap.price).toBeLessThan(50)
    })

    it('should have higher price with higher volatility', () => {
      const ap1 = americanPutOption(100, 100, 1, 0.05, 0.1, 50)
      const ap2 = americanPutOption(100, 100, 1, 0.05, 0.3, 50)
      expect(ap2.price).toBeGreaterThan(ap1.price)
    })

    it('should have higher price for deeper ITM', () => {
      const apOTM = americanPutOption(100, 80, 1, 0.05, 0.2, 50)
      const apITM = americanPutOption(100, 120, 1, 0.05, 0.2, 50)
      expect(apITM.price).toBeGreaterThan(apOTM.price)
    })

    it('should produce exercise boundary', () => {
      const ap = americanPutOption(100, 100, 1, 0.05, 0.2, 50)
      expect(ap.exerciseBoundary.length).toBeGreaterThan(0)
    })

    it('should price American call with near-zero early exercise premium', () => {
      const ac = americanCallOption(100, 100, 1, 0.05, 0.2, 100)
      expect(ac.price).toBeGreaterThan(0)
      expect(Math.abs(ac.earlyExercisePremium)).toBeLessThan(0.5)
    })
  })

  // --- Free Boundary Detection ---
  describe('Free Boundary Detection', () => {
    it('should detect free boundary', () => {
      const xGrid = Array.from({ length: 21 }, (_, i) => i * 0.5)
      const solution = xGrid.map(x => Math.max(x, 5))
      const obstacle = xGrid.map(_ => 5)
      const fb = detectFreeBoundary(solution, obstacle, xGrid)
      const hasBoundary = fb.freeBoundaryPoints.some(x => Math.abs(x - 5) <= 1.0)
      expect(hasBoundary).toBe(true)
    })

    it('should identify contact points', () => {
      const xGrid = Array.from({ length: 21 }, (_, i) => i * 0.5)
      const solution = xGrid.map(x => Math.max(x, 5))
      const obstacle = xGrid.map(_ => 5)
      const fb = detectFreeBoundary(solution, obstacle, xGrid)
      expect(fb.contactPoints.length).toBeGreaterThan(0)
    })
  })

  // --- Complementarity ---
  describe('Complementarity Check', () => {
    it('should verify complementarity for obstacle solution', () => {
      const xGrid = Array.from({ length: 51 }, (_, i) => i * 0.04)
      const obs = solveObstacleProblem(
        (x) => 1 - (x - 1) * (x - 1),
        xGrid,
        0, 0,
        5000, 1e-10
      )
      const obstacle = xGrid.map(x => 1 - (x - 1) ** 2)
      const comp = verifyComplementarity(obs.solution, obstacle, xGrid, 0.01)
      expect(comp).toBe(true)
    })
  })

  // --- Theorem Tests ---
  it('should pass all variational inequalities theorem tests', () => {
    const results = runVariationalInequalitiesTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
