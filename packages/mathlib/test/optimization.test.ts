/**
 * Tests for Optimization
 */

import { describe, it, expect } from 'vitest'
import {
  createOptimizationEnv,
  gradient,
  hessian,
  isPositiveSemiDefinite,
  isConvexAt,
  gradientDescent,
  newtonsMethod,
  lagrangeMultipliers,
  jensensInequality,
  isMidpointConvex,
  runOptimizationTheorems
} from '../src/Analysis/Optimization'

describe('Optimization', () => {
  it('should create environment', () => {
    const env = createOptimizationEnv()
    expect(env.has('ConvexSet')).toBe(true)
    expect(env.has('ConvexFunction')).toBe(true)
    expect(env.has('Optimal')).toBe(true)
  })

  it('should compute gradient', () => {
    const grad = gradient((x: number[]) => x[0] * x[0], [3])
    expect(grad[0]).toBeCloseTo(6, 3)
  })

  it('should compute Hessian', () => {
    const H = hessian((x: number[]) => x[0] * x[0] + x[1] * x[1], [0, 0])
    expect(H[0][0]).toBeCloseTo(2, 3)
    expect(H[1][1]).toBeCloseTo(2, 3)
    expect(H[0][1]).toBeCloseTo(0, 3)
  })

  it('should check PSD', () => {
    expect(isPositiveSemiDefinite([[1, 0], [0, 1]])).toBe(true)
    expect(isPositiveSemiDefinite([[-1, 0], [0, -1]])).toBe(false)
    expect(isPositiveSemiDefinite([[2, 1], [1, 2]])).toBe(true)
  })

  it('should check convexity', () => {
    expect(isConvexAt((x: number[]) => x[0] * x[0], [1])).toBe(true)
    expect(isConvexAt((x: number[]) => Math.exp(x[0]), [1])).toBe(true)
  })

  it('should find minimum with gradient descent', () => {
    const result = gradientDescent(
      (x: number[]) => x[0] * x[0] + x[1] * x[1],
      [5, 3],
      0.1
    )
    expect(result.converged).toBe(true)
    expect(Math.abs(result.x[0])).toBeLessThan(0.01)
    expect(Math.abs(result.x[1])).toBeLessThan(0.01)
  })

  it('should find minimum with Newton\'s method', () => {
    const result = newtonsMethod(
      (x: number[]) => x[0] * x[0] + x[1] * x[1],
      [3, 4]
    )
    expect(result.converged).toBe(true)
    expect(Math.abs(result.x[0])).toBeLessThan(0.01)
    expect(Math.abs(result.x[1])).toBeLessThan(0.01)
  })

  it('should solve with Lagrange multipliers', () => {
    const result = lagrangeMultipliers(
      (x: number[]) => x[0] * x[0] + x[1] * x[1],
      [(x: number[]) => x[0] + x[1] - 1],
      [0.5, 0.5]
    )
    expect(result.converged).toBe(true)
    expect(Math.abs(result.x[0] - 0.5)).toBeLessThan(0.1)
    expect(Math.abs(result.x[1] - 0.5)).toBeLessThan(0.1)
  })

  it('should verify Jensen\'s inequality', () => {
    expect(jensensInequality(
      (x: number) => x * x,
      [1, 3, 5],
      [0.5, 0.3, 0.2]
    )).toBe(true)
  })

  it('should verify midpoint convexity', () => {
    expect(isMidpointConvex((x: number) => x * x, -2, 2)).toBe(true)
  })

  it('should pass all optimization theorem tests', () => {
    const results = runOptimizationTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
