/**
 * Tests for Calculus of Variations
 */

import { describe, it, expect } from 'vitest'
import {
  createVariationalEnv,
  computeFunctional,
  eulerLagrangeResidual,
  satisfiesEulerLagrange,
  firstVariation,
  firstVariationVanishes,
  brachistochrone,
  brachistochroneTime,
  catenary,
  surfaceOfRevolutionArea,
  geodesicLength,
  isoperimetricRatio,
  runVariationalTheorems
} from '../src/Analysis/CalculusOfVariations'

describe('Calculus of Variations', () => {
  it('should create environment', () => {
    const env = createVariationalEnv()
    expect(env.has('Functional')).toBe(true)
    expect(env.has('Variation')).toBe(true)
    expect(env.has('EulerLagrange')).toBe(true)
  })

  it('should compute functional', () => {
    // L = y'^2, y = x => integral of 1 from 0 to 1 = 1
    const L = (_x: number, _y: number, yp: number) => yp * yp
    const val = computeFunctional(L, x => x, 0, 1)
    expect(val).toBeCloseTo(1, 2)
  })

  it('should compute Euler-Lagrange residual', () => {
    const L = (_x: number, _y: number, yp: number) => yp * yp
    const res = eulerLagrangeResidual(L, x => 2 * x + 1, 0.5)
    expect(Math.abs(res)).toBeLessThan(1.0)
  })

  it('should verify Euler-Lagrange for straight line', () => {
    const L = (_x: number, _y: number, yp: number) => yp * yp
    expect(satisfiesEulerLagrange(L, x => 2 * x + 1, 0, 1, 1.0)).toBe(true)
  })

  it('should verify first variation vanishes', () => {
    const L = (_x: number, _y: number, yp: number) => yp * yp
    expect(firstVariationVanishes(L, x => 2 * x + 1, 0, 1, 1.0)).toBe(true)
  })

  it('should compute brachistochrone curve', () => {
    const p = brachistochrone(0, 1)
    expect(p.x).toBeCloseTo(0, 5)
    expect(p.y).toBeCloseTo(0, 5)
  })

  it('should compute catenary', () => {
    const y = catenary(0, 1, 0)
    expect(y).toBeCloseTo(1, 5)
  })

  it('should compute isoperimetric ratio', () => {
    const circleRatio = isoperimetricRatio(Math.PI, 2 * Math.PI)
    expect(circleRatio).toBeCloseTo(1, 10)
  })

  it('should compute geodesic length', () => {
    const path = (t: number) => [t, 0, 0]
    const len = geodesicLength(path, 0, 1)
    expect(len).toBeCloseTo(1, 2)
  })

  it('should pass all variational theorem tests', () => {
    const results = runVariationalTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
