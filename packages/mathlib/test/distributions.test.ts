/**
 * Tests for Distribution Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createDistributionEnv,
  bumpFunction,
  normalizedBump,
  integrateTestFunction,
  diracDelta,
  regularDistribution,
  isWeakDerivative,
  sobolevNorm,
  isInH1,
  poincareInequality,
  plancherelTheorem,
  convolutionWithTestFunction,
  fourierTransform,
  runDistributionTheorems
} from '../src/Analysis/Distributions'

describe('Distribution Theory', () => {
  it('should create environment', () => {
    const env = createDistributionEnv()
    expect(env.has('Distribution')).toBe(true)
    expect(env.has('TestFunction')).toBe(true)
    expect(env.has('SobolevSpace')).toBe(true)
  })

  it('should create bump function with compact support', () => {
    const bump = bumpFunction(0, 1)
    expect(bump.phi(0)).toBeGreaterThan(0)
    expect(bump.phi(1.1)).toBe(0)
    expect(bump.phi(-1.1)).toBe(0)
    expect(bump.support).toEqual([-1, 1])
  })

  it('should normalize bump function', () => {
    const nb = normalizedBump(0, 1)
    const integral = integrateTestFunction(nb)
    expect(integral).toBeCloseTo(1, 2)
  })

  it('should evaluate Dirac delta', () => {
    const delta = diracDelta(0)
    const bump = bumpFunction(0, 1)
    expect(delta(bump)).toBe(bump.phi(0))
  })

  it('should create regular distribution', () => {
    const dist = regularDistribution((x: number) => 1)
    const bump = bumpFunction(0, 1)
    const val = dist(bump)
    expect(val).toBeGreaterThan(0)
  })

  it('should verify weak derivative', () => {
    // Weak derivative of x^2 is 2x
    const bump = bumpFunction(0.5, 0.3)
    expect(isWeakDerivative(
      (x: number) => x * x,
      (x: number) => 2 * x,
      bump
    )).toBe(true)
  })

  it('should compute Sobolev norm', () => {
    const norm = sobolevNorm(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      2, 0, Math.PI
    )
    expect(norm).toBeGreaterThan(0)
    expect(isFinite(norm)).toBe(true)
  })

  it('should check H^1 membership', () => {
    expect(isInH1(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      0, Math.PI
    )).toBe(true)
  })

  it('should verify Poincare inequality', () => {
    expect(poincareInequality(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      0, Math.PI
    )).toBe(true)
  })

  it('should compute Fourier transform', () => {
    const ft = fourierTransform(
      (x: number) => Math.exp(-x * x),
      0, -3, 3
    )
    expect(ft.re).toBeGreaterThan(0)
  })

  it('should verify Plancherel theorem', () => {
    expect(plancherelTheorem(
      (x: number) => Math.exp(-x * x),
      -5, 5
    )).toBe(true)
  })

  it('should compute convolution', () => {
    const nb = normalizedBump(0, 0.5)
    const result = convolutionWithTestFunction(
      (x: number) => x,
      nb, 0.5
    )
    expect(isFinite(result)).toBe(true)
  })

  it('should pass all distribution theorem tests', () => {
    const results = runDistributionTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
