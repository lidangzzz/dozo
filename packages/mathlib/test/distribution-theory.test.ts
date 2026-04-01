/**
 * Tests for Distribution Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDistributionTheoryEnv,
  TestFunction,
  createTestFunction,
  evalTestFunction,
  addTestFunctions,
  scaleTestFunction,
  multiplyTestFunctions,
  derivativeTestFunction,
  integrateTestFunction,
  l2InnerProduct,
  createBumpFunction,
  Distribution,
  regularDistribution,
  diracDelta,
  derivativeDistribution,
  derivativeDiracDelta,
  addDistributions,
  scaleDistribution,
  convolveDistributionWithTestFunction,
  isRegularDistribution,
  TemperedDistribution,
  temperedRegularDistribution,
  fourierTransform,
  heavisideDistribution,
  signDistribution,
  principalValueDistribution,
  sobolevNorm,
  runDistributionTheoryTheorems
} from '../src/Analysis/DistributionTheory'

describe('Distribution Theory', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createDistributionTheoryEnv()
      expect(env.has('Distribution')).toBe(true)
      expect(env.has('TestFunction')).toBe(true)
      expect(env.has('SchwartzSpace')).toBe(true)
      expect(env.has('TemperedDistribution')).toBe(true)
    })
  })

  describe('Test Functions', () => {
    it('should create a test function', () => {
      const phi = createTestFunction(x => x * x, -1, 1, 50)
      expect(phi.samples.length).toBe(50)
      expect(phi.support).toEqual([-1, 1])
    })

    it('should evaluate test function', () => {
      const phi = createTestFunction(x => x * x, -1, 1, 100)
      expect(Math.abs(evalTestFunction(phi, 0))).toBeLessThan(0.05)
      expect(Math.abs(evalTestFunction(phi, 1) - 1)).toBeLessThan(0.05)
    })

    it('should be zero outside support', () => {
      const phi = createTestFunction(x => 1, 0, 1, 50)
      expect(evalTestFunction(phi, -1)).toBe(0)
      expect(evalTestFunction(phi, 2)).toBe(0)
    })

    it('should add test functions', () => {
      const a = createTestFunction(x => x, 0, 1, 50)
      const b = createTestFunction(x => 1, 0, 1, 50)
      const sum = addTestFunctions(a, b)
      const val = evalTestFunction(sum, 0.5)
      expect(Math.abs(val - 1.5)).toBeLessThan(0.1)
    })

    it('should scale test functions', () => {
      const phi = createTestFunction(x => 1, 0, 1, 50)
      const scaled = scaleTestFunction(phi, 3)
      expect(scaled.samples[25]).toBeCloseTo(3, 1)
    })

    it('should multiply test functions', () => {
      const a = createTestFunction(x => x, 0, 2, 100)
      const b = createTestFunction(x => 2, 0, 2, 100)
      const prod = multiplyTestFunctions(a, b)
      const val = evalTestFunction(prod, 1)
      expect(Math.abs(val - 2)).toBeLessThan(0.1)
    })

    it('should compute numerical derivative', () => {
      const phi = createTestFunction(x => x * x, -2, 2, 100)
      const dphi = derivativeTestFunction(phi)
      // d/dx(x²) = 2x, at x=1 should be ~2
      const val = evalTestFunction(dphi, 1)
      expect(Math.abs(val - 2)).toBeLessThan(0.3)
    })

    it('should integrate test function', () => {
      const phi = createTestFunction(x => 1, 0, 1, 100)
      const integral = integrateTestFunction(phi)
      expect(Math.abs(integral - 1)).toBeLessThan(0.01)
    })

    it('should integrate x² on [0,1]', () => {
      const phi = createTestFunction(x => x * x, 0, 1, 100)
      const integral = integrateTestFunction(phi)
      expect(Math.abs(integral - 1 / 3)).toBeLessThan(0.01)
    })
  })

  describe('Bump Functions', () => {
    it('should create bump function', () => {
      const bump = createBumpFunction(0, 1, 100)
      expect(bump.support).toEqual([-1, 1])
      expect(bump.samples.some(s => s > 0)).toBe(true)
    })

    it('should be positive in interior', () => {
      const bump = createBumpFunction(0, 1, 100)
      const mid = evalTestFunction(bump, 0)
      expect(mid).toBeGreaterThan(0)
    })
  })

  describe('Distributions', () => {
    it('should create regular distribution', () => {
      const T = regularDistribution(x => 1, 'const')
      const phi = createTestFunction(x => 1, 0, 1, 100)
      const result = T.apply(phi)
      expect(Math.abs(result - 1)).toBeLessThan(0.05)
    })

    it('should create Dirac delta', () => {
      const delta = diracDelta(0)
      const phi = createTestFunction(x => Math.exp(-x * x), -3, 3, 1000)
      const result = delta.apply(phi)
      expect(Math.abs(result - 1)).toBeLessThan(0.05)
    })

    it('should create shifted Dirac delta', () => {
      const delta = diracDelta(1)
      const phi = createTestFunction(x => Math.exp(-(x - 1) * (x - 1)), -2, 4, 1000)
      const result = delta.apply(phi)
      expect(Math.abs(result - 1)).toBeLessThan(0.05)
    })

    it('should add distributions', () => {
      const T1 = regularDistribution(x => 1, '1')
      const T2 = regularDistribution(x => x, 'x')
      const sum = addDistributions(T1, T2)
      const phi = createTestFunction(x => 1, 0, 1, 100)
      const r = sum.apply(phi)
      expect(Math.abs(r - 1.5)).toBeLessThan(0.1)
    })

    it('should scale distributions', () => {
      const T = regularDistribution(x => 1, '1')
      const scaled = scaleDistribution(T, 5)
      const phi = createTestFunction(x => 1, 0, 1, 100)
      const r = scaled.apply(phi)
      expect(Math.abs(r - 5)).toBeLessThan(0.1)
    })

    it('should compute distribution derivative', () => {
      const T = regularDistribution(x => x * x, 'x²')
      const DT = derivativeDistribution(T)
      const phi = createTestFunction(x => Math.exp(-x * x), -3, 3, 200)
      const result = DT.apply(phi)
      expect(Number.isFinite(result)).toBe(true)
    })
  })

  describe('Special Distributions', () => {
    it('should create Heaviside distribution', () => {
      const H = heavisideDistribution()
      const phi = createTestFunction(x => 1, -1, 1, 100)
      const result = H.apply(phi)
      expect(Math.abs(result - 1)).toBeLessThan(0.05)
    })

    it('should create sign distribution', () => {
      const sgn = signDistribution()
      const phi = createTestFunction(x => x, -1, 1, 100)
      const result = sgn.apply(phi)
      expect(Number.isFinite(result)).toBe(true)
    })

    it('should create principal value', () => {
      const pv = principalValueDistribution()
      const phi = createTestFunction(x => x * Math.exp(-x * x), -3, 3, 200)
      const result = pv.apply(phi)
      expect(Number.isFinite(result)).toBe(true)
    })
  })

  describe('Tempered Distributions', () => {
    it('should create tempered distribution', () => {
      const T = temperedRegularDistribution(x => 1)
      expect(T.isTempered).toBe(true)
    })

    it('should apply as regular distribution', () => {
      const T = temperedRegularDistribution(x => 2)
      const phi = createTestFunction(x => 1, 0, 1, 100)
      const result = T.apply(phi)
      expect(Math.abs(result - 2)).toBeLessThan(0.1)
    })
  })

  describe('L² Inner Product', () => {
    it('should compute L² inner product', () => {
      const phi = createTestFunction(x => 1, 0, 1, 100)
      const ip = l2InnerProduct(phi, phi)
      expect(Math.abs(ip - 1)).toBeLessThan(0.05)
    })
  })

  describe('Sobolev Norm', () => {
    it('should compute H¹ norm', () => {
      const phi = createTestFunction(x => Math.exp(-x * x), -3, 3, 100)
      const norm = sobolevNorm(phi, 1)
      expect(norm).toBeGreaterThan(0)
      expect(Number.isFinite(norm)).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runDistributionTheoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
