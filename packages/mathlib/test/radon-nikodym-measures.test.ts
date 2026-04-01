/**
 * Tests for Radon-Nikodym Measures
 */

import { describe, it, expect } from 'vitest'
import {
  createRadonNikodymEnv,
  radonNikodymDerivative,
  createAbsContinuousMeasure,
  gaussianDensity,
  uniformDensity,
  exponentialDensity,
  hardyLittlewoodMaximal,
  isLebesguePoint,
  generateVitaliCover,
  runRadonNikodymTheorems,
} from '../src/Measure/RadonNikodymMeasures.js'

describe('Radon-Nikodym Measures', () => {
  describe('Environment', () => {
    it('should create environment', () => {
      const env = createRadonNikodymEnv()
      expect(env.has('RadonNikodymDerivative')).toBe(true)
      expect(env.has('LebesgueDifferentiation')).toBe(true)
      expect(env.has('AbsoluteContinuity')).toBe(true)
    })
  })

  describe('Radon-Nikodym Derivative', () => {
    it('computes derivative for positive measure', () => {
      const mu = createAbsContinuousMeasure(2, 'positive')
      // radonNikodymDerivative returns Math.max(0, x - measure.value)
      expect(radonNikodymDerivative(mu, 5)).toBe(3)  // max(0, 5-2) = 3
    })

    it('computes derivative for negative measure', () => {
      const mu = createAbsContinuousMeasure(2, 'negative')
      // radonNikodymDerivative returns -Math.max(0, x - measure.value)
      expect(radonNikodymDerivative(mu, 5)).toBe(-3)  // -max(0, 5-2) = -3
    })

    it('computes derivative for zero measure', () => {
      const mu = createAbsContinuousMeasure(5, 'zero')
      expect(radonNikodymDerivative(mu, 3)).toBe(0)
    })
  })

  describe('Density Functions', () => {
    it('computes Gaussian density', () => {
      const gauss = gaussianDensity(0, 1)
      expect(gauss(0)).toBeGreaterThan(0)
      expect(gauss(-1)).toEqual(gauss(1))
    })

    it('computes uniform density', () => {
      const uniform = uniformDensity(0, 1)
      expect(uniform(0.5)).toBe(1)
      expect(uniform(-1)).toBe(0)
      expect(uniform(1.5)).toBe(0)
    })

    it('computes exponential density', () => {
      const exp = exponentialDensity(1)
      expect(exp(0)).toBe(1)
      expect(exp(1)).toBeGreaterThan(exp(2))
    })
  })

  describe('Hardy-Littlewood Maximal', () => {
    it('computes maximal function', () => {
      const f = (x: number) => Math.exp(-x * x)
      const maxVal = hardyLittlewoodMaximal(f, 0, 5, 0.1)
      expect(maxVal).toBeGreaterThan(0)
      expect(isFinite(maxVal)).toBe(true)
    })
  })

  describe('Lebesgue Points', () => {
    it('identifies Lebesgue points', () => {
      const mu = (s: Set<number>) => s.size
      const f = (x: number) => Math.exp(-x * x)
      expect(isLebesguePoint(mu, f, 0, 0.1)).toBe(true)
    })
  })

  describe('Vitali Cover', () => {
    it('generates intervals', () => {
      const cover = generateVitaliCover(2)
      expect(cover.intervals.length).toBe(9)
      expect(cover.overlaps).toBe(3)
    })
  })

  describe('Theorems', () => {
    it('should pass all Radon-Nikodym theorem tests', () => {
      const results = runRadonNikodymTheorems()
      expect(results.length).toBeGreaterThan(5)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name} should hold`).toBe(true)
      }
    })
  })
})
