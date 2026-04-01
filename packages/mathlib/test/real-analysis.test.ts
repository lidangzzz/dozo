/**
 * Tests for Real Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createRealAnalysisEnv,
  sequenceConverges,
  isCauchy,
  generateSequence,
  partialSums,
  ratioTest,
  rootTest,
  isContinuousAt,
  isContinuousOn,
  intermediateValueTheorem,
  numericalDerivative,
  isDifferentiableAt,
  taylorApprox,
  numericalSecondDerivative,
  meanValueTheorem,
  rollesTheorem,
  isUniformlyContinuous,
  runRealAnalysisTheorems,
} from '../src/Analysis/RealAnalysis'

describe('Real Analysis', () => {
  it('should create environment with axioms', () => {
    const env = createRealAnalysisEnv()
    expect(env.has('RealSequence')).toBe(true)
    expect(env.has('Continuous')).toBe(true)
    expect(env.has('Differentiable')).toBe(true)
  })

  // --- Sequences ---
  describe('Sequences', () => {
    it('should detect convergence of 1/n', () => {
      const seq = generateSequence(n => 1 / (n + 1), 100)
      const { converges, limit } = sequenceConverges(seq, 1e-3)
      expect(converges).toBe(true)
      expect(limit).toBeCloseTo(0, 1)
    })

    it('should detect convergence of geometric sequence', () => {
      const seq = generateSequence(n => Math.pow(0.5, n), 60)
      const { converges, limit } = sequenceConverges(seq, 1e-4)
      expect(converges).toBe(true)
      expect(limit).toBeCloseTo(0, 2)
    })

    it('should detect divergence of n^2', () => {
      const seq = generateSequence(n => n * n, 100)
      const { converges } = sequenceConverges(seq, 100)
      expect(converges).toBe(false)
    })

    it('should identify Cauchy sequences', () => {
      const cauchy = generateSequence(n => 1 / (n + 1), 100)
      expect(isCauchy(cauchy, 0.01)).toBe(true)
    })

    it('should identify non-Cauchy sequences', () => {
      const nonCauchy = generateSequence(n => (n % 2 === 0 ? 1 : -1), 100)
      expect(isCauchy(nonCauchy, 0.5)).toBe(false)
    })
  })

  // --- Series ---
  describe('Series', () => {
    it('should compute partial sums correctly', () => {
      const terms = [1, 2, 3, 4, 5]
      const sums = partialSums(terms)
      expect(sums).toEqual([1, 3, 6, 10, 15])
    })

    it('should verify ratio test for convergent geometric series', () => {
      const terms = generateSequence(n => Math.pow(0.5, n), 50)
      const { converges, ratio } = ratioTest(terms)
      expect(converges).toBe(true)
      expect(ratio).toBeLessThan(1)
    })

    it('should verify harmonic series diverges via partial sums', () => {
      const terms = generateSequence(n => 1 / (n + 1), 100)
      const sums = partialSums(terms)
      const lastSum = sums[sums.length - 1]
      // H_100 > ln(100) ≈ 4.6
      expect(lastSum).toBeGreaterThan(Math.log(100))
    })
  })

  // --- Continuity ---
  describe('Continuity', () => {
    it('should verify x^2 is continuous at x=2', () => {
      expect(isContinuousAt(x => x * x, 2, 0.01)).toBe(true)
    })

    it('should verify sin(x) is continuous on [0, pi]', () => {
      expect(isContinuousOn(Math.sin, [0, Math.PI], 20, 0.01)).toBe(true)
    })

    it('should verify x^2 is continuous on [-5, 5]', () => {
      expect(isContinuousOn(x => x * x, [-5, 5], 20, 0.01)).toBe(true)
    })

    it('should find root via IVT for x^2 - 2 = 0', () => {
      const { holds, root } = intermediateValueTheorem(x => x * x - 2, 0, 2)
      expect(holds).toBe(true)
      expect(root).not.toBeNull()
      expect(Math.abs(root! - Math.SQRT2)).toBeLessThan(0.01)
    })

    it('should find root via IVT for sin(x) near pi', () => {
      const { holds, root } = intermediateValueTheorem(Math.sin, 3, 4)
      expect(holds).toBe(true)
      if (root !== null) {
        expect(Math.abs(root - Math.PI)).toBeLessThan(0.01)
      }
    })
  })

  // --- Differentiability ---
  describe('Differentiability', () => {
    it('should compute derivative of x^2 at x=3 as 6', () => {
      const d = numericalDerivative(x => x * x, 3)
      expect(d).toBeCloseTo(6, 4)
    })

    it('should compute derivative of sin(x) at x=0 as 1', () => {
      const d = numericalDerivative(Math.sin, 0)
      expect(d).toBeCloseTo(1, 4)
    })

    it('should compute derivative of e^x at x=0 as 1', () => {
      const d = numericalDerivative(Math.exp, 0)
      expect(d).toBeCloseTo(1, 4)
    })

    it('should verify x^3 is differentiable at x=2', () => {
      expect(isDifferentiableAt(x => x * x * x, 2)).toBe(true)
    })

    it('should compute second derivative of x^3 at x=2 as 12', () => {
      const d2 = numericalSecondDerivative(x => x * x * x, 2)
      expect(d2).toBeCloseTo(12, 1)
    })
  })

  // --- Mean Value Theorem ---
  describe('Mean Value Theorem', () => {
    it('should find c with f\'(c) = (f(b)-f(a))/(b-a) for x^2', () => {
      const { holds, c } = meanValueTheorem(x => x * x, 0, 1)
      expect(holds).toBe(true)
      expect(c).not.toBeNull()
      // f'(c) = 2c = 1, so c = 0.5
      expect(Math.abs(c! - 0.5)).toBeLessThan(0.05)
    })

    it('should satisfy Rolle\'s theorem for x(x-1) on [0,1]', () => {
      expect(rollesTheorem(x => x * (x - 1), 0, 1)).toBe(true)
    })
  })

  // --- Uniform Continuity ---
  describe('Uniform Continuity', () => {
    it('should verify sin(x) is uniformly continuous', () => {
      expect(isUniformlyContinuous(Math.sin, [0, 10])).toBe(true)
    })

    it('should verify x^2 is uniformly continuous on bounded interval', () => {
      expect(isUniformlyContinuous(x => x * x, [0, 1])).toBe(true)
    })
  })

  // --- Taylor Approximation ---
  describe('Taylor Approximation', () => {
    it('should approximate e^1 using Taylor polynomial', () => {
      const approx = taylorApprox(Math.exp, 0, 5, 1)
      expect(Math.abs(approx - Math.E)).toBeLessThan(0.1)
    })

    it('should approximate sin(1) using Taylor polynomial', () => {
      const approx = taylorApprox(Math.sin, 0, 7, 1)
      expect(Math.abs(approx - Math.sin(1))).toBeLessThan(0.01)
    })
  })

  // --- Theorem Tests ---
  it('should pass all real analysis theorem tests', () => {
    const results = runRealAnalysisTheorems()
    expect(results.length).toBeGreaterThanOrEqual(14)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
