/**
 * Tests for Bayesian Inference
 */

import { describe, it, expect } from 'vitest'
import {
  createBayesianInferenceEnv,
  bayesTheorem,
  posteriorUpdate,
  betaPrior,
  conjugatePrior,
  maximumLikelihood,
  mapEstimate,
  credibleInterval,
  runBayesianInferenceTheorems,
} from '../src/Probability/BayesianInference'

describe('Bayesian Inference', () => {
  it('should create environment', () => {
    const env = createBayesianInferenceEnv()
    expect(env.has('BayesianInference')).toBe(true)
    expect(env.has('Prior')).toBe(true)
    expect(env.has('Posterior')).toBe(true)
  })

  // --- Bayes Theorem ---

  describe('bayesTheorem', () => {
    it('should compute posterior probability', () => {
      const post = bayesTheorem(0.01, 0.99, 0.05)
      expect(post).toBeGreaterThan(0)
      expect(post).toBeLessThan(0.5)
    })

    it('should return 0.5 for symmetric case', () => {
      const post = bayesTheorem(0.5, 0.8, 0.8)
      expect(post).toBeCloseTo(0.5, 10)
    })

    it('should return 1 for certain evidence', () => {
      const post = bayesTheorem(0.5, 1.0, 0.0)
      expect(post).toBeCloseTo(1, 10)
    })

    it('should return prior when likelihoods are equal', () => {
      const post = bayesTheorem(0.3, 0.5, 0.5)
      expect(post).toBeCloseTo(0.3, 10)
    })
  })

  // --- Posterior Update ---

  describe('posteriorUpdate', () => {
    it('should compute posterior from prior, likelihood, evidence', () => {
      const post = posteriorUpdate(0.5, 0.8, 0.5)
      expect(post).toBeCloseTo(0.8, 10)
    })

    it('should return prior when likelihood equals evidence', () => {
      const post = posteriorUpdate(0.3, 0.5, 0.5)
      expect(post).toBeCloseTo(0.3, 10)
    })

    it('should handle zero evidence', () => {
      expect(posteriorUpdate(0.5, 0.8, 0)).toBe(0)
    })
  })

  // --- Beta Prior ---

  describe('betaPrior', () => {
    it('should return 1 for uniform Beta(1,1)', () => {
      expect(betaPrior(1, 1, 0.5)).toBeCloseTo(1, 8)
      expect(betaPrior(1, 1, 0.3)).toBeCloseTo(1, 8)
    })

    it('should return 0 at boundaries for a,b > 1', () => {
      expect(betaPrior(2, 3, 0)).toBe(0)
      expect(betaPrior(2, 3, 1)).toBe(0)
    })

    it('should peak near mode for Beta(3,5)', () => {
      const mode = 1 / 3
      const pdfAtMode = betaPrior(3, 5, mode)
      const pdfAtQuarter = betaPrior(3, 5, 0.25)
      expect(pdfAtMode).toBeGreaterThan(pdfAtQuarter)
    })
  })

  // --- Conjugate Prior ---

  describe('conjugatePrior', () => {
    it('should update Beta(1,1) with 3 successes and 7 failures', () => {
      const post = conjugatePrior(1, 1, 3, 7)
      expect(post).toEqual({ alpha: 4, beta: 8 })
    })

    it('should update Beta(2,3) with 10 successes and 20 failures', () => {
      const post = conjugatePrior(2, 3, 10, 20)
      expect(post).toEqual({ alpha: 12, beta: 23 })
    })

    it('should preserve conjugacy structure', () => {
      const post = conjugatePrior(5, 5, 0, 0)
      expect(post).toEqual({ alpha: 5, beta: 5 })
    })
  })

  // --- Maximum Likelihood ---

  describe('maximumLikelihood', () => {
    it('should estimate coin bias from Bernoulli data', () => {
      const data = [1, 1, 1, 0, 1, 1, 0, 1]
      const mle = maximumLikelihood(data, (x, theta) =>
        x === 1 ? theta : 1 - theta
      )
      expect(Math.abs(mle - 0.75)).toBeLessThan(0.02)
    })

    it('should estimate all-heads as theta=1', () => {
      const data = [1, 1, 1, 1]
      const mle = maximumLikelihood(data, (x, theta) =>
        x === 1 ? theta : 1 - theta
      )
      expect(Math.abs(mle - 1)).toBeLessThan(0.02)
    })
  })

  // --- MAP Estimate ---

  describe('mapEstimate', () => {
    it('should match MLE for uniform prior', () => {
      const data = [1, 0, 1, 1]
      const map = mapEstimate(
        data,
        () => 1,
        (d, theta) => d.reduce((p, x) => p * (x === 1 ? theta : 1 - theta), 1)
      )
      expect(Math.abs(map - 0.75)).toBeLessThan(0.03)
    })

    it('should be pulled toward prior with strong prior', () => {
      const data = [1, 1, 1]
      const map = mapEstimate(
        data,
        (theta) => betaPrior(2, 8, theta),
        (d, theta) => d.reduce((p, x) => p * (x === 1 ? theta : 1 - theta), 1)
      )
      expect(map).toBeLessThan(1.0)
    })
  })

  // --- Credible Interval ---

  describe('credibleInterval', () => {
    it('should produce valid interval with lower < upper', () => {
      const posterior = Array.from({ length: 100 }, (_, i) => {
        const x = (i + 0.5) / 100
        return betaPrior(4, 4, x)
      })
      const ci = credibleInterval(posterior, 0.05)
      expect(ci.lower).toBeLessThan(ci.upper)
    })

    it('should contain the peak', () => {
      const posterior = Array.from({ length: 100 }, (_, i) => {
        const x = (i + 0.5) / 100
        return betaPrior(4, 4, x)
      })
      const ci = credibleInterval(posterior, 0.05)
      expect(ci.lower).toBeLessThan(50)
      expect(ci.upper).toBeGreaterThan(50)
    })
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runBayesianInferenceTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
