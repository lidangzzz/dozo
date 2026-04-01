/**
 * Tests for Differential Privacy (inspired by Dwork-Roth framework)
 */

import { describe, it, expect } from 'vitest'
import {
  createDifferentialPrivacyEnv,
  laplaceSample,
  laplaceMechanism,
  laplacePDF,
  gaussianSample,
  gaussianMechanism,
  gaussianPDF,
  exponentialMechanism,
  exponentialMechanismProbabilities,
  sumQuerySensitivity,
  countQuerySensitivity,
  basicComposition,
  basicDeltaComposition,
  advancedComposition,
  verifyLaplaceDP,
  privacyLossLaplace,
  runDifferentialPrivacyTheorems,
} from '../src/Cryptography/DifferentialPrivacy'

describe('Differential Privacy', () => {
  it('should create environment', () => {
    const env = createDifferentialPrivacyEnv()
    expect(env.has('PrivacyMechanism')).toBe(true)
    expect(env.has('PrivacyBudget')).toBe(true)
    expect(env.has('Sensitivity')).toBe(true)
  })

  // Laplace Mechanism
  describe('Laplace Mechanism', () => {
    it('should sample from Laplace distribution', () => {
      const sample = laplaceSample(10, 1, 0.5)
      expect(sample).toBeCloseTo(10, 10)
    })

    it('should add Laplace noise scaled by sensitivity/epsilon', () => {
      const result = laplaceMechanism(42, 1, 1.0, 0.5)
      expect(result).toBeCloseTo(42, 10)
    })

    it('should have correct Laplace PDF at center', () => {
      const pdf = laplacePDF(5, 5, 2)
      expect(pdf).toBeCloseTo(1 / (2 * 2), 10)
    })

    it('should have symmetric Laplace distribution', () => {
      const p1 = laplacePDF(4, 5, 1)
      const p2 = laplacePDF(6, 5, 1)
      expect(p1).toBeCloseTo(p2, 10)
    })
  })

  // Gaussian Mechanism
  describe('Gaussian Mechanism', () => {
    it('should sample from Gaussian distribution', () => {
      const sample = gaussianSample(10, 1, 0.5, 0.25)
      expect(sample).toBeCloseTo(10, 10)
    })

    it('should add Gaussian noise', () => {
      const result = gaussianMechanism(10, 1, 1.0, 1e-5, 0.5, 0.5)
      expect(Number.isFinite(result)).toBe(true)
    })

    it('should have correct Gaussian PDF at center', () => {
      const pdf = gaussianPDF(0, 0, 1)
      expect(pdf).toBeCloseTo(1 / Math.sqrt(2 * Math.PI), 10)
    })
  })

  // Exponential Mechanism
  describe('Exponential Mechanism', () => {
    it('should select higher utility outputs more often', () => {
      const candidates = [1, 2, 3, 4, 5]
      const utility = (x: number) => x
      const probs = exponentialMechanismProbabilities(candidates, utility, 1, 1.0)
      expect(probs[4]).toBeGreaterThan(probs[0])
    })

    it('should have probabilities sum to 1', () => {
      const candidates = ['a', 'b', 'c']
      const utility = (_x: string) => 1
      const probs = exponentialMechanismProbabilities(candidates, utility, 1, 1.0)
      const sum = probs.reduce((a, b) => a + b, 0)
      expect(sum).toBeCloseTo(1, 10)
    })

    it('should return a valid candidate', () => {
      const candidates = [10, 20, 30]
      const utility = (x: number) => x
      const selected = exponentialMechanism(candidates, utility, 1, 1.0, 0.5)
      expect(candidates).toContain(selected)
    })
  })

  // Sensitivity Analysis
  describe('Sensitivity Analysis', () => {
    it('should compute count sensitivity as 1', () => {
      expect(countQuerySensitivity()).toBe(1)
    })

    it('should compute sum sensitivity correctly', () => {
      expect(sumQuerySensitivity(0, 100)).toBe(100)
    })

    it('should handle negative bounds', () => {
      expect(sumQuerySensitivity(-50, 50)).toBe(100)
    })
  })

  // Privacy Budget Composition
  describe('Privacy Budget Composition', () => {
    it('should compose epsilons linearly with basic composition', () => {
      const epsilons = [0.5, 0.5, 0.5]
      expect(basicComposition(epsilons)).toBeCloseTo(1.5, 10)
    })

    it('should compose deltas linearly', () => {
      const deltas = [1e-6, 1e-6]
      expect(basicDeltaComposition(deltas)).toBeCloseTo(2e-6, 15)
    })

    it('should have advanced composition tighter than basic', () => {
      const epsilon = 0.1
      const k = 100
      const basic = basicComposition(Array(k).fill(epsilon))
      const { totalEpsilon: advanced } = advancedComposition(epsilon, 1e-7, k, 1e-7)
      expect(advanced).toBeLessThan(basic)
    })
  })

  // Epsilon-Delta Guarantees
  describe('Epsilon-Delta Guarantees', () => {
    it('should verify Laplace DP ratio is bounded', () => {
      const result = verifyLaplaceDP(10, 11, 1, 1.0, 10.5)
      expect(result).toBe(true)
    })

    it('should compute bounded privacy loss', () => {
      const loss = privacyLossLaplace(10, 11, 1, 1.0, 10)
      expect(Math.abs(loss)).toBeLessThanOrEqual(1.0 + 1e-10)
    })
  })

  // Run all theorems
  it('should pass all differential privacy theorem tests', () => {
    const results = runDifferentialPrivacyTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
