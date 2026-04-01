/**
 * Tests for Large Deviations Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLargeDeviationsEnv,
  cumulantGeneratingFunction,
  cramerRateFunction,
  computeMean,
  computeVariance,
  klDivergence,
  sanovRateFunction,
  bernoulliRateFunction,
  binomialProbability,
  verifyLDP,
  chernoffUpperTail,
  chernoffLowerTail,
  chernoffTwoSided,
  chernoffKlBound,
  verifyChernoffUpperTail,
  gaussianRateFunction,
  schilderRateFunction,
  gaussianTailBound,
  runLargeDeviationsTheorems
} from '../src/Probability/LargeDeviations'

describe('Large Deviations Theory', () => {
  it('should create environment', () => {
    const env = createLargeDeviationsEnv()
    expect(env.has('LargeDeviationPrinciple')).toBe(true)
    expect(env.has('RateFunction')).toBe(true)
    expect(env.has('ChernoffBound')).toBe(true)
  })

  it('should compute cumulant generating function', () => {
    // For fair coin: M(t) = 0.5*e^0 + 0.5*e^t = 0.5*(1 + e^t)
    const cgf = cumulantGeneratingFunction([0, 1], [0.5, 0.5], 0)
    expect(cgf).toBeCloseTo(0) // log(1) = 0 at t=0
    const cgf1 = cumulantGeneratingFunction([0, 1], [0.5, 0.5], 1)
    expect(cgf1).toBeCloseTo(Math.log(0.5 * (1 + Math.E)))
  })

  it('should compute Cramer rate function', () => {
    const coinValues = [0, 1]
    const coinProbs = [0.5, 0.5]
    // At the mean, rate function should be 0
    const rateAtMean = cramerRateFunction(coinValues, coinProbs, 0.5)
    expect(rateAtMean).toBeCloseTo(0, 1)
    // Away from mean, rate should be positive
    const rateAway = cramerRateFunction(coinValues, coinProbs, 0.8)
    expect(rateAway).toBeGreaterThan(0)
  })

  it('should compute mean and variance', () => {
    expect(computeMean([0, 1], [0.5, 0.5])).toBeCloseTo(0.5)
    expect(computeVariance([0, 1], [0.5, 0.5])).toBeCloseTo(0.25)
    expect(computeMean([1, 2, 3], [1 / 3, 1 / 3, 1 / 3])).toBeCloseTo(2)
  })

  it('should compute KL divergence', () => {
    // KL(P || P) = 0
    expect(klDivergence([0.5, 0.5], [0.5, 0.5])).toBeCloseTo(0)
    // KL(P || Q) > 0 for P != Q
    expect(klDivergence([0.3, 0.7], [0.5, 0.5])).toBeGreaterThan(0)
    // Gibbs inequality: KL >= 0
    expect(klDivergence([0.1, 0.9], [0.8, 0.2])).toBeGreaterThan(0)
  })

  it('should compute Sanov rate function', () => {
    const rate = sanovRateFunction([0.6, 0.4], [0.5, 0.5])
    expect(rate).toBeGreaterThan(0)
    // Same distribution should give rate 0
    const rateSame = sanovRateFunction([0.5, 0.5], [0.5, 0.5])
    expect(rateSame).toBeCloseTo(0)
  })

  it('should compute Bernoulli rate function', () => {
    // At the mean, rate is 0
    expect(bernoulliRateFunction(0.5, 0.5)).toBeCloseTo(0)
    // Away from mean, rate is positive
    expect(bernoulliRateFunction(0.8, 0.5)).toBeGreaterThan(0)
    // Symmetry for fair coin
    expect(bernoulliRateFunction(0.3, 0.5)).toBeCloseTo(bernoulliRateFunction(0.7, 0.5))
  })

  it('should compute binomial probability', () => {
    // P(exactly 5 heads in 10 fair flips) = C(10,5) * 0.5^10
    const prob = binomialProbability(10, 5, 0.5)
    expect(prob).toBeCloseTo(252 * Math.pow(0.5, 10), 5)
    // P(exactly 0 heads) = 0.5^n
    expect(binomialProbability(5, 0, 0.5)).toBeCloseTo(Math.pow(0.5, 5))
  })

  it('should verify large deviation principle', () => {
    // For large n, the LDP approximation should be reasonable
    const ldp = verifyLDP(100, 0.7, 0.5)
    expect(ldp.exact).toBeGreaterThan(0)
    expect(ldp.exact).toBeLessThan(1)
  })

  it('should compute Chernoff bounds', () => {
    // Hoeffding bound should decrease with n and eps
    expect(chernoffUpperTail(100, 0.5, 0.1)).toBeLessThan(chernoffUpperTail(50, 0.5, 0.1))
    expect(chernoffUpperTail(100, 0.5, 0.2)).toBeLessThan(chernoffUpperTail(100, 0.5, 0.1))
    expect(chernoffLowerTail(100, 0.5, 0.1)).toBeCloseTo(chernoffUpperTail(100, 0.5, 0.1))
    expect(chernoffTwoSided(100, 0.5, 0.1)).toBeCloseTo(2 * chernoffUpperTail(100, 0.5, 0.1))
  })

  it('should verify Chernoff bounds hold', () => {
    expect(verifyChernoffUpperTail(100, 0.5, 0.1)).toBe(true)
    expect(verifyChernoffUpperTail(50, 0.5, 0.15)).toBe(true)
  })

  it('should compute KL Chernoff bound', () => {
    const klBound = chernoffKlBound(100, 0.5, 0.1)
    expect(klBound).toBeGreaterThan(0)
    expect(klBound).toBeLessThan(1)
    // KL bound should be tighter than Hoeffding
    expect(klBound).toBeLessThanOrEqual(chernoffUpperTail(100, 0.5, 0.1) + 1e-10)
  })

  it('should compute Gaussian rate function', () => {
    expect(gaussianRateFunction(0, 1)).toBeCloseTo(0)
    expect(gaussianRateFunction(1, 1)).toBeCloseTo(0.5)
    expect(gaussianRateFunction(2, 1)).toBeCloseTo(2)
  })

  it('should compute Schilder rate function', () => {
    expect(schilderRateFunction(4, 1)).toBeCloseTo(2)
    expect(schilderRateFunction(2, 1)).toBeCloseTo(1)
  })

  it('should compute Gaussian tail bounds', () => {
    const gtb = gaussianTailBound(2, 1)
    expect(gtb.exact).toBeGreaterThan(0)
    expect(gtb.exact).toBeLessThan(0.1)
    expect(gtb.bound).toBeGreaterThan(0)
  })

  it('should pass all large deviations theorem tests', () => {
    const results = runLargeDeviationsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
