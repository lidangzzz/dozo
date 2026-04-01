/**
 * Tests for Probability Measure (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createProbabilityMeasureEnv,
  expectation,
  variance,
  standardDeviation,
  covariance,
  correlation,
  moment,
  momentGeneratingFunction,
  markovInequality,
  chebyshevInequality,
} from '../src/Measure/ProbabilityMeasure'

describe('Probability Measure', () => {
  it('should create environment with axioms', () => {
    const env = createProbabilityMeasureEnv()
    expect(env.has('ProbabilitySpace')).toBe(true)
    expect(env.has('RandomVariable')).toBe(true)
    expect(env.has('Distribution')).toBe(true)
  })

  // Shared test data
  const coinVals = [0, 1]
  const coinProbs = [0.5, 0.5]
  const dieVals = [1, 2, 3, 4, 5, 6]
  const dieProbs = [1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

  describe('Expectation', () => {
    it('should compute E[coin] = 0.5', () => {
      expect(expectation(coinVals, coinProbs)).toBeCloseTo(0.5, 10)
    })

    it('should compute E[die] = 3.5', () => {
      expect(expectation(dieVals, dieProbs)).toBeCloseTo(3.5, 10)
    })

    it('should compute E[constant] = constant', () => {
      expect(expectation([5, 5, 5], [1 / 3, 1 / 3, 1 / 3])).toBeCloseTo(5, 10)
    })

    it('should compute E with weighted probabilities', () => {
      // Biased coin: P(H)=0.7, P(T)=0.3
      expect(expectation([0, 1], [0.3, 0.7])).toBeCloseTo(0.7, 10)
    })
  })

  describe('Variance', () => {
    it('should compute Var[coin] = 0.25', () => {
      expect(variance(coinVals, coinProbs)).toBeCloseTo(0.25, 10)
    })

    it('should compute Var[die] = 35/12', () => {
      expect(variance(dieVals, dieProbs)).toBeCloseTo(35 / 12, 10)
    })

    it('should compute Var[constant] = 0', () => {
      expect(variance([5, 5, 5], [1 / 3, 1 / 3, 1 / 3])).toBeCloseTo(0, 10)
    })

    it('should satisfy Var = E[X^2] - E[X]^2', () => {
      const v = variance(dieVals, dieProbs)
      const eX = expectation(dieVals, dieProbs)
      const eX2 = moment(dieVals, dieProbs, 2)
      expect(v).toBeCloseTo(eX2 - eX * eX, 10)
    })
  })

  describe('Standard Deviation', () => {
    it('should compute SD[coin] = 0.5', () => {
      expect(standardDeviation(coinVals, coinProbs)).toBeCloseTo(0.5, 10)
    })

    it('should satisfy SD = sqrt(Var)', () => {
      const sd = standardDeviation(dieVals, dieProbs)
      const v = variance(dieVals, dieProbs)
      expect(sd).toBeCloseTo(Math.sqrt(v), 10)
    })
  })

  describe('Covariance', () => {
    it('should compute Cov(X,X) = Var(X)', () => {
      const cov = covariance(dieVals, dieVals, dieProbs)
      const v = variance(dieVals, dieProbs)
      expect(cov).toBeCloseTo(v, 10)
    })

    it('should compute covariance of positively correlated variables', () => {
      const x = [1, 2, 3]
      const y = [2, 4, 6]
      const p = [1 / 3, 1 / 3, 1 / 3]
      expect(covariance(x, y, p)).toBeGreaterThan(0)
    })

    it('should compute covariance of negatively correlated variables', () => {
      const x = [1, 2, 3]
      const y = [3, 2, 1]
      const p = [1 / 3, 1 / 3, 1 / 3]
      expect(covariance(x, y, p)).toBeLessThan(0)
    })
  })

  describe('Correlation', () => {
    it('should give rho=1 for perfectly positive correlation', () => {
      const x = [1, 2, 3]
      const y = [2, 4, 6]
      const p = [1 / 3, 1 / 3, 1 / 3]
      expect(correlation(x, y, p)).toBeCloseTo(1, 10)
    })

    it('should give rho=-1 for perfectly negative correlation', () => {
      const x = [1, 2, 3]
      const y = [3, 2, 1]
      const p = [1 / 3, 1 / 3, 1 / 3]
      expect(correlation(x, y, p)).toBeCloseTo(-1, 10)
    })

    it('should give rho=0 for uncorrelated variables', () => {
      const x = [-1, -1, 1, 1]
      const y = [-1, 1, -1, 1]
      const p = [0.25, 0.25, 0.25, 0.25]
      expect(Math.abs(correlation(x, y, p))).toBeLessThan(1e-10)
    })

    it('should return 0 for constant variables', () => {
      const x = [5, 5, 5]
      const y = [1, 2, 3]
      const p = [1 / 3, 1 / 3, 1 / 3]
      expect(correlation(x, y, p)).toBe(0)
    })
  })

  describe('Moments', () => {
    it('should give first moment = expectation', () => {
      expect(moment(dieVals, dieProbs, 1)).toBeCloseTo(expectation(dieVals, dieProbs), 10)
    })

    it('should compute second moment of die = 91/6', () => {
      expect(moment(dieVals, dieProbs, 2)).toBeCloseTo(91 / 6, 10)
    })

    it('should compute zeroth moment = 1', () => {
      expect(moment(dieVals, dieProbs, 0)).toBeCloseTo(1, 10)
    })

    it('should compute third moment', () => {
      // E[X^3] for die = (1+8+27+64+125+216)/6 = 441/6 = 73.5
      expect(moment(dieVals, dieProbs, 3)).toBeCloseTo(441 / 6, 10)
    })
  })

  describe('Moment Generating Function', () => {
    it('should give MGF(0) = 1', () => {
      expect(momentGeneratingFunction(dieVals, dieProbs, 0)).toBeCloseTo(1, 10)
    })

    it('should have derivative at 0 equal to expectation', () => {
      const h = 0.0001
      const mgfPlus = momentGeneratingFunction(dieVals, dieProbs, h)
      const mgfMinus = momentGeneratingFunction(dieVals, dieProbs, -h)
      const deriv = (mgfPlus - mgfMinus) / (2 * h)
      expect(deriv).toBeCloseTo(expectation(dieVals, dieProbs), 2)
    })

    it('should be positive for all t', () => {
      for (const t of [-1, -0.5, 0, 0.5, 1]) {
        expect(momentGeneratingFunction(dieVals, dieProbs, t)).toBeGreaterThan(0)
      }
    })
  })

  describe('Markov Inequality', () => {
    it('should hold for fair die', () => {
      expect(markovInequality(dieVals, dieProbs, 6)).toBe(true)
    })

    it('should hold for fair die with a=4', () => {
      expect(markovInequality(dieVals, dieProbs, 4)).toBe(true)
    })

    it('should hold for constant random variable', () => {
      expect(markovInequality([5, 5, 5], [1 / 3, 1 / 3, 1 / 3], 5)).toBe(true)
    })
  })

  describe('Chebyshev Inequality', () => {
    it('should hold for fair die with k=2', () => {
      expect(chebyshevInequality(dieVals, dieProbs, 2)).toBe(true)
    })

    it('should hold for fair coin with k=1', () => {
      expect(chebyshevInequality(coinVals, coinProbs, 1)).toBe(true)
    })

    it('should hold for large k', () => {
      expect(chebyshevInequality(dieVals, dieProbs, 10)).toBe(true)
    })
  })
})
