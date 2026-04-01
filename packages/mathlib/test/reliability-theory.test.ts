/**
 * Tests for Reliability Theory module (src/Probability/ReliabilityTheory.ts)
 */

import { describe, it, expect } from 'vitest'
import {
  createReliabilityTheoryEnv,
  exponentialReliability,
  weibullReliability,
  seriesReliability,
  parallelReliability,
  kOutOfNReliability,
  mtbf,
  hazardRate,
  systemReliability,
  runReliabilityTheoryTheorems,
} from '../src/Probability/ReliabilityTheory.js'

const EPS = 1e-6

describe('Reliability Theory', () => {
  // --- Environment ---

  it('should create environment with all axioms', () => {
    const env = createReliabilityTheoryEnv()
    expect(env.has('ReliabilityFunction')).toBe(true)
    expect(env.has('SystemReliability')).toBe(true)
    expect(env.has('HazardRate')).toBe(true)
  })

  // --- Exponential Reliability ---

  describe('exponentialReliability', () => {
    it('should give R(0) = 1', () => {
      expect(exponentialReliability(0.1, 0)).toBeCloseTo(1, 10)
    })

    it('should give R(t) -> 0 as t -> infinity', () => {
      expect(exponentialReliability(0.1, 1000)).toBeLessThan(1e-10)
    })

    it('should decrease over time', () => {
      const R1 = exponentialReliability(0.1, 1)
      const R2 = exponentialReliability(0.1, 2)
      const R3 = exponentialReliability(0.1, 3)
      expect(R1).toBeGreaterThan(R2)
      expect(R2).toBeGreaterThan(R3)
    })

    it('should give higher reliability for lower failure rate', () => {
      const R_low = exponentialReliability(0.01, 10)
      const R_high = exponentialReliability(0.1, 10)
      expect(R_low).toBeGreaterThan(R_high)
    })

    it('should compute exp(-lambda * t) correctly', () => {
      const lambda = 0.05
      const t = 20
      expect(exponentialReliability(lambda, t)).toBeCloseTo(Math.exp(-lambda * t), 10)
    })

    it('should give R(1/lambda) = 1/e for any lambda', () => {
      const lambda = 0.2
      expect(exponentialReliability(lambda, 1 / lambda)).toBeCloseTo(1 / Math.E, 10)
    })
  })

  // --- Weibull Reliability ---

  describe('weibullReliability', () => {
    it('should give R(0) = 1', () => {
      expect(weibullReliability(2, 10, 0)).toBeCloseTo(1, 10)
    })

    it('should decrease over time', () => {
      const R1 = weibullReliability(2, 10, 5)
      const R2 = weibullReliability(2, 10, 15)
      expect(R1).toBeGreaterThan(R2)
    })

    it('should equal exponential when beta = 1', () => {
      const eta = 10
      const lambda = 1 / eta
      const t = 5
      const weibull = weibullReliability(1, eta, t)
      const exponential = exponentialReliability(lambda, t)
      expect(weibull).toBeCloseTo(exponential, 10)
    })

    it('should give R(eta) = 1/e for any beta', () => {
      expect(weibullReliability(2, 10, 10)).toBeCloseTo(1 / Math.E, 10)
      expect(weibullReliability(0.5, 5, 5)).toBeCloseTo(1 / Math.E, 10)
    })

    it('should give 1 for negative time', () => {
      expect(weibullReliability(2, 10, -5)).toBeCloseTo(1, 10)
    })

    it('should have higher reliability for larger eta (scale)', () => {
      const R_small = weibullReliability(2, 5, 3)
      const R_large = weibullReliability(2, 20, 3)
      expect(R_large).toBeGreaterThan(R_small)
    })
  })

  // --- Series Reliability ---

  describe('seriesReliability', () => {
    it('should give 1 when all components are perfect', () => {
      expect(seriesReliability([1, 1, 1])).toBeCloseTo(1, 10)
    })

    it('should give 0 when any component is failed', () => {
      expect(seriesReliability([0.9, 0, 0.8])).toBeCloseTo(0, 10)
    })

    it('should equal product of reliabilities', () => {
      const R = seriesReliability([0.9, 0.8, 0.7])
      expect(R).toBeCloseTo(0.9 * 0.8 * 0.7, 10)
    })

    it('should be less than or equal to each component', () => {
      const components = [0.9, 0.8, 0.7]
      const R = seriesReliability(components)
      components.forEach(c => {
        expect(R).toBeLessThanOrEqual(c + EPS)
      })
    })

    it('should work with single component', () => {
      expect(seriesReliability([0.75])).toBeCloseTo(0.75, 10)
    })
  })

  // --- Parallel Reliability ---

  describe('parallelReliability', () => {
    it('should give 0 when all components are failed', () => {
      expect(parallelReliability([0, 0, 0])).toBeCloseTo(0, 10)
    })

    it('should give 1 when any component is perfect', () => {
      expect(parallelReliability([0, 1, 0])).toBeCloseTo(1, 10)
    })

    it('should compute 1 - product of failure probabilities', () => {
      const R = parallelReliability([0.9, 0.8])
      const expected = 1 - (1 - 0.9) * (1 - 0.8)
      expect(R).toBeCloseTo(expected, 10)
    })

    it('should be greater than or equal to each component', () => {
      const components = [0.5, 0.6]
      const R = parallelReliability(components)
      components.forEach(c => {
        expect(R).toBeGreaterThanOrEqual(c - EPS)
      })
    })

    it('should work with single component', () => {
      expect(parallelReliability([0.75])).toBeCloseTo(0.75, 10)
    })

    it('should increase with more components', () => {
      const R2 = parallelReliability([0.8, 0.8])
      const R3 = parallelReliability([0.8, 0.8, 0.8])
      expect(R3).toBeGreaterThan(R2)
    })
  })

  // --- k-out-of-n Reliability ---

  describe('kOutOfNReliability', () => {
    it('should equal parallel for k=1', () => {
      const R = 0.8
      const result = kOutOfNReliability(1, 3, R)
      const parallel = parallelReliability([R, R, R])
      expect(result).toBeCloseTo(parallel, 10)
    })

    it('should equal series for k=n', () => {
      const R = 0.8
      const result = kOutOfNReliability(3, 3, R)
      const series = seriesReliability([R, R, R])
      expect(result).toBeCloseTo(series, 10)
    })

    it('should be between series and parallel', () => {
      const R = 0.8
      const series = seriesReliability([R, R, R])
      const parallel = parallelReliability([R, R, R])
      const k2 = kOutOfNReliability(2, 3, R)
      expect(k2).toBeGreaterThanOrEqual(series - EPS)
      expect(k2).toBeLessThanOrEqual(parallel + EPS)
    })

    it('should give 1 for k=0', () => {
      expect(kOutOfNReliability(0, 3, 0.5)).toBeCloseTo(1, 10)
    })

    it('should increase as individual reliability increases', () => {
      const R1 = kOutOfNReliability(2, 3, 0.5)
      const R2 = kOutOfNReliability(2, 3, 0.9)
      expect(R2).toBeGreaterThan(R1)
    })

    it('should compute 2-out-of-3 correctly', () => {
      const R = 0.8
      const result = kOutOfNReliability(2, 3, R)
      // P(exactly 2) + P(exactly 3)
      // = C(3,2) * 0.8^2 * 0.2 + 0.8^3
      // = 3 * 0.64 * 0.2 + 0.512
      // = 0.384 + 0.512 = 0.896
      const expected = 3 * Math.pow(R, 2) * (1 - R) + Math.pow(R, 3)
      expect(result).toBeCloseTo(expected, 10)
    })
  })

  // --- MTBF ---

  describe('mtbf', () => {
    it('should compute 1/lambda for single component', () => {
      expect(mtbf([0.01])).toBeCloseTo(100, 10)
    })

    it('should compute 1/(sum of rates) for series', () => {
      const result = mtbf([0.01, 0.02, 0.03])
      expect(result).toBeCloseTo(1 / 0.06, 10)
    })

    it('should return Infinity for zero failure rate', () => {
      expect(mtbf([0])).toBe(Infinity)
    })

    it('should decrease with more components', () => {
      const m1 = mtbf([0.01])
      const m2 = mtbf([0.01, 0.01])
      expect(m2).toBeLessThan(m1)
    })
  })

  // --- Hazard Rate ---

  describe('hazardRate', () => {
    it('should be constant for exponential', () => {
      const lambda = 0.1
      const h = hazardRate(t => exponentialReliability(lambda, t), 5)
      expect(h).toBeCloseTo(lambda, 2)
    })

    it('should be 0 for perfect reliability', () => {
      const h = hazardRate(() => 1, 5)
      expect(h).toBeCloseTo(0, 5)
    })

    it('should give numerical result for Weibull', () => {
      const h = hazardRate(t => weibullReliability(2, 10, t), 5)
      // For Weibull(2,10): h(t) = (2/10) * (t/10)^(2-1) = 0.2 * t/10 = 0.02t
      // At t=5: h = 0.1
      expect(h).toBeCloseTo(0.1, 2)
    })

    it('should increase for Weibull with beta > 1 (wear-out)', () => {
      const h1 = hazardRate(t => weibullReliability(2, 10, t), 3)
      const h2 = hazardRate(t => weibullReliability(2, 10, t), 8)
      expect(h2).toBeGreaterThan(h1)
    })

    it('should decrease for Weibull with beta < 1 (infant mortality)', () => {
      const h1 = hazardRate(t => weibullReliability(0.5, 10, t), 1)
      const h2 = hazardRate(t => weibullReliability(0.5, 10, t), 5)
      expect(h2).toBeLessThan(h1)
    })
  })

  // --- System Reliability ---

  describe('systemReliability', () => {
    it('should compute series system reliability', () => {
      const R = systemReliability([0.1, 0.2], 10, 'series')
      const r1 = exponentialReliability(0.1, 10)
      const r2 = exponentialReliability(0.2, 10)
      expect(R).toBeCloseTo(r1 * r2, 10)
    })

    it('should compute parallel system reliability', () => {
      const R = systemReliability([0.1, 0.2], 10, 'parallel')
      const r1 = exponentialReliability(0.1, 10)
      const r2 = exponentialReliability(0.2, 10)
      expect(R).toBeCloseTo(1 - (1 - r1) * (1 - r2), 10)
    })

    it('should compute k-of-n system reliability', () => {
      const R = systemReliability([0.1, 0.1, 0.1], 10, { type: 'k-of-n', k: 2 })
      const r = exponentialReliability(0.1, 10)
      const expected = kOutOfNReliability(2, 3, r)
      expect(R).toBeCloseTo(expected, 10)
    })

    it('should give higher reliability for parallel than series', () => {
      const Rseries = systemReliability([0.1, 0.2], 10, 'series')
      const Rparallel = systemReliability([0.1, 0.2], 10, 'parallel')
      expect(Rparallel).toBeGreaterThan(Rseries)
    })

    it('should give 1 at t=0 for any configuration', () => {
      expect(systemReliability([0.1, 0.2], 0, 'series')).toBeCloseTo(1, 10)
      expect(systemReliability([0.1, 0.2], 0, 'parallel')).toBeCloseTo(1, 10)
    })
  })

  // --- Theorems ---

  it('should pass all reliability theory theorem tests', () => {
    const results = runReliabilityTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
