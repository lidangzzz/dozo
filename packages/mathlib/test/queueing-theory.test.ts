/**
 * Tests for Queueing Theory module (src/Probability/QueueingTheory.ts)
 */

import { describe, it, expect } from 'vitest'
import {
  createQueueingTheoryEnv,
  mm1SteadyState,
  mm1MeanQueueLength,
  mm1MeanWaitTime,
  mm1Utilization,
  mm1kSteadyState,
  erlangB,
  erlangC,
  littleLaw,
  mmsSteadyState,
  runQueueingTheoryTheorems,
} from '../src/Probability/QueueingTheory.js'

const EPS = 1e-6

describe('Queueing Theory', () => {
  // --- Environment ---

  it('should create environment with all axioms', () => {
    const env = createQueueingTheoryEnv()
    expect(env.has('QueueingSystem')).toBe(true)
    expect(env.has('SteadyStateDistribution')).toBe(true)
    expect(env.has('LittleLaw')).toBe(true)
  })

  // --- M/M/1 Steady State ---

  describe('mm1SteadyState', () => {
    it('should produce probabilities that sum to 1', () => {
      const probs = mm1SteadyState(2, 5, 30)
      const total = probs.reduce((a, b) => a + b, 0)
      expect(total).toBeCloseTo(1, 10)
    })

    it('should give p_0 = 1 - rho', () => {
      const lambda = 3, mu = 5
      const rho = lambda / mu
      const probs = mm1SteadyState(lambda, mu, 30)
      expect(probs[0]).toBeCloseTo(1 - rho, 10)
    })

    it('should give p_n = (1 - rho) * rho^n', () => {
      const lambda = 2, mu = 5
      const rho = lambda / mu
      const probs = mm1SteadyState(lambda, mu, 10)
      for (let n = 0; n <= 10; n++) {
        expect(probs[n]).toBeCloseTo((1 - rho) * Math.pow(rho, n), 10)
      }
    })

    it('should throw for unstable system (rho >= 1)', () => {
      expect(() => mm1SteadyState(5, 3)).toThrow()
    })

    it('should give decreasing probabilities', () => {
      const probs = mm1SteadyState(2, 5, 10)
      for (let i = 1; i < probs.length; i++) {
        expect(probs[i]).toBeLessThan(probs[i - 1])
      }
    })
  })

  // --- M/M/1 Mean Queue Length ---

  describe('mm1MeanQueueLength', () => {
    it('should compute L = rho / (1 - rho)', () => {
      const lambda = 3, mu = 5
      const rho = lambda / mu
      const L = mm1MeanQueueLength(lambda, mu)
      expect(L).toBeCloseTo(rho / (1 - rho), 10)
    })

    it('should give 0 when lambda = 0', () => {
      expect(mm1MeanQueueLength(0, 5)).toBeCloseTo(0, 10)
    })

    it('should throw for unstable system', () => {
      expect(() => mm1MeanQueueLength(5, 3)).toThrow()
    })

    it('should increase as lambda approaches mu', () => {
      const L1 = mm1MeanQueueLength(1, 5)
      const L2 = mm1MeanQueueLength(3, 5)
      const L3 = mm1MeanQueueLength(4, 5)
      expect(L2).toBeGreaterThan(L1)
      expect(L3).toBeGreaterThan(L2)
    })
  })

  // --- M/M/1 Mean Wait Time ---

  describe('mm1MeanWaitTime', () => {
    it('should compute W = 1 / (mu - lambda)', () => {
      const lambda = 2, mu = 5
      const W = mm1MeanWaitTime(lambda, mu)
      expect(W).toBeCloseTo(1 / (mu - lambda), 10)
    })

    it('should throw for unstable system', () => {
      expect(() => mm1MeanWaitTime(5, 3)).toThrow()
    })

    it('should be positive for stable system', () => {
      expect(mm1MeanWaitTime(2, 5)).toBeGreaterThan(0)
    })
  })

  // --- M/M/1 Utilization ---

  describe('mm1Utilization', () => {
    it('should compute rho = lambda / mu', () => {
      expect(mm1Utilization(3, 5)).toBeCloseTo(0.6, 10)
      expect(mm1Utilization(1, 2)).toBeCloseTo(0.5, 10)
    })

    it('should give 0 when lambda = 0', () => {
      expect(mm1Utilization(0, 5)).toBeCloseTo(0, 10)
    })

    it('should give 1 when lambda = mu', () => {
      expect(mm1Utilization(5, 5)).toBeCloseTo(1, 10)
    })
  })

  // --- M/M/1/K Steady State ---

  describe('mm1kSteadyState', () => {
    it('should produce probabilities that sum to 1', () => {
      const probs = mm1kSteadyState(2, 3, 5)
      const total = probs.reduce((a, b) => a + b, 0)
      expect(total).toBeCloseTo(1, 10)
    })

    it('should give uniform for rho = 1', () => {
      const K = 4
      const probs = mm1kSteadyState(3, 3, K)
      const expected = 1 / (K + 1)
      probs.forEach(p => {
        expect(p).toBeCloseTo(expected, 10)
      })
    })

    it('should have K+1 probabilities', () => {
      const K = 5
      const probs = mm1kSteadyState(2, 3, K)
      expect(probs.length).toBe(K + 1)
    })

    it('should work for rho > 1 (finite capacity always stable)', () => {
      const probs = mm1kSteadyState(5, 2, 3)
      const total = probs.reduce((a, b) => a + b, 0)
      expect(total).toBeCloseTo(1, 10)
    })

    it('should give higher probability to fuller states when rho > 1', () => {
      const probs = mm1kSteadyState(5, 2, 4)
      // When rho > 1, higher n states have higher probability
      expect(probs[4]).toBeGreaterThan(probs[0])
    })
  })

  // --- Erlang B ---

  describe('erlangB', () => {
    it('should return 0 for zero load', () => {
      expect(erlangB(0, 3)).toBeCloseTo(0, 10)
    })

    it('should be between 0 and 1', () => {
      const B = erlangB(3, 5)
      expect(B).toBeGreaterThanOrEqual(0)
      expect(B).toBeLessThanOrEqual(1)
    })

    it('should increase with load', () => {
      const B1 = erlangB(1, 3)
      const B2 = erlangB(3, 3)
      const B3 = erlangB(5, 3)
      expect(B2).toBeGreaterThan(B1)
      expect(B3).toBeGreaterThan(B2)
    })

    it('should decrease with more servers', () => {
      const B1 = erlangB(3, 2)
      const B2 = erlangB(3, 5)
      const B3 = erlangB(3, 10)
      expect(B2).toBeLessThan(B1)
      expect(B3).toBeLessThan(B2)
    })

    it('should equal 1 for 0 servers (trivially)', () => {
      // With s=0: a^0 / 0! / (a^0/0!) = 1
      expect(erlangB(3, 0)).toBeCloseTo(1, 10)
    })

    it('should match known value for a=1, s=1', () => {
      // B(1,1) = (1/1) / (1 + 1) = 0.5
      expect(erlangB(1, 1)).toBeCloseTo(0.5, 10)
    })
  })

  // --- Erlang C ---

  describe('erlangC', () => {
    it('should be between 0 and 1', () => {
      const C = erlangC(2, 3)
      expect(C).toBeGreaterThanOrEqual(0)
      expect(C).toBeLessThanOrEqual(1)
    })

    it('should throw when rho >= 1', () => {
      expect(() => erlangC(5, 3)).toThrow()
    })

    it('should increase with load for fixed servers', () => {
      const C1 = erlangC(1, 3)
      const C2 = erlangC(2, 3)
      expect(C2).toBeGreaterThan(C1)
    })

    it('should decrease with more servers for fixed load', () => {
      const C1 = erlangC(2, 3)
      const C2 = erlangC(2, 5)
      expect(C2).toBeLessThan(C1)
    })
  })

  // --- Little's Law ---

  describe('littleLaw', () => {
    it('should compute L = lambda * W', () => {
      const L = littleLaw(undefined, 3, 2)
      expect(L).toBeCloseTo(6, 10)
    })

    it('should compute lambda = L / W', () => {
      const lambda = littleLaw(6, undefined, 2)
      expect(lambda).toBeCloseTo(3, 10)
    })

    it('should compute W = L / lambda', () => {
      const W = littleLaw(6, 3, undefined)
      expect(W).toBeCloseTo(2, 10)
    })

    it('should throw when fewer than 2 args defined', () => {
      expect(() => littleLaw(5)).toThrow()
      expect(() => littleLaw()).toThrow()
    })

    it('should throw when all 3 args are defined', () => {
      expect(() => littleLaw(6, 3, 2)).toThrow()
    })
  })

  // --- M/M/s Steady State ---

  describe('mmsSteadyState', () => {
    it('should produce probabilities that sum to 1', () => {
      const probs = mmsSteadyState(3, 5, 2, 30)
      const total = probs.reduce((a, b) => a + b, 0)
      expect(total).toBeCloseTo(1, 10)
    })

    it('should match M/M/1 when s = 1', () => {
      const lambda = 2, mu = 5
      const mm1Probs = mm1SteadyState(lambda, mu, 10)
      const mmsProbs = mmsSteadyState(lambda, mu, 1, 10)
      for (let i = 0; i <= 10; i++) {
        expect(mmsProbs[i]).toBeCloseTo(mm1Probs[i], 10)
      }
    })

    it('should throw when unstable', () => {
      expect(() => mmsSteadyState(10, 2, 3)).toThrow()
    })

    it('should give higher p_0 for more servers', () => {
      const probs2 = mmsSteadyState(3, 5, 2, 30)
      const probs4 = mmsSteadyState(3, 5, 4, 30)
      expect(probs4[0]).toBeGreaterThan(probs2[0])
    })
  })

  // --- M/M/1 Little's Law Consistency ---

  it('should satisfy Little\'s Law for M/M/1', () => {
    const lambda = 2, mu = 5
    const L = mm1MeanQueueLength(lambda, mu)
    const W = mm1MeanWaitTime(lambda, mu)
    expect(Math.abs(L - lambda * W)).toBeLessThan(EPS)
  })

  // --- Theorems ---

  it('should pass all queueing theory theorem tests', () => {
    const results = runQueueingTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
