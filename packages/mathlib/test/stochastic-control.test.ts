/**
 * Tests for Stochastic Control (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createStochasticControlEnv,
  solveHJB1D,
  dynamicProgramming,
  optimalStopping,
  lqrFeedback,
  valueIteration,
  runStochasticControlTheorems,
} from '../src/Analysis/StochasticControl'

describe('Stochastic Control', () => {
  it('should create environment', () => {
    const env = createStochasticControlEnv()
    expect(env.has('HJBEquation')).toBe(true)
    expect(env.has('DynamicProgramming')).toBe(true)
    expect(env.has('OptimalStopping')).toBe(true)
  })

  describe('dynamicProgramming', () => {
    it('should solve simple MDP', () => {
      const dp = dynamicProgramming(
        2, 2,
        (s, a) => a === 0 ? s : 1 - s,
        (s, a) => s === 0 && a === 0 ? 1 : (s === 1 && a === 1 ? 2 : 0),
        0.9,
        10
      )
      expect(dp.valueFunction[0]).toBeGreaterThan(0)
      expect(dp.valueFunction[1]).toBeGreaterThan(0)
    })
  })

  describe('lqrFeedback', () => {
    it('should compute stable gains', () => {
      const lqr = lqrFeedback(0.9, 1.0, 1.0, 1.0, 20)
      expect(lqr.gains.every(k => isFinite(k))).toBe(true)
      expect(lqr.costToGo.every(c => isFinite(c) && c >= 0)).toBe(true)
    })

    it('should give zero gain for no state cost', () => {
      const lqr = lqrFeedback(1.0, 1.0, 0.0, 1.0, 50)
      expect(Math.abs(lqr.gains[0])).toBeLessThan(0.01)
    })
  })

  describe('optimalStopping', () => {
    it('should stop at reasonable time', () => {
      const os = optimalStopping(
        (_t, x) => x + 1,
        (x) => -0.1 * x * x + 5 * x,
        0,
        20,
        1.0
      )
      expect(os.optimalTime).toBeGreaterThanOrEqual(0)
      expect(os.optimalTime).toBeLessThanOrEqual(20)
      expect(os.optimalPayoff).toBeGreaterThan(0)
    })

    it('should stop immediately for constant payoff with discount', () => {
      const os = optimalStopping(
        (_t, x) => x + 1,
        (_x) => 5.0,
        0,
        10,
        0.9
      )
      expect(os.optimalTime).toBe(0)
    })
  })

  describe('valueIteration', () => {
    it('should converge', () => {
      const vi = valueIteration(
        2, 2,
        (s, a) => a === 0 ? s : 1 - s,
        (s, a) => s === 0 && a === 0 ? 1 : (s === 1 && a === 1 ? 2 : 0),
        0.9,
        1000,
        1e-8
      )
      expect(vi.converged).toBe(true)
    })

    it('should solve single-state MDP', () => {
      const vi = valueIteration(
        1, 1,
        (_s, _a) => 0,
        (_s, _a) => 3.0,
        0.5,
        100,
        1e-8
      )
      // V = r / (1 - gamma) = 3 / (1 - 0.5) = 6
      expect(Math.abs(vi.valueFunction[0] - 6.0)).toBeLessThan(0.01)
    })
  })

  describe('solveHJB1D', () => {
    it('should solve HJB with terminal cost', () => {
      const xGrid = [0, 1, 2, 3, 4, 5]
      const hjb = solveHJB1D(
        (x, _u) => x,
        (_x, _u) => 0,
        (x) => x * x,
        [0, 1],
        xGrid,
        0.01,
        1
      )
      expect(hjb.length).toBe(2)
      const initialValues = hjb[hjb.length - 1].value
      expect(initialValues.every((v, i) => Math.abs(v - xGrid[i] * xGrid[i]) < 1.0)).toBe(true)
    })
  })

  it('should pass all theorem tests', () => {
    const results = runStochasticControlTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
