/**
 * Tests for Stochastic Calculus
 */

import { describe, it, expect } from 'vitest'
import {
  createStochasticCalculusEnv,
  simulateBrownianMotion,
  brownianMotionProperties,
  itoIntegral,
  verifyItosLemma,
  verifyItosLemmaExp,
  eulerMaruyama,
  geometricBrownianMotion,
  normalCDF,
  blackScholesCall,
  blackScholesPut,
  putCallParity,
  monteCarloCallPrice,
  runStochasticCalculusTheorems,
} from '../src/Probability/StochasticCalculus'

describe('Stochastic Calculus', () => {
  it('should create environment', () => {
    const env = createStochasticCalculusEnv()
    expect(env.has('BrownianMotion')).toBe(true)
    expect(env.has('ItoIntegral')).toBe(true)
    expect(env.has('SDE')).toBe(true)
  })

  // --- Brownian motion ---

  it('should simulate Brownian motion starting at zero', () => {
    const path = simulateBrownianMotion(1, 100, 42)
    expect(path.values[0]).toBe(0)
    expect(path.times[0]).toBe(0)
    expect(path.times.length).toBe(101) // 0 to N inclusive
  })

  it('should produce deterministic paths for same seed', () => {
    const path1 = simulateBrownianMotion(1, 100, 42)
    const path2 = simulateBrownianMotion(1, 100, 42)
    expect(path1.values).toEqual(path2.values)
  })

  it('should verify Brownian motion properties', () => {
    const props = brownianMotionProperties(1, 100, 200, 42)
    expect(props.startsAtZero).toBe(true)
    expect(props.varianceScalesLinearly).toBe(true)
  })

  // --- Ito integral ---

  it('should compute Ito integral of constant 1', () => {
    // int_0^T 1 dW = W(T)
    const path = simulateBrownianMotion(1, 100, 42)
    const integral = itoIntegral((_t, _W) => 1, path)
    const WT = path.values[path.values.length - 1]
    // With N=100 steps, should be very close
    expect(Math.abs(integral - WT)).toBeLessThan(0.01)
  })

  // --- Ito's lemma ---

  it('should verify Ito lemma for W^2', () => {
    const path = simulateBrownianMotion(1, 10000, 42)
    const result = verifyItosLemma(path)
    // int_0^T W dW = (W(T)^2 - T)/2
    expect(result.error).toBeLessThan(0.1)
  })

  it('should verify Ito lemma for exp(W)', () => {
    const path = simulateBrownianMotion(1, 1000, 42)
    const result = verifyItosLemmaExp(path)
    // Error should be modest with 1000 steps
    expect(result.error / result.actual).toBeLessThan(0.1)
  })

  // --- Euler-Maruyama ---

  it('should solve GBM with Euler-Maruyama', () => {
    const result = geometricBrownianMotion(0.05, 0.2, 100, 1, 10000, 42)
    expect(result.error / result.analytical).toBeLessThan(0.05)
  })

  it('should solve a simple SDE', () => {
    // dX = -X dt + 0.1 dW (Ornstein-Uhlenbeck-like)
    const result = eulerMaruyama(
      (X, _t) => -X,
      (_X, _t) => 0.1,
      1,
      1,
      1000,
      42
    )
    expect(result.values.length).toBe(1001)
    expect(result.values[0]).toBe(1)
    // Should mean-revert towards 0
    expect(Math.abs(result.values[1000])).toBeLessThan(2)
  })

  // --- Normal CDF ---

  it('should compute normal CDF correctly', () => {
    expect(Math.abs(normalCDF(0) - 0.5)).toBeLessThan(1e-6)
    expect(normalCDF(-10)).toBeLessThan(1e-6)
    expect(Math.abs(normalCDF(10) - 1)).toBeLessThan(1e-6)
    expect(Math.abs(normalCDF(-1) - (1 - normalCDF(1)))).toBeLessThan(1e-6)
  })

  // --- Black-Scholes ---

  it('should compute call option price', () => {
    const call = blackScholesCall(100, 100, 1, 0.05, 0.2)
    // ATM call should be positive
    expect(call).toBeGreaterThan(0)
    // Should be roughly $10.45
    expect(call).toBeGreaterThan(8)
    expect(call).toBeLessThan(15)
  })

  it('should compute put option price', () => {
    const put = blackScholesPut(100, 100, 1, 0.05, 0.2)
    expect(put).toBeGreaterThan(0)
    expect(put).toBeLessThan(15)
  })

  it('should satisfy put-call parity', () => {
    expect(putCallParity(100, 100, 1, 0.05, 0.2)).toBe(true)
    expect(putCallParity(105, 100, 0.5, 0.03, 0.3)).toBe(true)
    expect(putCallParity(95, 100, 2, 0.08, 0.25)).toBe(true)
  })

  it('should have call price within theoretical bounds', () => {
    const S = 100, K = 100, T = 1, r = 0.05, sigma = 0.2
    const call = blackScholesCall(S, K, T, r, sigma)
    const lower = Math.max(S - K * Math.exp(-r * T), 0)
    expect(call).toBeGreaterThanOrEqual(lower - 1e-10)
    expect(call).toBeLessThanOrEqual(S + 1e-10)
  })

  it('should have higher call price for higher volatility', () => {
    const c1 = blackScholesCall(100, 110, 1, 0.05, 0.1)
    const c2 = blackScholesCall(100, 110, 1, 0.05, 0.3)
    const c3 = blackScholesCall(100, 110, 1, 0.05, 0.5)
    expect(c1).toBeLessThan(c2)
    expect(c2).toBeLessThan(c3)
  })

  // --- Monte Carlo ---

  it('should approximate BS price with Monte Carlo', () => {
    const bsPrice = blackScholesCall(100, 100, 1, 0.05, 0.2)
    const mcPrice = monteCarloCallPrice(100, 100, 1, 0.05, 0.2, 10000, 42)
    expect(Math.abs(mcPrice - bsPrice) / bsPrice).toBeLessThan(0.15)
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runStochasticCalculusTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
