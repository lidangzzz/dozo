/**
 * Tests for ODE (Ordinary Differential Equations) (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createODEEnv,
  eulerMethod,
  improvedEuler,
  rungeKutta4,
  exponentialDecay,
  logisticGrowth,
  harmonicOscillator,
  simplePendulum,
  isStable,
  runODETheorems
} from '../src/Analysis/ODE'

describe('ODE', () => {
  it('should create environment', () => {
    const env = createODEEnv()
    expect(env.has('ODE')).toBe(true)
    expect(env.has('Solution')).toBe(true)
  })

  it('should solve with Euler method', () => {
    // dy/dt = y, y(0) = 1 -> y = e^t
    const f = (_, y) => y
    const sol = eulerMethod(f, 1, 0, 1, 10)
    expect(sol.length).toBe(11)
    expect(sol[0].y).toBe(1)
    // Final value should be close to e^1 ≈ 2.718
    expect(sol[10].y).toBeGreaterThan(2)
    expect(sol[10].y).toBeLessThan(3)
  })

  it('should solve with Runge-Kutta', () => {
    // dy/dt = -y, y(0) = 1 -> y = e^{-t}
    const f = (_, y) => -y
    const sol = rungeKutta4(f, 1, 0, 1, 10)
    // Final value should be close to e^{-1} ≈ 0.368
    expect(sol[10].y).toBeGreaterThan(0.3)
    expect(sol[10].y).toBeLessThan(0.4)
  })

  it('should compute exponential decay', () => {
    const y = exponentialDecay(0.5, 10, 0) // y0 = 10, k = 0.5
    expect(y).toBe(10)
    const y2 = exponentialDecay(0.5, 10, 1) // t = 1
    expect(y2).toBeCloseTo(10 * Math.exp(-0.5), 3)
  })

  it('should compute logistic growth', () => {
    const y0 = 10
    const K = 100
    const r = 0.5
    const y = logisticGrowth(r, K, y0, 0)
    expect(y).toBe(y0)
    const y2 = logisticGrowth(r, K, y0, 1)
    expect(y2).toBeGreaterThan(y0)
    expect(y2).toBeLessThan(K)
  })

  it('should compute harmonic oscillator', () => {
    const omega = 2
    const x0 = 1
    const v0 = 0
    const period = (2 * Math.PI) / omega

    // After one period, should return to initial position
    const x = harmonicOscillator(omega, x0, v0, period)
    expect(x).toBeCloseTo(x0, 2)
  })

  it('should detect stability', () => {
    // dy/dt = y has df/dy = 1, unstable
    expect(isStable(1)).toBe(false)
    // dy/dt = -y has df/dy = -1, stable
    expect(isStable(-1)).toBe(true)
  })

  it('should pass all ODE theorem tests', () => {
    const results = runODETheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
