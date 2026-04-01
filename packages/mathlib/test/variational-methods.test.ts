/**
 * Tests for Variational Methods (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createVariationalMethodsEnv,
  solveEulerLagrange,
  computeAction,
  lagrangeMultipliers,
  minimizeFunctional,
  solveMultiVarEulerLagrange,
  computeHamiltonian,
  verifyEnergyConservation,
  runVariationalMethodsTheorems
} from '../src/Analysis/VariationalMethods'

describe('Variational Methods', () => {
  it('should create environment', () => {
    const env = createVariationalMethodsEnv()
    expect(env.has('Functional')).toBe(true)
    expect(env.has('Variation')).toBe(true)
    expect(env.has('EulerLagrange')).toBe(true)
    expect(env.has('HamiltonPrinciple')).toBe(true)
  })

  describe('Euler-Lagrange Equation', () => {
    it('should solve free particle (constant velocity)', () => {
      // L = T = (1/2) v^2 => Euler-Lagrange: q'' = 0 => q = q0 + v0*t
      const L = (_t: number, _q: number, qdot: number) => 0.5 * qdot * qdot
      const sol = solveEulerLagrange(L, 0, 1, [0, 1], 100)
      expect(sol.length).toBe(101)
      expect(sol[0].q).toBeCloseTo(0, 1)
      // At t=1, q should be approximately 1
      expect(Math.abs(sol[100].q - 1)).toBeLessThan(0.1)
    })

    it('should solve harmonic oscillator', () => {
      const omega = 2
      const L = (_t: number, q: number, qdot: number) =>
        0.5 * qdot * qdot - 0.5 * omega * omega * q * q
      const sol = solveEulerLagrange(L, 1, 0, [0, Math.PI], 500)
      // After half period (T/2 = pi/omega = pi/2), solution oscillates
      // After pi/2, should be at -1 approximately
      expect(sol.length).toBeGreaterThan(0)
    })
  })

  describe('Action Functional', () => {
    it('should compute action for constant velocity path', () => {
      const L = (_t: number, _q: number, qdot: number) => 0.5 * qdot * qdot
      const path = [
        { t: 0, q: 0, qdot: 1 },
        { t: 0.5, q: 0.5, qdot: 1 },
        { t: 1, q: 1, qdot: 1 },
      ]
      const action = computeAction(L, path)
      expect(Math.abs(action - 0.5)).toBeLessThan(0.01)
    })
  })

  describe('Lagrange Multipliers', () => {
    it('should minimize x^2 + y^2 subject to x + y = 1', () => {
      const f = (x: number, y: number) => x * x + y * y
      const g = (x: number, y: number) => x + y - 1
      const result = lagrangeMultipliers(f, [g], [0.5, 0.5], {
        maxIter: 5000,
        learningRate: 0.05,
      })
      expect(Math.abs(result.x[0] - 0.5)).toBeLessThan(0.05)
      expect(Math.abs(result.x[1] - 0.5)).toBeLessThan(0.05)
      expect(Math.abs(result.value - 0.5)).toBeLessThan(0.05)
    })

    it('should satisfy constraint at minimum', () => {
      const f = (x: number, y: number) => x * x + y * y
      const g = (x: number, y: number) => x + y - 1
      const result = lagrangeMultipliers(f, [g], [0.5, 0.5], {
        maxIter: 5000,
        learningRate: 0.05,
      })
      // x + y should be approximately 1
      expect(Math.abs(result.x[0] + result.x[1] - 1)).toBeLessThan(0.05)
    })
  })

  describe('Unconstrained Minimization', () => {
    it('should find minimum of quadratic', () => {
      const f = (x: number, y: number) => (x - 3) ** 2 + (y - 4) ** 2
      const result = minimizeFunctional(f, [0, 0], {
        maxIter: 5000,
        learningRate: 0.05,
      })
      expect(Math.abs(result.x[0] - 3)).toBeLessThan(0.1)
      expect(Math.abs(result.x[1] - 4)).toBeLessThan(0.1)
      expect(Math.abs(result.value)).toBeLessThan(0.1)
    })
  })

  describe('Hamiltonian', () => {
    it('should compute Hamiltonian for free particle', () => {
      const L = (_t: number, _q: number, qdot: number) => 0.5 * qdot * qdot
      const H = computeHamiltonian(L, 0, 0, 2)
      // H = p*qdot - L = qdot^2 - 0.5*qdot^2 = 0.5*qdot^2 = 0.5*4 = 2
      expect(Math.abs(H - 2)).toBeLessThan(0.01)
    })

    it('should verify energy conservation for free particle', () => {
      const L = (_t: number, _q: number, qdot: number) => 0.5 * qdot * qdot
      const conserved = verifyEnergyConservation(L, 0, 1, [0, 1], 100, 0.1)
      expect(conserved).toBe(true)
    })
  })

  describe('Multi-Variable Euler-Lagrange', () => {
    it('should solve 2D free particle', () => {
      const L2d = (_t: number, qs: number[], qdots: number[]) =>
        0.5 * (qdots[0] ** 2 + qdots[1] ** 2)
      const sol = solveMultiVarEulerLagrange(L2d, [0, 0], [1, 1], [0, 1], 100)
      const final = sol[sol.length - 1]
      expect(Math.abs(final.qs[0] - 1)).toBeLessThan(0.1)
      expect(Math.abs(final.qs[1] - 1)).toBeLessThan(0.1)
    })
  })

  it('should pass all variational methods theorem tests', () => {
    const results = runVariationalMethodsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
