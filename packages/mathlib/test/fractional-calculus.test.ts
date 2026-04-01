/**
 * Tests for Fractional Calculus (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFractionalCalculusEnv,
  gamma,
  beta,
  generalizedBinomial,
  riemannLiouvilleIntegral,
  caputoDerivative,
  grunwaldLetnikovDerivative,
  mittagLeffler,
  mittagLeffler1,
  solveFractionalODE,
  solveCaputoFractionalODE,
  runFractionalCalculusTheorems
} from '../src/Analysis/FractionalCalculus'

describe('Fractional Calculus', () => {
  it('should create environment', () => {
    const env = createFractionalCalculusEnv()
    expect(env.has('FractionalIntegral')).toBe(true)
    expect(env.has('FractionalDerivative')).toBe(true)
    expect(env.has('MittagLeffler')).toBe(true)
    expect(env.has('FractionalODE')).toBe(true)
  })

  describe('Gamma Function', () => {
    it('should compute Gamma for positive integers', () => {
      expect(Math.abs(gamma(1) - 1)).toBeLessThan(1e-10)
      expect(Math.abs(gamma(2) - 1)).toBeLessThan(1e-10)
      expect(Math.abs(gamma(3) - 2)).toBeLessThan(1e-10)
      expect(Math.abs(gamma(4) - 6)).toBeLessThan(1e-10)
      expect(Math.abs(gamma(5) - 24)).toBeLessThan(1e-10)
    })

    it('should compute Gamma(1/2) = sqrt(pi)', () => {
      expect(Math.abs(gamma(0.5) - Math.sqrt(Math.PI))).toBeLessThan(1e-10)
    })

    it('should satisfy Gamma(n+1) = n*Gamma(n)', () => {
      expect(Math.abs(gamma(3.5) - 2.5 * gamma(2.5))).toBeLessThan(1e-8)
      expect(Math.abs(gamma(4.5) - 3.5 * gamma(3.5))).toBeLessThan(1e-8)
    })
  })

  describe('Beta Function', () => {
    it('should compute B(1,1) = 1', () => {
      expect(Math.abs(beta(1, 1) - 1)).toBeLessThan(1e-10)
    })

    it('should satisfy B(a,b) = B(b,a)', () => {
      expect(Math.abs(beta(2, 3) - beta(3, 2))).toBeLessThan(1e-10)
    })
  })

  describe('Generalized Binomial', () => {
    it('should compute C(0.5, k)', () => {
      expect(Math.abs(generalizedBinomial(0.5, 0) - 1)).toBeLessThan(1e-10)
      expect(Math.abs(generalizedBinomial(0.5, 1) - 0.5)).toBeLessThan(1e-10)
      expect(Math.abs(generalizedBinomial(0.5, 2) - (-0.125))).toBeLessThan(1e-10)
    })

    it('should reduce to standard binomial for integer alpha', () => {
      expect(generalizedBinomial(5, 0)).toBe(1)
      expect(generalizedBinomial(5, 1)).toBe(5)
      expect(generalizedBinomial(5, 2)).toBe(10)
      expect(generalizedBinomial(5, 3)).toBe(10)
    })
  })

  describe('Riemann-Liouville Integral', () => {
    it('should compute I^1 of constant as t', () => {
      const f = (_s: number) => 1
      const result = riemannLiouvilleIntegral(f, 1, 1, 200)
      expect(Math.abs(result - 1)).toBeLessThan(0.05)
    })

    it('should compute I^0.5 of constant', () => {
      const f = (_s: number) => 1
      const result = riemannLiouvilleIntegral(f, 0.5, 1, 200)
      // I^{0.5}(1)(t) = t^{0.5} / Gamma(1.5) = 1 / (sqrt(pi)/2) ≈ 1.128
      const expected = 1 / gamma(1.5)
      expect(Math.abs(result - expected) / Math.abs(expected)).toBeLessThan(0.06)
    })

    it('should return 0 for t=0', () => {
      const f = (s: number) => s * s
      expect(riemannLiouvilleIntegral(f, 0.5, 0)).toBe(0)
    })
  })

  describe('Caputo Derivative', () => {
    it('should compute Caputo D^1 of x^2 as approximately 2x', () => {
      const f = (s: number) => s * s
      const result = caputoDerivative(f, 1, 2, 200)
      expect(Math.abs(result - 4) / 4).toBeLessThan(0.15)
    })

    it('should return 0 for t=0', () => {
      const f = (s: number) => s * s
      expect(caputoDerivative(f, 0.5, 0)).toBe(0)
    })
  })

  describe('Grunwald-Letnikov Derivative', () => {
    it('should compute GL D^1 of x^2 as approximately 2x', () => {
      const f = (s: number) => s * s
      const result = grunwaldLetnikovDerivative(f, 1, 2, 200)
      expect(Math.abs(result - 4) / 4).toBeLessThan(0.05)
    })

    it('should return 0 for t=0', () => {
      const f = (s: number) => s * s
      expect(grunwaldLetnikovDerivative(f, 1, 0)).toBe(0)
    })
  })

  describe('Mittag-Leffler Function', () => {
    it('should compute E_{1,1}(z) = exp(z)', () => {
      expect(Math.abs(mittagLeffler(1, 1, 1) - Math.exp(1))).toBeLessThan(0.001)
      expect(Math.abs(mittagLeffler(0, 1, 1) - 1)).toBeLessThan(1e-10)
    })

    it('should compute E_{1,1}(0) = 1', () => {
      expect(Math.abs(mittagLeffler(0, 1, 1) - 1)).toBeLessThan(1e-10)
    })

    it('should compute E_{2,1}(-z^2) approximating cos(z)', () => {
      const z = 0.5
      const ml = mittagLeffler(-z * z, 2, 1)
      const cosZ = Math.cos(z)
      expect(Math.abs(ml - cosZ)).toBeLessThan(0.01)
    })

    it('one-parameter form should match two-parameter with beta=1', () => {
      const z = 0.7
      expect(Math.abs(mittagLeffler1(z, 2) - mittagLeffler(z, 2, 1))).toBeLessThan(1e-10)
    })
  })

  describe('Fractional ODE', () => {
    it('should solve D^1 y = -y (exponential decay)', () => {
      const f = (_t: number, y: number) => -y
      const sol = solveFractionalODE(f, 1, 1, [0, 1], 200)
      const finalY = sol[sol.length - 1].y
      const exact = Math.exp(-1)
      expect(Math.abs(finalY - exact) / exact).toBeLessThan(0.15)
    })

    it('should start from initial condition', () => {
      const f = (_t: number, y: number) => -y
      const sol = solveFractionalODE(f, 1, 5, [0, 1], 100)
      expect(sol[0].y).toBe(5)
    })
  })

  describe('Caputo Fractional ODE', () => {
    it('should solve Caputo fractional ODE with decay', () => {
      const f = (_t: number, y: number) => -y
      const sol = solveCaputoFractionalODE(f, 0.9, 1, [0, 1], 200)
      // Should decay from 1
      expect(sol[sol.length - 1].y).toBeGreaterThan(0)
      expect(sol[sol.length - 1].y).toBeLessThan(1)
    })

    it('should start from initial condition', () => {
      const f = (_t: number, y: number) => -y
      const sol = solveCaputoFractionalODE(f, 0.5, 3, [0, 1], 100)
      expect(sol[0].y).toBe(3)
    })
  })

  it('should pass all fractional calculus theorem tests', () => {
    const results = runFractionalCalculusTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
