/**
 * Tests for Numerical Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createNumericalAnalysisEnv,
  bisection,
  newtonRaphson,
  secantMethod,
  trapezoidRule,
  simpsonsRule,
  gaussLegendreQuadrature,
  lagrangeInterpolation,
  newtonInterpolation,
  linearInterpolation,
  lUDecomposition,
  solveLinearSystem,
  rungeKutta4System,
  runNumericalAnalysisTheorems,
} from '../src/Analysis/NumericalAnalysis'

describe('NumericalAnalysis', () => {
  it('should create environment with all axioms', () => {
    const env = createNumericalAnalysisEnv()
    expect(env.has('NumericalIntegration')).toBe(true)
    expect(env.has('Interpolation')).toBe(true)
    expect(env.has('RootFinding')).toBe(true)
  })

  // --- Root Finding ---

  describe('bisection', () => {
    it('should find sqrt(2)', () => {
      const f = (x: number) => x * x - 2
      const root = bisection(f, 1, 2, 1e-6)
      expect(Math.abs(root - Math.sqrt(2))).toBeLessThan(1e-6)
    })

    it('should find root of sin(x) near pi', () => {
      const root = bisection(Math.sin, 3, 4, 1e-6)
      expect(Math.abs(root - Math.PI)).toBeLessThan(1e-6)
    })

    it('should find root of x^3 - x - 2', () => {
      const f = (x: number) => x * x * x - x - 2
      const root = bisection(f, 1, 2, 1e-6)
      expect(Math.abs(f(root))).toBeLessThan(1e-5)
    })
  })

  describe('newtonRaphson', () => {
    it('should find sqrt(2)', () => {
      const f = (x: number) => x * x - 2
      const fPrime = (x: number) => 2 * x
      const root = newtonRaphson(f, fPrime, 1.5, 1e-6)
      expect(Math.abs(root - Math.sqrt(2))).toBeLessThan(1e-6)
    })

    it('should find root of cos(x) - x', () => {
      const f = (x: number) => Math.cos(x) - x
      const fPrime = (x: number) => -Math.sin(x) - 1
      const root = newtonRaphson(f, fPrime, 0.5, 1e-6)
      expect(Math.abs(f(root))).toBeLessThan(1e-6)
    })
  })

  describe('secantMethod', () => {
    it('should find root of x^3 - x - 2', () => {
      const f = (x: number) => x * x * x - x - 2
      const root = secantMethod(f, 1, 2, 1e-6)
      expect(Math.abs(f(root))).toBeLessThan(1e-6)
    })

    it('should find root of x^2 - 2', () => {
      const f = (x: number) => x * x - 2
      const root = secantMethod(f, 1, 2, 1e-6)
      expect(Math.abs(root - Math.sqrt(2))).toBeLessThan(1e-5)
    })
  })

  // --- Numerical Integration ---

  describe('trapezoidRule', () => {
    it('should integrate x^2 from 0 to 1', () => {
      const f = (x: number) => x * x
      const result = trapezoidRule(f, 0, 1, 1000)
      expect(result).toBeCloseTo(1 / 3, 4)
    })

    it('should integrate constant function', () => {
      const f = (_x: number) => 5
      const result = trapezoidRule(f, 0, 3, 100)
      expect(result).toBeCloseTo(15, 4)
    })

    it('should integrate sin(x) from 0 to pi', () => {
      const result = trapezoidRule(Math.sin, 0, Math.PI, 1000)
      expect(result).toBeCloseTo(2, 4)
    })
  })

  describe('simpsonsRule', () => {
    it('should integrate x^2 from 0 to 1', () => {
      const f = (x: number) => x * x
      const result = simpsonsRule(f, 0, 1, 100)
      expect(result).toBeCloseTo(1 / 3, 6)
    })

    it('should integrate sin(x) from 0 to pi', () => {
      const result = simpsonsRule(Math.sin, 0, Math.PI, 100)
      expect(result).toBeCloseTo(2, 6)
    })
  })

  describe('gaussLegendreQuadrature', () => {
    it('should integrate exp(x) from 0 to 1', () => {
      const result = gaussLegendreQuadrature(Math.exp, 0, 1, 5)
      expect(result).toBeCloseTo(Math.E - 1, 6)
    })

    it('should integrate x^3 from 0 to 2', () => {
      const f = (x: number) => x * x * x
      const result = gaussLegendreQuadrature(f, 0, 2, 4)
      expect(result).toBeCloseTo(4, 4)
    })

    it('should integrate constant exactly with n=1', () => {
      const f = (_x: number) => 3
      const result = gaussLegendreQuadrature(f, 0, 5, 1)
      expect(result).toBeCloseTo(15, 10)
    })
  })

  // --- Interpolation ---

  describe('lagrangeInterpolation', () => {
    it('should interpolate x^2 exactly', () => {
      const points: [number, number][] = [[0, 0], [1, 1], [2, 4]]
      expect(lagrangeInterpolation(points, 0)).toBeCloseTo(0, 10)
      expect(lagrangeInterpolation(points, 1)).toBeCloseTo(1, 10)
      expect(lagrangeInterpolation(points, 2)).toBeCloseTo(4, 10)
      expect(lagrangeInterpolation(points, 1.5)).toBeCloseTo(2.25, 10)
    })

    it('should interpolate a line exactly with 2 points', () => {
      const points: [number, number][] = [[0, 0], [2, 4]]
      expect(lagrangeInterpolation(points, 1)).toBeCloseTo(2, 10)
    })
  })

  describe('newtonInterpolation', () => {
    it('should interpolate x^3 exactly', () => {
      const points: [number, number][] = [[-1, -1], [0, 0], [1, 1], [2, 8]]
      expect(newtonInterpolation(points, 0.5)).toBeCloseTo(0.125, 10)
      expect(newtonInterpolation(points, 1.5)).toBeCloseTo(3.375, 10)
    })

    it('should agree with Lagrange interpolation', () => {
      const points: [number, number][] = [[0, 1], [1, 3], [2, 2], [3, 5]]
      const x = 1.7
      const lagVal = lagrangeInterpolation(points, x)
      const newtonVal = newtonInterpolation(points, x)
      expect(newtonVal).toBeCloseTo(lagVal, 10)
    })
  })

  describe('linearInterpolation', () => {
    it('should interpolate between two points', () => {
      const points: [number, number][] = [[0, 0], [2, 4]]
      expect(linearInterpolation(points, 1)).toBeCloseTo(2, 10)
    })

    it('should clamp to endpoints for out-of-range values', () => {
      const points: [number, number][] = [[0, 0], [1, 1], [2, 0]]
      expect(linearInterpolation(points, -1)).toBeCloseTo(0, 10)
      expect(linearInterpolation(points, 3)).toBeCloseTo(0, 10)
    })

    it('should interpolate sin(x) linearly', () => {
      const points: [number, number][] = [[0, 0], [Math.PI / 2, 1], [Math.PI, 0]]
      const val = linearInterpolation(points, Math.PI / 4)
      expect(val).toBeCloseTo(0.5, 10)
    })
  })

  // --- Linear Algebra ---

  describe('lUDecomposition', () => {
    it('should decompose a 3x3 matrix such that A = L*U', () => {
      const A = [
        [2, 1, 1],
        [4, 3, 3],
        [8, 7, 9],
      ]
      const { L, U } = lUDecomposition(A)

      // Check L is lower triangular with 1s on diagonal
      for (let i = 0; i < 3; i++) {
        expect(L[i][i]).toBeCloseTo(1, 10)
        for (let j = i + 1; j < 3; j++) {
          expect(L[i][j]).toBeCloseTo(0, 10)
        }
      }

      // Check U is upper triangular
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < i; j++) {
          expect(U[i][j]).toBeCloseTo(0, 10)
        }
      }

      // Check L*U = A
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 3; j++) {
          let sum = 0
          for (let k = 0; k < 3; k++) {
            sum += L[i][k] * U[k][j]
          }
          expect(sum).toBeCloseTo(A[i][j], 6)
        }
      }
    })
  })

  describe('solveLinearSystem', () => {
    it('should solve a 2x2 system', () => {
      const A = [[1, 1], [1, -1]]
      const b = [3, 1]
      const x = solveLinearSystem(A, b)
      expect(x[0]).toBeCloseTo(2, 6)
      expect(x[1]).toBeCloseTo(1, 6)
    })

    it('should solve a 3x3 system', () => {
      const A = [
        [1, 2, 3],
        [2, 5, 3],
        [1, 0, 8],
      ]
      const b = [1, 2, 3]
      const x = solveLinearSystem(A, b)

      // Verify Ax = b
      for (let i = 0; i < 3; i++) {
        let sum = 0
        for (let j = 0; j < 3; j++) {
          sum += A[i][j] * x[j]
        }
        expect(sum).toBeCloseTo(b[i], 6)
      }
    })

    it('should solve identity system', () => {
      const A = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      const b = [5, -3, 7]
      const x = solveLinearSystem(A, b)
      expect(x[0]).toBeCloseTo(5, 10)
      expect(x[1]).toBeCloseTo(-3, 10)
      expect(x[2]).toBeCloseTo(7, 10)
    })
  })

  // --- ODE Systems ---

  describe('rungeKutta4System', () => {
    it('should solve harmonic oscillator system', () => {
      const system = (_t: number, y: number[]) => [y[1], -y[0]]
      const sol = rungeKutta4System(system, [1, 0], 0, 2 * Math.PI, 0.01)
      const finalY = sol[sol.length - 1].y
      expect(finalY[0]).toBeCloseTo(1, 1)
      expect(finalY[1]).toBeCloseTo(0, 1)
    })

    it('should solve coupled exponential decay', () => {
      const system = (_t: number, y: number[]) => [-y[0], -2 * y[1]]
      const sol = rungeKutta4System(system, [1, 1], 0, 1, 0.01)
      const finalY = sol[sol.length - 1].y
      expect(finalY[0]).toBeCloseTo(Math.exp(-1), 2)
      expect(finalY[1]).toBeCloseTo(Math.exp(-2), 2)
    })

    it('should produce results at each step', () => {
      const system = (_t: number, y: number[]) => [-y[0]]
      const sol = rungeKutta4System(system, [1], 0, 1, 0.1)
      expect(sol.length).toBe(11) // 0.0, 0.1, ..., 1.0
      expect(sol[0].t).toBeCloseTo(0, 10)
      expect(sol[sol.length - 1].t).toBeCloseTo(1, 10)
    })
  })

  // --- Theorems ---

  it('should pass all numerical analysis theorem tests', () => {
    const results = runNumericalAnalysisTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
