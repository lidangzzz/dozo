/**
 * Tests for Special Functions (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSpecialFunctionsEnv,
  gamma,
  gammaRecurrence,
  factorial,
  beta,
  riemannZeta,
  zetaFunctionalEquation,
  erf,
  erfc,
  besselJ0,
  besselJ1,
  legendreP,
  legendreOrthogonality,
  chebyshevT,
  si,
  runSpecialFunctionsTheorems
} from '../src/Analysis/SpecialFunctions'

describe('Special Functions', () => {
  it('should create environment with axioms', () => {
    const env = createSpecialFunctionsEnv()
    expect(env.has('GammaFunction')).toBe(true)
    expect(env.has('BetaFunction')).toBe(true)
    expect(env.has('ZetaFunction')).toBe(true)
  })

  // Gamma function
  describe('Gamma function', () => {
    it('should compute Gamma(1) = 1', () => {
      expect(gamma(1)).toBeCloseTo(1, 6)
    })

    it('should compute Gamma(2) = 1', () => {
      expect(gamma(2)).toBeCloseTo(1, 6)
    })

    it('should compute Gamma(3) = 2', () => {
      expect(gamma(3)).toBeCloseTo(2, 6)
    })

    it('should compute Gamma(4) = 6', () => {
      expect(gamma(4)).toBeCloseTo(6, 6)
    })

    it('should compute Gamma(5) = 24', () => {
      expect(gamma(5)).toBeCloseTo(24, 6)
    })

    it('should compute Gamma(1/2) = sqrt(pi)', () => {
      expect(gamma(0.5)).toBeCloseTo(Math.sqrt(Math.PI), 6)
    })

    it('should compute Gamma(3/2) = sqrt(pi)/2', () => {
      expect(gamma(1.5)).toBeCloseTo(Math.sqrt(Math.PI) / 2, 6)
    })

    it('should satisfy recurrence Gamma(z+1) = z*Gamma(z)', () => {
      expect(gammaRecurrence(3)).toBe(true)
      expect(gammaRecurrence(5)).toBe(true)
      expect(gammaRecurrence(2.5)).toBe(true)
      expect(gammaRecurrence(0.5)).toBe(true)
    })

    it('should compute factorial via Gamma', () => {
      for (let n = 0; n <= 10; n++) {
        expect(gamma(n + 1)).toBeCloseTo(factorial(n), 6)
      }
    })

    it('should compute factorials directly', () => {
      expect(factorial(0)).toBe(1)
      expect(factorial(1)).toBe(1)
      expect(factorial(5)).toBe(120)
      expect(factorial(10)).toBe(3628800)
    })
  })

  // Beta function
  describe('Beta function', () => {
    it('should compute B(1,1) = 1', () => {
      expect(beta(1, 1)).toBeCloseTo(1, 6)
    })

    it('should satisfy symmetry B(a,b) = B(b,a)', () => {
      expect(beta(2, 3)).toBeCloseTo(beta(3, 2), 6)
      expect(beta(1.5, 2.5)).toBeCloseTo(beta(2.5, 1.5), 6)
    })

    it('should satisfy B(a,b) = Gamma(a)*Gamma(b)/Gamma(a+b)', () => {
      const a = 2
      const b = 3
      const expected = gamma(a) * gamma(b) / gamma(a + b)
      expect(beta(a, b)).toBeCloseTo(expected, 6)
    })

    it('should compute B(2,3) = 1/12', () => {
      // B(2,3) = 1!*2!/4! = 2/24 = 1/12
      expect(beta(2, 3)).toBeCloseTo(1 / 12, 6)
    })
  })

  // Riemann Zeta function
  describe('Riemann Zeta function', () => {
    it('should compute zeta(2) = pi^2/6', () => {
      expect(riemannZeta(2)).toBeCloseTo(Math.PI * Math.PI / 6, 5)
    })

    it('should compute zeta(4) = pi^4/90', () => {
      expect(riemannZeta(4)).toBeCloseTo(Math.PI ** 4 / 90, 4)
    })

    it('should return NaN for s <= 1', () => {
      expect(riemannZeta(1)).toBeNaN()
      expect(riemannZeta(0)).toBeNaN()
      expect(riemannZeta(-1)).toBeNaN()
    })

    it('should be decreasing for s > 1', () => {
      expect(riemannZeta(2)).toBeGreaterThan(riemannZeta(3))
      expect(riemannZeta(3)).toBeGreaterThan(riemannZeta(4))
    })

    it('should verify functional equation at known points', () => {
      expect(zetaFunctionalEquation(2)).toBe(true)
      expect(zetaFunctionalEquation(4)).toBe(true)
    })
  })

  // Error function
  describe('Error function', () => {
    it('should have erf(0) = 0', () => {
      expect(erf(0)).toBeCloseTo(0, 6)
    })

    it('should be odd: erf(-x) = -erf(x)', () => {
      expect(erf(-1)).toBeCloseTo(-erf(1), 6)
      expect(erf(-2)).toBeCloseTo(-erf(2), 6)
    })

    it('should satisfy erfc(x) = 1 - erf(x)', () => {
      for (const x of [0, 0.5, 1, 2, 3]) {
        expect(erfc(x)).toBeCloseTo(1 - erf(x), 6)
      }
    })

    it('should be monotone increasing', () => {
      expect(erf(0.5)).toBeLessThan(erf(1))
      expect(erf(1)).toBeLessThan(erf(2))
    })

    it('should approach 1 for large x', () => {
      expect(erf(3)).toBeCloseTo(1, 3)
      expect(erf(5)).toBeCloseTo(1, 5)
    })

    it('should satisfy erfc(large) ~ 0', () => {
      expect(erfc(5)).toBeCloseTo(0, 6)
    })
  })

  // Bessel functions
  describe('Bessel functions', () => {
    it('should compute J_0(0) = 1', () => {
      expect(besselJ0(0)).toBeCloseTo(1, 6)
    })

    it('should compute J_1(0) = 0', () => {
      expect(besselJ1(0)).toBeCloseTo(0, 6)
    })

    it('should satisfy J_0 derivative = -J_1', () => {
      const x = 1.0
      const h = 1e-4
      const numericalDeriv = (besselJ0(x + h) - besselJ0(x - h)) / (2 * h)
      expect(numericalDeriv).toBeCloseTo(-besselJ1(x), 3)
    })

    it('should match known value J_0(pi)', () => {
      // J_0(pi) ~ -0.3042...
      expect(besselJ0(Math.PI)).toBeCloseTo(-0.3042421776, 3)
    })

    it('should match known value J_1(pi)', () => {
      // J_1(pi) ~ 0.2846...
      expect(besselJ1(Math.PI)).toBeCloseTo(0.2846153433, 3)
    })
  })

  // Legendre polynomials
  describe('Legendre polynomials', () => {
    it('should compute P_0(x) = 1', () => {
      expect(legendreP(0, 0.5)).toBe(1)
      expect(legendreP(0, -0.3)).toBe(1)
    })

    it('should compute P_1(x) = x', () => {
      expect(legendreP(1, 0.5)).toBeCloseTo(0.5, 6)
      expect(legendreP(1, -0.3)).toBeCloseTo(-0.3, 6)
    })

    it('should compute P_2(x) = (3x^2-1)/2', () => {
      const x = 0.5
      const expected = (3 * x * x - 1) / 2
      expect(legendreP(2, x)).toBeCloseTo(expected, 6)
    })

    it('should compute P_3(x) = (5x^3-3x)/2', () => {
      const x = 0.5
      const expected = (5 * x * x * x - 3 * x) / 2
      expect(legendreP(3, x)).toBeCloseTo(expected, 6)
    })

    it('should satisfy P_n(1) = 1 for all n', () => {
      for (let n = 0; n <= 6; n++) {
        expect(legendreP(n, 1)).toBeCloseTo(1, 6)
      }
    })

    it('should satisfy P_n(-1) = (-1)^n', () => {
      for (let n = 0; n <= 6; n++) {
        expect(legendreP(n, -1)).toBeCloseTo(Math.pow(-1, n), 6)
      }
    })

    it('should satisfy orthogonality for n != m', () => {
      expect(legendreOrthogonality(0, 1)).toBe(true)
      expect(legendreOrthogonality(0, 2)).toBe(true)
      expect(legendreOrthogonality(1, 2)).toBe(true)
      expect(legendreOrthogonality(1, 3)).toBe(true)
      expect(legendreOrthogonality(2, 3)).toBe(true)
      expect(legendreOrthogonality(2, 4)).toBe(true)
    })
  })

  // Chebyshev polynomials
  describe('Chebyshev polynomials', () => {
    it('should compute T_0(x) = 1', () => {
      expect(chebyshevT(0, 0.5)).toBe(1)
      expect(chebyshevT(0, -0.3)).toBe(1)
    })

    it('should compute T_1(x) = x', () => {
      expect(chebyshevT(1, 0.5)).toBeCloseTo(0.5, 6)
      expect(chebyshevT(1, -0.3)).toBeCloseTo(-0.3, 6)
    })

    it('should compute T_2(x) = 2x^2 - 1', () => {
      const x = 0.5
      expect(chebyshevT(2, x)).toBeCloseTo(2 * x * x - 1, 6)
    })

    it('should compute T_3(x) = 4x^3 - 3x', () => {
      const x = 0.5
      expect(chebyshevT(3, x)).toBeCloseTo(4 * x * x * x - 3 * x, 6)
    })

    it('should satisfy T_n(1) = 1', () => {
      for (let n = 0; n <= 6; n++) {
        expect(chebyshevT(n, 1)).toBeCloseTo(1, 6)
      }
    })

    it('should satisfy T_n(-1) = (-1)^n', () => {
      for (let n = 0; n <= 6; n++) {
        expect(chebyshevT(n, -1)).toBeCloseTo(Math.pow(-1, n), 6)
      }
    })

    it('should satisfy |T_n(x)| <= 1 for x in [-1,1]', () => {
      for (let n = 0; n <= 5; n++) {
        for (let x = -1; x <= 1; x += 0.25) {
          expect(Math.abs(chebyshevT(n, x))).toBeLessThanOrEqual(1 + 1e-6)
        }
      }
    })
  })

  // Sine integral
  describe('Sine integral', () => {
    it('should have Si(0) = 0', () => {
      expect(si(0)).toBeCloseTo(0, 6)
    })

    it('should be odd: Si(-x) = -Si(x)', () => {
      expect(si(-1)).toBeCloseTo(-si(1), 6)
      expect(si(-2)).toBeCloseTo(-si(2), 6)
    })

    it('should approximate Si(pi)', () => {
      // Si(pi) ~ 1.8519...
      expect(si(Math.PI)).toBeCloseTo(1.8519, 3)
    })

    it('should be positive for positive x', () => {
      expect(si(1)).toBeGreaterThan(0)
      expect(si(2)).toBeGreaterThan(0)
      expect(si(Math.PI)).toBeGreaterThan(0)
    })
  })

  // Run all theorem checks
  it('should pass all special functions theorem tests', () => {
    const results = runSpecialFunctionsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
