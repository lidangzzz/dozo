/**
 * Tests for Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAnalysisEnv,
  limitSeq,
  limitFn,
  derivative,
  secondDerivative,
  nthDerivative,
  integral,
  isContinuous,
  taylorSeries,
  evalPolynomial,
  meanValueTheoremCheck,
  isConvex,
  supremum,
  infimum,
  linearity_of_derivative,
  product_rule,
  chain_rule,
  power_rule,
  fundamental_theorem,
  linearity_of_integral,
  integral_additivity,
  integral_bounds,
  taylor_exp_check,
  continuity_preserves_sign,
  runAnalysisTheorems
} from '../src/Analysis/Basic'

describe('Analysis', () => {
  it('should create environment', () => {
    const env = createAnalysisEnv()
    expect(env.has('Filter')).toBe(true)
    expect(env.has('Tendsto')).toBe(true)
  })

  it('should compute sequence limits', () => {
    // 1/n -> 0
    const f1 = (n: number) => 1 / (n + 1)
    const lim1 = limitSeq(f1, 1e-6)
    expect(lim1).not.toBeNull()
    if (lim1 !== null) expect(Math.abs(lim1)).toBeLessThan(0.01)

    // (n+1)/n -> 1
    const f2 = (n: number) => (n + 1) / n
    const lim2 = limitSeq(f2, 1e-6)
    expect(lim2).not.toBeNull()
    if (lim2 !== null) expect(Math.abs(lim2 - 1)).toBeLessThan(0.01)
  })

  it('should compute function limits', () => {
    // sin(x)/x -> 1 as x -> 0
    const f = (x: number) => x === 0 ? 1 : Math.sin(x) / x
    const lim = limitFn(f, 0)
    expect(lim).not.toBeNull()
    if (lim !== null) expect(Math.abs(lim - 1)).toBeLessThan(0.01)
  })

  it('should compute derivatives', () => {
    // d/dx(x^2) = 2x
    const f = (x: number) => x * x
    expect(derivative(f, 3)).toBeCloseTo(6, 3)

    // d/dx(sin(x)) = cos(x)
    expect(derivative(Math.sin, 0)).toBeCloseTo(1, 3)
    expect(derivative(Math.sin, Math.PI / 2)).toBeCloseTo(0, 3)
  })

  it('should compute second derivatives', () => {
    // d²/dx²(x^3) = 6x
    const f = (x: number) => x * x * x
    expect(secondDerivative(f, 2)).toBeCloseTo(12, 2)
  })

  it('should compute nth derivatives', () => {
    // d³/dx³(x^3) = 6
    const f = (x: number) => x * x * x
    expect(nthDerivative(f, 1, 3)).toBeCloseTo(6, 0)
  })

  it('should compute integrals', () => {
    // integral of x^2 from 0 to 1 = 1/3
    const f = (x: number) => x * x
    const result = integral(f, 0, 1)
    expect(result).toBeCloseTo(1 / 3, 3)

    // integral of 1 from 0 to 5 = 5
    const g = (_x: number) => 1
    expect(integral(g, 0, 5)).toBeCloseTo(5, 3)
  })

  it('should check continuity', () => {
    const f = (x: number) => x * x
    expect(isContinuous(f, 1)).toBe(true)
    expect(isContinuous(Math.sin, 0)).toBe(true)
  })

  it('should compute Taylor series', () => {
    // Taylor series of e^x at 0
    const coeffs = taylorSeries(Math.exp, 0, 4)
    // Should be [1, 1, 1/2, 1/6, 1/24]
    expect(coeffs[0]).toBeCloseTo(1, 3)
    expect(coeffs[1]).toBeCloseTo(1, 3)
    expect(coeffs[2]).toBeCloseTo(0.5, 3)
  })

  it('should evaluate polynomials', () => {
    // 1 + 2x + 3x^2 at x=1 = 6
    expect(evalPolynomial([1, 2, 3], 1)).toBe(6)
    // at x=0 = 1
    expect(evalPolynomial([1, 2, 3], 0)).toBe(1)
  })

  it('should verify mean value theorem', () => {
    const f = (x: number) => x * x
    expect(meanValueTheoremCheck(f, 0, 2)).toBe(true)
  })

  it('should check convexity', () => {
    const convex = (x: number) => x * x
    expect(isConvex(convex, -1, 1)).toBe(true)

    const concave = (x: number) => -x * x
    expect(isConvex(concave, -1, 1)).toBe(false)
  })

  it('should compute supremum and infimum', () => {
    const f = (x: number) => Math.sin(x)
    const sup = supremum(f, 0, Math.PI)
    const inf = infimum(f, 0, Math.PI)
    expect(sup).toBeCloseTo(1, 2)
    expect(inf).toBeCloseTo(0, 2)
  })

  it('should satisfy linearity of derivatives', () => {
    const f = (x: number) => x * x
    const g = (x: number) => Math.sin(x)
    expect(linearity_of_derivative(f, g, 1.0)).toBe(true)
  })

  it('should satisfy product rule', () => {
    const f = (x: number) => x * x
    const g = (x: number) => Math.sin(x)
    expect(product_rule(f, g, 1.0)).toBe(true)
  })

  it('should satisfy chain rule', () => {
    const f = Math.exp
    const g = (x: number) => x * x
    expect(chain_rule(f, g, 0.5)).toBe(true)
  })

  it('should satisfy power rule', () => {
    expect(power_rule(3, 2.0)).toBe(true)
    expect(power_rule(2, 3.0)).toBe(true)
  })

  it('should satisfy fundamental theorem of calculus', () => {
    expect(fundamental_theorem(1.0)).toBe(true)
    expect(fundamental_theorem(2.0)).toBe(true)
  })

  it('should satisfy linearity of integrals', () => {
    const f = (x: number) => x * x
    const g = (x: number) => Math.sin(x)
    expect(linearity_of_integral(f, g, 0, 1)).toBe(true)
  })

  it('should satisfy integral additivity', () => {
    const f = (x: number) => x * x
    expect(integral_additivity(f, 0, 1, 2)).toBe(true)
  })

  it('should satisfy integral bounds', () => {
    const f = (x: number) => x * x
    expect(integral_bounds(f, 0, 1)).toBe(true)
  })

  it('should verify Taylor series for exp', () => {
    expect(taylor_exp_check()).toBe(true)
  })

  it('should verify continuity preserves sign', () => {
    const f = (x: number) => Math.exp(x)
    expect(continuity_preserves_sign(f, 1.0)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runAnalysisTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
