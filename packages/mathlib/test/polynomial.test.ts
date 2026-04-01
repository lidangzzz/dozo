/**
 * Tests for Polynomial Algebra
 */

import { describe, it, expect } from 'vitest'
import {
  createPolynomialEnv,
  polyTrim,
  polyDegree,
  polyLeadingCoeff,
  polyAdd,
  polySub,
  polyMul,
  polyScale,
  polyEval,
  polyDerivative,
  polyIntegrate,
  polyDiv,
  polyMod,
  polyGCD,
  polyCompose,
  polyFromRoots,
  lagrangeInterpolation,
  taylorExp,
  taylorSin,
  taylorCos,
  isIrreducibleOverQ,
  runPolynomialTheorems
} from '../src/Algebra/Polynomial'

const EPS = 1e-8

describe('Polynomial Algebra', () => {
  it('should create environment', () => {
    const env = createPolynomialEnv()
    expect(env.has('Polynomial')).toBe(true)
    expect(env.has('PolynomialRing')).toBe(true)
    expect(env.has('Irreducible')).toBe(true)
  })

  // Basic operations
  it('should trim trailing zeros', () => {
    expect(polyTrim([1, 2, 0, 0])).toEqual([1, 2])
    expect(polyTrim([0, 0, 0])).toEqual([])
    expect(polyTrim([1])).toEqual([1])
  })

  it('should compute degree', () => {
    expect(polyDegree([1, 2, 3])).toBe(2)
    expect(polyDegree([5])).toBe(0)
    expect(polyDegree([0, 0, 0])).toBe(-Infinity)
  })

  it('should compute leading coefficient', () => {
    expect(polyLeadingCoeff([1, 2, 3])).toBe(3)
    expect(polyLeadingCoeff([5])).toBe(5)
    expect(polyLeadingCoeff([0, 0, 0])).toBe(0)
  })

  // Arithmetic
  it('should add polynomials', () => {
    expect(polyAdd([1, 2], [3, 4])).toEqual([4, 6])
    expect(polyAdd([1, 2, 3], [4, 5])).toEqual([5, 7, 3])
  })

  it('should subtract polynomials', () => {
    expect(polySub([4, 6], [1, 2])).toEqual([3, 4])
    expect(polySub([1, 2], [1, 2])).toEqual([])
  })

  it('should multiply polynomials', () => {
    // (1 + 2x) * (3 + 4x) = 3 + 10x + 8x^2
    expect(polyMul([1, 2], [3, 4])).toEqual([3, 10, 8])
    // (x) * (x) = x^2
    expect(polyMul([0, 1], [0, 1])).toEqual([0, 0, 1])
  })

  it('should scale polynomials', () => {
    expect(polyScale(2, [1, 3, 5])).toEqual([2, 6, 10])
  })

  // Evaluation
  it('should evaluate polynomials', () => {
    // p(x) = 1 + 2x + 3x^2, p(2) = 1 + 4 + 12 = 17
    expect(polyEval([1, 2, 3], 2)).toBe(17)
    // p(0) = 1
    expect(polyEval([1, 2, 3], 0)).toBe(1)
  })

  // Calculus
  it('should compute derivatives', () => {
    // d/dx(3 + 2x + x^2) = 2 + 2x
    expect(polyDerivative([3, 2, 1])).toEqual([2, 2])
    // d/dx(constant) = 0
    expect(polyDerivative([5])).toEqual([])
  })

  it('should compute integrals', () => {
    // ∫(2 + 2x)dx = 0 + 2x + x^2
    const integrated = polyIntegrate([2, 2])
    expect(Math.abs(integrated[0] - 0)).toBeLessThan(EPS)
    expect(Math.abs(integrated[1] - 2)).toBeLessThan(EPS)
    expect(Math.abs(integrated[2] - 1)).toBeLessThan(EPS)
  })

  // Division
  it('should divide polynomials', () => {
    // (x^2 - 1) / (x - 1) = x + 1
    const { quotient, remainder } = polyDiv([-1, 0, 1], [-1, 1])
    expect(quotient).toEqual([1, 1])
    expect(remainder).toEqual([])
  })

  it('should compute polynomial modulo', () => {
    // (x^2 + 1) mod (x - 1) = 2 (since x=1 gives 2)
    const rem = polyMod([1, 0, 1], [-1, 1])
    expect(Math.abs(rem[0] - 2)).toBeLessThan(EPS)
  })

  // GCD
  it('should compute polynomial GCD', () => {
    // gcd(x^2 - 1, x - 1) = x - 1
    const gcd = polyGCD([-1, 0, 1], [-1, 1])
    expect(Math.abs(gcd[0] + 1)).toBeLessThan(EPS)
    expect(Math.abs(gcd[1] - 1)).toBeLessThan(EPS)
  })

  // Composition
  it('should compose polynomials', () => {
    // p(q(x)) where p = 1 + x^2, q = 1 + x
    // = 1 + (1+x)^2 = 2 + 2x + x^2
    const result = polyCompose([1, 0, 1], [1, 1])
    expect(result).toEqual([2, 2, 1])
  })

  // From roots
  it('should build polynomial from roots', () => {
    // roots: 1, 2 => (x-1)(x-2) = x^2 - 3x + 2
    const p = polyFromRoots([1, 2])
    expect(Math.abs(p[0] - 2)).toBeLessThan(EPS)
    expect(Math.abs(p[1] + 3)).toBeLessThan(EPS)
    expect(Math.abs(p[2] - 1)).toBeLessThan(EPS)
    expect(Math.abs(polyEval(p, 1))).toBeLessThan(EPS)
    expect(Math.abs(polyEval(p, 2))).toBeLessThan(EPS)
  })

  // Lagrange interpolation
  it('should perform Lagrange interpolation', () => {
    const points: [number, number][] = [[0, 1], [1, 3], [2, 7]]
    const p = lagrangeInterpolation(points)
    for (const [x, y] of points) {
      expect(Math.abs(polyEval(p, x) - y)).toBeLessThan(EPS)
    }
  })

  // Taylor series
  it('should compute Taylor series for exp', () => {
    const coeffs = taylorExp(10)
    expect(Math.abs(polyEval(coeffs, 0.5) - Math.exp(0.5))).toBeLessThan(1e-10)
  })

  it('should compute Taylor series for sin', () => {
    const coeffs = taylorSin(10)
    expect(Math.abs(polyEval(coeffs, 0.5) - Math.sin(0.5))).toBeLessThan(1e-10)
  })

  it('should compute Taylor series for cos', () => {
    const coeffs = taylorCos(10)
    expect(Math.abs(polyEval(coeffs, 0.5) - Math.cos(0.5))).toBeLessThan(1e-10)
  })

  // Irreducibility
  it('should check irreducibility', () => {
    // x^2 + 1 is irreducible over Q
    expect(isIrreducibleOverQ([1, 0, 1])).toBe(true)
    // x^2 - 1 is NOT irreducible (factors as (x-1)(x+1))
    expect(isIrreducibleOverQ([-1, 0, 1])).toBe(false)
    // Linear polynomials are irreducible
    expect(isIrreducibleOverQ([2, 1])).toBe(true)
  })

  // Run all theorems
  it('should pass all polynomial theorem tests', () => {
    const results = runPolynomialTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
