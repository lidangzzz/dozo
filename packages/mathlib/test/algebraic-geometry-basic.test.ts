/**
 * Tests for Algebraic Geometry Basic
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicGeometryBasicEnv,
  evaluatePolynomial,
  polynomialGCD,
  isInIdeal,
  buchbergerAlgorithm,
  varietyPoints,
  hilbertNullstellensatzCheck,
  runAlgebraicGeometryBasicTheorems,
} from '../src/Algebra/AlgebraicGeometryBasic'

describe('Algebraic Geometry Basic', () => {
  it('should create environment', () => {
    const env = createAlgebraicGeometryBasicEnv()
    expect(env.has('AffineVariety')).toBe(true)
    expect(env.has('PolynomialIdeal')).toBe(true)
    expect(env.has('GroebnerBasis')).toBe(true)
  })

  it('should evaluate polynomials correctly', () => {
    // p(x) = 1 + 2x + 3x^2
    expect(evaluatePolynomial([1, 2, 3], 0)).toBe(1)
    expect(evaluatePolynomial([1, 2, 3], 1)).toBe(6)
    expect(evaluatePolynomial([1, 2, 3], 2)).toBe(17)
    expect(evaluatePolynomial([-1, 0, 1], 1)).toBe(0) // x^2 - 1 at x=1
    expect(evaluatePolynomial([-1, 0, 1], -1)).toBe(0) // x^2 - 1 at x=-1
  })

  it('should compute polynomial GCD', () => {
    // gcd(x^2 - 1, x - 1) = x - 1
    const gcd1 = polynomialGCD([-1, 0, 1], [-1, 1])
    expect(gcd1.length).toBe(2)
    expect(gcd1[0]).toBeCloseTo(-1, 8)
    expect(gcd1[1]).toBeCloseTo(1, 8)
  })

  it('should return 1 for coprime polynomial GCD', () => {
    // gcd(1 + x^2, 1 + x) = 1
    const gcd2 = polynomialGCD([1, 0, 1], [1, 1])
    expect(gcd2.length).toBe(1)
    expect(gcd2[0]).toBeCloseTo(1, 8)
  })

  it('should detect ideal membership', () => {
    // x^2 - 1 is in <x - 1> since x^2 - 1 = (x-1)(x+1)
    expect(isInIdeal([-1, 0, 1], [[-1, 1]])).toBe(true)
  })

  it('should detect non-membership', () => {
    // x + 2 is not in <x - 1>
    expect(isInIdeal([2, 1], [[-1, 1]])).toBe(false)
  })

  it('should find variety points', () => {
    const pts = varietyPoints([[-1, 0, 1]], [-5, 5])
    expect(pts).toEqual(expect.arrayContaining([-1, 1]))
    expect(pts.length).toBe(2)
  })

  it('should return empty variety for no real roots', () => {
    const pts = varietyPoints([[1, 0, 1]], [-5, 5])
    expect(pts).toEqual([])
  })

  it('should compute Buchberger algorithm', () => {
    const gb = buchbergerAlgorithm([[-1, 0, 1], [-1, 1]])
    expect(gb.length).toBeGreaterThan(0)
  })

  it('should compute Groebner basis giving unit ideal', () => {
    const gb = buchbergerAlgorithm([[-1, 1], [-2, 1]])
    const hasUnit = gb.some(g => g.length === 1 && Math.abs(g[0] - 1) < 1e-8)
    expect(hasUnit).toBe(true)
  })

  it('should verify Nullstellensatz for polynomial with roots', () => {
    expect(hilbertNullstellensatzCheck([[-1, 0, 1]])).toBe(true)
  })

  it('should pass all algebraic geometry theorem tests', () => {
    const results = runAlgebraicGeometryBasicTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
