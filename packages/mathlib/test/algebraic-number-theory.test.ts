/**
 * Tests for Algebraic Number Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicNumberTheoryEnv,
  quadraticField,
  norm,
  trace,
  isAlgebraicInteger,
  ringOfIntegersBasis,
  findUnits,
  fundamentalUnit,
  hasUniqueFactorization,
  factorizeInField,
  idealNorm,
  splits,
  continuedFractionSqrt,
  convergent,
  minkowskiBound,
  runAlgebraicNumberTheoryTheorems
} from '../src/NumberTheory/AlgebraicNumberTheory'

const EPS = 1e-8

describe('Algebraic Number Theory', () => {
  it('should create environment', () => {
    const env = createAlgebraicNumberTheoryEnv()
    expect(env.has('NumberField')).toBe(true)
    expect(env.has('AlgebraicInteger')).toBe(true)
    expect(env.has('Ideal')).toBe(true)
  })

  // Quadratic fields
  describe('quadratic fields', () => {
    it('should compute field discriminants', () => {
      // d ≡ 1 mod 4 => disc = d
      expect(quadraticField(5).discriminant).toBe(5)
      expect(quadraticField(-3).discriminant).toBe(-3)
      expect(quadraticField(13).discriminant).toBe(13)
      // d ≡ 2,3 mod 4 => disc = 4d
      expect(quadraticField(-1).discriminant).toBe(-4)
      expect(quadraticField(-2).discriminant).toBe(-8)
      expect(quadraticField(2).discriminant).toBe(8)
      expect(quadraticField(3).discriminant).toBe(12)
      expect(quadraticField(7).discriminant).toBe(28)
    })

    it('should compute norms', () => {
      // N(a + b*sqrt(d)) = a^2 - d*b^2
      expect(norm(2, 1, -1)).toBe(5)   // 4 - (-1)*1 = 5
      expect(norm(1, 1, -1)).toBe(2)   // 1 - (-1)*1 = 2
      expect(norm(3, 2, -2)).toBe(17)  // 9 - (-2)*4 = 17
      expect(norm(1, 0, 5)).toBe(1)    // 1 - 0 = 1
      expect(norm(0, 1, 5)).toBe(-5)   // 0 - 5 = -5
    })

    it('should compute traces', () => {
      expect(trace(2, 1, -1)).toBe(4)
      expect(trace(3, 2, 5)).toBe(6)
      expect(trace(0, 1, 7)).toBe(0)
      expect(trace(1, 0, 2)).toBe(2)
    })

    it('should satisfy norm-trace relation for minimal polynomial', () => {
      // x^2 - Tr(alpha)*x + N(alpha) = 0
      const alpha_norm = norm(2, 1, -1)
      const alpha_trace = trace(2, 1, -1)
      // Minimal poly: x^2 - 4x + 5
      expect(alpha_norm).toBe(5)
      expect(alpha_trace).toBe(4)
    })
  })

  // Algebraic integers
  describe('algebraic integers', () => {
    it('should identify algebraic integers in Q(sqrt(-1))', () => {
      // d = -1 ≡ 3 mod 4: all a + b*sqrt(-1) are algebraic integers
      expect(isAlgebraicInteger(1, 0, -1)).toBe(true)
      expect(isAlgebraicInteger(0, 1, -1)).toBe(true)
      expect(isAlgebraicInteger(3, 2, -1)).toBe(true)
    })

    it('should identify algebraic integers in Q(sqrt(-3))', () => {
      // d = -3 ≡ 1 mod 4: a + b*sqrt(-3) is an integer iff a ≡ b (mod 2)
      // Pure rationals (b=0) are always algebraic integers
      expect(isAlgebraicInteger(1, 1, -3)).toBe(true)   // 1 ≡ 1 mod 2
      expect(isAlgebraicInteger(2, 0, -3)).toBe(true)   // pure rational
      expect(isAlgebraicInteger(1, 0, -3)).toBe(true)   // pure rational (b=0)
      expect(isAlgebraicInteger(3, 1, -3)).toBe(true)   // 3 ≡ 1 mod 2
      expect(isAlgebraicInteger(2, 2, -3)).toBe(true)   // 2 ≡ 2 mod 2
      expect(isAlgebraicInteger(1, 2, -3)).toBe(false)  // 1 not ≡ 2 mod 2
    })

    it('should identify algebraic integers in Q(sqrt(5))', () => {
      // d = 5 ≡ 1 mod 4
      expect(isAlgebraicInteger(1, 1, 5)).toBe(true)
      expect(isAlgebraicInteger(0, 0, 5)).toBe(true)
      expect(isAlgebraicInteger(1, 0, 5)).toBe(true)    // pure rational (b=0)
      expect(isAlgebraicInteger(2, 0, 5)).toBe(true)    // pure rational (b=0)
      expect(isAlgebraicInteger(1, 2, 5)).toBe(false)   // 1 not ≡ 2 mod 2
    })

    it('should return correct integral basis', () => {
      // d ≡ 2,3 mod 4: basis is {1, sqrt(d)}
      expect(ringOfIntegersBasis(-1)).toEqual([[1, 0], [0, 1]])
      expect(ringOfIntegersBasis(-2)).toEqual([[1, 0], [0, 1]])
      expect(ringOfIntegersBasis(2)).toEqual([[1, 0], [0, 1]])
      // d ≡ 1 mod 4: basis is {1, (1+sqrt(d))/2}
      expect(ringOfIntegersBasis(-3)).toEqual([[1, 0], [1, 1]])
      expect(ringOfIntegersBasis(5)).toEqual([[1, 0], [1, 1]])
      expect(ringOfIntegersBasis(13)).toEqual([[1, 0], [1, 1]])
    })
  })

  // Units
  describe('units', () => {
    it('should find units in Q(sqrt(-1))', () => {
      // Gaussian integers: units are +-1, +-i
      const units = findUnits(-1, 2)
      expect(units.length).toBe(4)
      const norms = units.map(u => norm(u.a, u.b, -1))
      norms.forEach(n => {
        expect(Math.abs(n) === 1).toBe(true)
      })
    })

    it('should find units in Q(sqrt(-3))', () => {
      // Eisenstein integers: 6 units
      // For d ≡ 1 mod 4, the norm of (a + b*sqrt(d))/2 is (a^2 - d*b^2)/4
      const units = findUnits(-3, 2)
      expect(units.length).toBe(6)
      units.forEach(u => {
        const halfNorm = (u.a * u.a - (-3) * u.b * u.b) / 4
        expect(Math.abs(halfNorm - 1) < EPS || Math.abs(halfNorm + 1) < EPS).toBe(true)
      })
    })

    it('should find units in Q(sqrt(2))', () => {
      // Fundamental unit is 1 + sqrt(2)
      const units = findUnits(2, 3)
      // Should find +-1, +-(1+sqrt(2)), +-(3+2*sqrt(2)), etc.
      const hasFundamentalUnit = units.some(u =>
        u.a === 1 && u.b === 1
      )
      expect(hasFundamentalUnit).toBe(true)
    })

    it('should compute fundamental unit via continued fractions', () => {
      const eps = fundamentalUnit(2)
      // 1 + sqrt(2) has norm -1
      const n = norm(eps.a, eps.b, 2)
      expect(Math.abs(n - 1) < EPS || Math.abs(n + 1) < EPS).toBe(true)
    })

    it('should compute fundamental unit for d=5', () => {
      // Fundamental unit of Q(sqrt(5)) is (1+sqrt(5))/2
      const eps = fundamentalUnit(5)
      const n = norm(eps.a, eps.b, 5)
      expect(Math.abs(n - 1) < EPS || Math.abs(n + 1) < EPS).toBe(true)
    })
  })

  // Unique factorization
  describe('unique factorization', () => {
    it('should identify Heegner numbers as UFD', () => {
      expect(hasUniqueFactorization(-1)).toBe(true)
      expect(hasUniqueFactorization(-2)).toBe(true)
      expect(hasUniqueFactorization(-3)).toBe(true)
      expect(hasUniqueFactorization(-7)).toBe(true)
      expect(hasUniqueFactorization(-11)).toBe(true)
      expect(hasUniqueFactorization(-19)).toBe(true)
      expect(hasUniqueFactorization(-43)).toBe(true)
      expect(hasUniqueFactorization(-67)).toBe(true)
      expect(hasUniqueFactorization(-163)).toBe(true)
    })

    it('should reject non-UFD imaginary quadratic fields', () => {
      expect(hasUniqueFactorization(-5)).toBe(false)
      expect(hasUniqueFactorization(-6)).toBe(false)
      expect(hasUniqueFactorization(-10)).toBe(false)
    })

    it('should identify some positive UFD fields', () => {
      expect(hasUniqueFactorization(2)).toBe(true)
      expect(hasUniqueFactorization(3)).toBe(true)
      expect(hasUniqueFactorization(5)).toBe(true)
    })
  })

  // Factorization in fields
  describe('factorization in fields', () => {
    it('should factor 5 in Q(sqrt(-1))', () => {
      // 5 = (2+i)(2-i) in Gaussian integers
      const factors = factorizeInField(5, -1)
      expect(factors.length).toBeGreaterThan(0)
      // Product of norms should equal 5^2... or 5
      const normProduct = factors.reduce(
        (acc, f) => acc * Math.abs(norm(f.a, f.b, -1)), 1
      )
      expect(normProduct).toBe(25) // |N(5)| = 25 = |N(2+i)|*|N(2-i)|
    })

    it('should return empty for n=1', () => {
      expect(factorizeInField(1, -1)).toEqual([])
    })
  })

  // Ideal norms
  describe('ideal norms', () => {
    it('should compute ideal norms as absolute norm', () => {
      expect(idealNorm(2, 1, -1)).toBe(5)
      expect(idealNorm(1, 1, -1)).toBe(2)
      expect(idealNorm(3, 2, -2)).toBe(17)
      expect(idealNorm(1, 0, 5)).toBe(1)
    })

    it('should be multiplicative', () => {
      const n1 = idealNorm(2, 1, -1)
      const n2 = idealNorm(3, 1, -1)
      const prodA = 2 * 3 + (-1) * 1 * 1
      const prodB = 2 * 1 + 3 * 1
      const nProd = idealNorm(prodA, prodB, -1)
      expect(nProd).toBe(n1 * n2)
    })
  })

  // Splitting of primes
  describe('splitting of primes', () => {
    it('should detect splitting using quadratic residues', () => {
      // p splits in Q(sqrt(d)) iff d is QR mod p
      // 5 splits in Q(sqrt(-1)): -1 is QR mod 5 (2^2 = 4 ≡ -1 mod 5)
      expect(splits(5, -1)).toBe(true)
      // 3 is inert in Q(sqrt(-1)): -1 is not QR mod 3
      expect(splits(3, -1)).toBe(false)
      // 7 splits in Q(sqrt(2)): 2 is QR mod 7 (3^2 = 9 ≡ 2 mod 7)
      expect(splits(7, 2)).toBe(true)
      // 5 is inert in Q(sqrt(2)): 2 is not QR mod 5
      expect(splits(5, 2)).toBe(false)
    })

    it('should not split when p divides d', () => {
      expect(splits(2, 2)).toBe(false)
      expect(splits(3, 3)).toBe(false)
    })

    it('should handle p = 2', () => {
      // 2 splits in Q(sqrt(d)) when d ≡ 1 mod 8
      expect(splits(2, -7)).toBe(true)  // -7 ≡ 1 mod 8
      expect(splits(2, 1)).toBe(true)   // 1 ≡ 1 mod 8
      expect(splits(2, 3)).toBe(false)  // 3 ≡ 3 mod 8
      expect(splits(2, -1)).toBe(false) // -1 ≡ 7 mod 8
    })
  })

  // Continued fractions
  describe('continued fractions', () => {
    it('should compute CF of sqrt(2)', () => {
      // sqrt(2) = [1; 2, 2, 2, ...] — one full period: [1, 2]
      const cf = continuedFractionSqrt(2)
      expect(cf[0]).toBe(1)
      expect(cf[1]).toBe(2)
      // Period is 1 element: [2]
    })

    it('should compute CF of sqrt(3)', () => {
      // sqrt(3) = [1; 1, 2, 1, 2, ...]
      const cf = continuedFractionSqrt(3)
      expect(cf[0]).toBe(1)
      expect(cf[1]).toBe(1)
      expect(cf[2]).toBe(2)
    })

    it('should compute CF of sqrt(7)', () => {
      // sqrt(7) = [2; 1, 1, 1, 4, ...]
      const cf = continuedFractionSqrt(7)
      expect(cf[0]).toBe(2)
    })

    it('should compute convergents of sqrt(7)', () => {
      const cf = continuedFractionSqrt(7)
      // CF = [2, 1, 1, 1, 4]
      // Convergents: 2/1, 3/1, 5/2, 8/3, ...
      const c0 = convergent(cf, 0)
      expect(c0.num).toBe(2)
      expect(c0.den).toBe(1)
      const c1 = convergent(cf, 1)
      expect(c1.num).toBe(3)
      expect(c1.den).toBe(1)
      const c2 = convergent(cf, 2)
      expect(c2.num).toBe(5)
      expect(c2.den).toBe(2)
      const c3 = convergent(cf, 3)
      expect(c3.num).toBe(8)
      expect(c3.den).toBe(3)
    })

    it('should compute convergents of sqrt(3)', () => {
      const cf = continuedFractionSqrt(3)
      // Convergents: 1/1, 2/1, 5/3, 7/4, 19/11, ...
      const c0 = convergent(cf, 0)
      expect(c0.num).toBe(1)
      expect(c0.den).toBe(1)
      const c1 = convergent(cf, 1)
      expect(c1.num).toBe(2)
      expect(c1.den).toBe(1)
      const c2 = convergent(cf, 2)
      expect(c2.num).toBe(5)
      expect(c2.den).toBe(3)
    })
  })

  // Minkowski bound
  describe('Minkowski bound', () => {
    it('should compute Minkowski bound for imaginary quadratic fields', () => {
      // Q(sqrt(-1)): disc = -4, bound = (2/pi)*sqrt(4) = 4/pi ≈ 1.273
      const bound = minkowskiBound(-1)
      expect(bound).toBeCloseTo(4 / Math.PI, 8)
    })

    it('should compute Minkowski bound for Q(sqrt(-2))', () => {
      // disc = -8, bound = (2/pi)*sqrt(8) = (2/pi)*2*sqrt(2) ≈ 1.800
      const bound = minkowskiBound(-2)
      expect(bound).toBeCloseTo((2 / Math.PI) * Math.sqrt(8), 8)
    })

    it('should compute Minkowski bound for real quadratic fields', () => {
      // Q(sqrt(2)): disc = 8, bound = (1/2)*sqrt(8) = sqrt(2) ≈ 1.414
      const bound = minkowskiBound(2)
      expect(bound).toBeCloseTo(Math.SQRT2, 8)
    })

    it('should compute Minkowski bound for Q(sqrt(5))', () => {
      // disc = 5, bound = (1/2)*sqrt(5) ≈ 1.118
      const bound = minkowskiBound(5)
      expect(bound).toBeCloseTo((1 / 2) * Math.sqrt(5), 8)
    })
  })

  // Run all theorems
  it('should pass all algebraic number theory theorem tests', () => {
    const results = runAlgebraicNumberTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
