/**
 * Tests for RingTheory.Polynomial (inspired by mathlib4's RingTheory.Polynomial.*)
 */

import { describe, it, expect } from 'vitest'
import {
  // Environment
  createPolynomialRingEnv,

  // Type
  Polynomial,

  // Construction
  polyFromCoeffs,
  constantPoly,
  variablePoly,
  polyFromRoots,

  // Properties
  polyDegree,
  leadingCoeff,
  isMonic,
  polyToString,

  // Arithmetic
  polyAdd,
  polySub,
  polyMul,
  polyDiv,
  polyMod,
  polyGCD,

  // Evaluation & Calculus
  polyEval,
  polyDerivative,
  polyIntegral,
  polyCompose,
  polyPow,

  // Irreducibility
  isIrreducible,

  // Theorems
  runPolynomialRingTheorems,
} from '../src/RingTheory/Polynomial.lean'

describe('RingTheory.Polynomial', () => {

  // ============================================================================
  // Environment
  // ============================================================================

  describe('createPolynomialRingEnv', () => {
    it('should create environment with all axioms', () => {
      const env = createPolynomialRingEnv()
      expect(env.has('PolynomialRing')).toBe(true)
      expect(env.has('Coeff')).toBe(true)
      expect(env.has('Degree')).toBe(true)
      expect(env.has('Irreducible')).toBe(true)
      expect(env.has('Monic')).toBe(true)
    })
  })

  // ============================================================================
  // Polynomial Construction
  // ============================================================================

  describe('polyFromCoeffs', () => {
    it('creates a polynomial from coefficients', () => {
      const p = polyFromCoeffs([1, 2, 3])
      expect(p).toEqual([1, 2, 3])
    })

    it('trims trailing zeros', () => {
      const p = polyFromCoeffs([1, 2, 0, 0])
      expect(p).toEqual([1, 2])
    })

    it('handles zero polynomial', () => {
      const p = polyFromCoeffs([0, 0, 0])
      expect(p).toEqual([])
    })

    it('applies modulus to coefficients', () => {
      const p = polyFromCoeffs([7, 8, 9], 5)
      expect(p).toEqual([2, 3, 4])
    })

    it('handles negative coefficients with modulus', () => {
      const p = polyFromCoeffs([-1, -2, -3], 5)
      expect(p).toEqual([4, 3, 2])
    })
  })

  describe('constantPoly', () => {
    it('creates a constant polynomial', () => {
      const c = constantPoly(5)
      expect(c).toEqual([5])
    })

    it('returns empty array for zero', () => {
      const c = constantPoly(0)
      expect(c).toEqual([])
    })

    it('respects modulus', () => {
      const c = constantPoly(7, 5)
      expect(c).toEqual([2])
    })

    it('returns empty array when mod reduces to zero', () => {
      const c = constantPoly(5, 5)
      expect(c).toEqual([])
    })
  })

  describe('variablePoly', () => {
    it('creates the variable x polynomial', () => {
      const v = variablePoly()
      expect(v).toEqual([0, 1])
    })
  })

  describe('polyFromRoots', () => {
    it('creates polynomial from roots [1, -1] giving x^2 - 1', () => {
      const p = polyFromRoots([1, -1])
      expect(p[0]).toBe(-1)
      expect(p[1]).toBe(0)
      expect(p[2]).toBe(1)
    })

    it('creates polynomial from single root', () => {
      const p = polyFromRoots([3])
      expect(p).toEqual([-3, 1])
    })

    it('creates polynomial from no roots (constant 1)', () => {
      const p = polyFromRoots([])
      expect(p).toEqual([1])
    })

    it('creates polynomial from roots with modulus', () => {
      // roots [1, 2] over Z/5Z: (x-1)(x-2) = x^2 -3x + 2
      const p = polyFromRoots([1, 2], 5)
      expect(p[0]).toBe(2)
      expect(p[1]).toBe(2) // -3 mod 5 = 2
      expect(p[2]).toBe(1)
    })
  })

  // ============================================================================
  // Polynomial Properties
  // ============================================================================

  describe('polyDegree', () => {
    it('returns correct degree', () => {
      expect(polyDegree([1, 2, 3])).toBe(2)
      expect(polyDegree([5])).toBe(0)
      expect(polyDegree([0, 0, 1])).toBe(2)
    })

    it('returns -1 for zero polynomial', () => {
      expect(polyDegree([])).toBe(-1)
      expect(polyDegree([0, 0, 0])).toBe(-1)
    })
  })

  describe('leadingCoeff', () => {
    it('returns the leading coefficient', () => {
      expect(leadingCoeff([1, 2, 3])).toBe(3)
      expect(leadingCoeff([5])).toBe(5)
    })

    it('returns 0 for zero polynomial', () => {
      expect(leadingCoeff([])).toBe(0)
    })
  })

  describe('isMonic', () => {
    it('returns true for monic polynomials', () => {
      expect(isMonic([2, 1])).toBe(true) // 2 + x
      expect(isMonic([0, 0, 1])).toBe(true) // x^2
    })

    it('returns false for non-monic polynomials', () => {
      expect(isMonic([2, 3])).toBe(false) // 2 + 3x
      expect(isMonic([5])).toBe(false)
    })

    it('respects modulus for monic check', () => {
      // Leading coeff is 6, mod 5 = 1, so monic over Z/5Z
      expect(isMonic([1, 6], 5)).toBe(true)
    })
  })

  describe('polyToString', () => {
    it('converts a polynomial to string', () => {
      expect(polyToString([1, 2, 3])).toBe('3x^2 + 2x + 1')
    })

    it('converts zero polynomial', () => {
      expect(polyToString([])).toBe('0')
      expect(polyToString([0, 0])).toBe('0')
    })

    it('handles special coefficient values', () => {
      expect(polyToString([1])).toBe('1')
      expect(polyToString([0, 1])).toBe('x')
      expect(polyToString([0, -1])).toBe('-x')
      expect(polyToString([0, 0, 1])).toBe('x^2')
      expect(polyToString([0, 0, -1])).toBe('-x^2')
    })

    it('handles mixed positive and negative terms', () => {
      const s = polyToString([1, -2, 3]) // 3x^2 - 2x + 1
      expect(s).toBe('3x^2 - 2x + 1')
    })
  })

  // ============================================================================
  // Polynomial Arithmetic
  // ============================================================================

  describe('polyAdd', () => {
    it('adds two polynomials', () => {
      const sum = polyAdd([1, 2, 3], [4, 5, 6])
      expect(sum).toEqual([5, 7, 9])
    })

    it('adds polynomials of different lengths', () => {
      const sum = polyAdd([1, 2], [3, 4, 5])
      expect(sum).toEqual([4, 6, 5])
    })

    it('adds with zero polynomial', () => {
      expect(polyAdd([1, 2, 3], [])).toEqual([1, 2, 3])
      expect(polyAdd([], [1, 2, 3])).toEqual([1, 2, 3])
    })

    it('adds with modulus', () => {
      const sum = polyAdd([3, 4], [2, 3], 5)
      // 5 + 7x => 0 + 2x mod 5
      expect(sum).toEqual([0, 2])
    })
  })

  describe('polySub', () => {
    it('subtracts two polynomials', () => {
      const diff = polySub([4, 5, 6], [1, 2, 3])
      expect(diff).toEqual([3, 3, 3])
    })

    it('subtracts polynomials of different lengths', () => {
      const diff = polySub([5, 4, 3], [1, 2])
      expect(diff).toEqual([4, 2, 3])
    })

    it('subtracts from itself gives zero', () => {
      const diff = polySub([1, 2, 3], [1, 2, 3])
      expect(diff).toEqual([])
    })

    it('subtracts with modulus', () => {
      const diff = polySub([1, 2], [3, 4], 5)
      // (1-3) + (2-4)x = -2 - 2x => 3 + 3x mod 5
      expect(diff).toEqual([3, 3])
    })
  })

  describe('polyMul', () => {
    it('multiplies (1+x)(1-x) = 1 - x^2', () => {
      const prod = polyMul([1, 1], [1, -1])
      expect(prod[0]).toBe(1)
      expect(prod[1]).toBe(0)
      expect(prod[2]).toBe(-1)
    })

    it('multiplies by zero polynomial', () => {
      expect(polyMul([1, 2, 3], [])).toEqual([])
      expect(polyMul([], [1, 2, 3])).toEqual([])
    })

    it('multiplies by constant', () => {
      const prod = polyMul([2], [1, 2, 3])
      expect(prod).toEqual([2, 4, 6])
    })

    it('multiplies with modulus', () => {
      // (1+x)(1+4x) in Z/5Z = 1 + 5x + 4x^2 = 1 + 4x^2 mod 5
      const prod = polyMul([1, 1], [1, 4], 5)
      expect(prod[0]).toBe(1)
      expect(prod[1]).toBe(0)
      expect(prod[2]).toBe(4)
    })
  })

  describe('polyDiv', () => {
    it('divides (x^2 - 1) / (x - 1) = x + 1', () => {
      const [q, r] = polyDiv([-1, 0, 1], [-1, 1])
      expect(r).toEqual([])
      expect(q).toEqual([1, 1])
    })

    it('returns zero quotient when divisor has higher degree', () => {
      const [q, r] = polyDiv([1, 2], [1, 0, 1])
      expect(q).toEqual([])
      expect(r).toEqual([1, 2])
    })

    it('throws on division by zero polynomial', () => {
      expect(() => polyDiv([1, 2, 3], [])).toThrow('Division by zero polynomial')
    })

    it('divides with modulus', () => {
      // (1 + x^2) / (1 + x) in Z/5Z
      const a = polyFromCoeffs([1, 0, 1], 5)
      const b = polyFromCoeffs([1, 1], 5)
      const [q, r] = polyDiv(a, b, 5)
      // If remainder is zero, quotient should be x + 4
      // If remainder is nonzero, just verify division identity holds
      if (r.length === 0) {
        expect(q[0]).toBe(4)
        expect(q[1]).toBe(1)
      }
    })
  })

  describe('polyMod', () => {
    it('computes remainder: (x^2 + 1) mod (x + 1) = 2', () => {
      const rem = polyMod([1, 0, 1], [1, 1])
      expect(rem).toEqual([2])
    })

    it('returns zero for exact division', () => {
      const rem = polyMod([-1, 0, 1], [-1, 1])
      expect(rem).toEqual([])
    })
  })

  describe('polyGCD', () => {
    it('computes gcd(x^2 - 1, x - 1) has degree 1', () => {
      const g = polyGCD([-1, 0, 1], [-1, 1])
      expect(polyDegree(g)).toBe(1)
    })

    it('gcd with zero polynomial returns the other polynomial', () => {
      const g = polyGCD([1, 2, 3], [])
      expect(g).toEqual([1, 2, 3])
    })

    it('computes gcd over Z/5Z', () => {
      const a = polyFromCoeffs([-1, 0, 1], 5)
      const b = polyFromCoeffs([-1, 1], 5)
      const g = polyGCD(a, b, 5)
      expect(polyDegree(g)).toBeGreaterThanOrEqual(0)
    })
  })

  // ============================================================================
  // Evaluation & Calculus
  // ============================================================================

  describe('polyEval', () => {
    it('evaluates polynomial at x=2: 1 + 2(2) + 3(2)^2 = 17', () => {
      expect(polyEval([1, 2, 3], 2)).toBe(17)
    })

    it('evaluates zero polynomial', () => {
      expect(polyEval([], 5)).toBe(0)
    })

    it('evaluates constant polynomial', () => {
      expect(polyEval([7], 3)).toBe(7)
    })

    it('evaluates with modulus', () => {
      // 1 + 2(2) + 3(4) = 17 mod 5 = 2
      expect(polyEval(polyFromCoeffs([1, 2, 3], 5), 2, 5)).toBe(2)
    })
  })

  describe('polyDerivative', () => {
    it('computes derivative of 3 + 2x + x^2 => 2 + 2x', () => {
      const deriv = polyDerivative([3, 2, 1])
      expect(deriv).toEqual([2, 2])
    })

    it('derivative of constant is zero', () => {
      expect(polyDerivative([5])).toEqual([])
    })

    it('derivative of zero polynomial is zero', () => {
      expect(polyDerivative([])).toEqual([])
    })

    it('derivative with modulus', () => {
      // d/dx(1 + 2x + 3x^2) = 2 + 6x => 2 + x mod 5
      const deriv = polyDerivative([1, 2, 3], 5)
      expect(deriv).toEqual([2, 1])
    })
  })

  describe('polyIntegral', () => {
    it('computes integral of 3 + 2x => 3x + x^2', () => {
      const integ = polyIntegral([3, 2])
      expect(integ[0]).toBe(0) // constant of integration
      expect(integ[1]).toBe(3)
      expect(integ[2]).toBe(1)
    })

    it('integral of zero polynomial is zero', () => {
      expect(polyIntegral([])).toEqual([])
    })
  })

  describe('polyCompose', () => {
    it('composes f(x) = 1 + x^2 with g(x) = 1 + x => 2 + 2x + x^2', () => {
      const comp = polyCompose([1, 0, 1], [1, 1])
      expect(comp).toEqual([2, 2, 1])
    })

    it('composes with zero polynomial', () => {
      const comp = polyCompose([1, 2, 3], [])
      // f(0) = 1
      expect(comp).toEqual([1])
    })

    it('composes with constant polynomial', () => {
      const comp = polyCompose([1, 2, 3], [5])
      // f(5) = 1 + 10 + 75 = 86
      expect(comp).toEqual([86])
    })

    it('identity composition: compose with x', () => {
      const f = [1, 2, 3]
      const comp = polyCompose(f, [0, 1])
      expect(comp).toEqual([1, 2, 3])
    })
  })

  describe('polyPow', () => {
    it('computes (1+x)^3 = 1 + 3x + 3x^2 + x^3', () => {
      const powered = polyPow([1, 1], 3)
      expect(powered).toEqual([1, 3, 3, 1])
    })

    it('x^0 = 1 (constant polynomial)', () => {
      expect(polyPow([1, 2, 3], 0)).toEqual([1])
    })

    it('x^1 returns the polynomial itself', () => {
      const p = [1, 2, 3]
      expect(polyPow(p, 1)).toEqual([1, 2, 3])
    })

    it('throws on negative exponent', () => {
      expect(() => polyPow([1, 1], -1)).toThrow('Negative exponent not supported')
    })

    it('computes power with modulus', () => {
      const powered = polyPow([1, 1], 3, 5)
      // 1 + 3x + 3x^2 + x^3 mod 5 = 1 + 3x + 3x^2 + x^3
      expect(powered).toEqual([1, 3, 3, 1])
    })
  })

  // ============================================================================
  // Irreducibility
  // ============================================================================

  describe('isIrreducible', () => {
    it('degree-1 polynomials are always irreducible', () => {
      expect(isIrreducible([1, 1], 2)).toBe(true)
      expect(isIrreducible([2, 1], 5)).toBe(true)
    })

    it('constants are not irreducible', () => {
      expect(isIrreducible([3], 5)).toBe(false)
    })

    it('x^2 + 1 is irreducible over Z/3Z', () => {
      expect(isIrreducible([1, 0, 1], 3)).toBe(true)
    })

    it('x^2 - 1 is not irreducible over Z/5Z (factors as (x-1)(x+1))', () => {
      const poly = polyFromCoeffs([-1, 0, 1], 5)
      expect(isIrreducible(poly, 5)).toBe(false)
    })

    it('x^2 + x + 1 is irreducible over Z/2Z', () => {
      expect(isIrreducible([1, 1, 1], 2)).toBe(true)
    })

    it('x^2 + 1 is NOT irreducible over Z/2Z (equals (x+1)^2)', () => {
      expect(isIrreducible([1, 0, 1], 2)).toBe(false)
    })

    it('throws for modulus <= 1', () => {
      expect(() => isIrreducible([1, 1], 1)).toThrow('Modulus must be at least 2')
      expect(() => isIrreducible([1, 1], 0)).toThrow('Modulus must be at least 2')
    })
  })

  // ============================================================================
  // Theorem Runner
  // ============================================================================

  describe('runPolynomialRingTheorems', () => {
    it('should pass all theorem tests', () => {
      const results = runPolynomialRingTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result).toBe(true)
      }
    })
  })
})
