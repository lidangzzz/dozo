/**
 * Tests for Algebraic Number Fields (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicNumberFieldsEnv,
  Polynomial,
  polynomial,
  evalPoly,
  polyDegree,
  isMonic,
  isIrreducibleOverQ,
  NumberFieldElement,
  nfElement,
  nfAdd,
  nfSub,
  nfMul,
  nfNorm,
  nfTrace,
  NumberField,
  createQuadraticField,
  createCyclotomicField,
  cyclotomicPolynomial,
  Ideal,
  zeroIdeal,
  unitIdeal,
  principalIdeal,
  idealNorm,
  multiplyIdeals,
  idealContains,
  fieldDiscriminant,
  isAlgebraicInteger,
  minkowskiBound,
  runAlgebraicNumberFieldsTheorems
} from '../src/NumberTheory/AlgebraicNumberFields'

describe('Algebraic Number Fields', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createAlgebraicNumberFieldsEnv()
      expect(env.has('NumberField')).toBe(true)
      expect(env.has('RingOfIntegers')).toBe(true)
      expect(env.has('Ideal')).toBe(true)
      expect(env.has('ClassGroup')).toBe(true)
      expect(env.has('Norm')).toBe(true)
    })
  })

  describe('Polynomials', () => {
    it('should evaluate polynomial', () => {
      const p = polynomial([1, 0, 1]) // 1 + x²
      expect(evalPoly(p, 0)).toBe(1)
      expect(evalPoly(p, 1)).toBe(2)
      expect(evalPoly(p, 2)).toBe(5)
    })

    it('should compute degree', () => {
      expect(polyDegree(polynomial([0]))).toBe(-1)
      expect(polyDegree(polynomial([1]))).toBe(0)
      expect(polyDegree(polynomial([1, 2]))).toBe(1)
      expect(polyDegree(polynomial([1, 2, 3]))).toBe(2)
    })

    it('should check if monic', () => {
      expect(isMonic(polynomial([-2, 0, 1]))).toBe(true)
      expect(isMonic(polynomial([-2, 0, 2]))).toBe(false)
    })

    it('should check irreducibility', () => {
      // x² - 2 is irreducible over Q
      expect(isIrreducibleOverQ(polynomial([-2, 0, 1]))).toBe(true)
      // x² - 4 = (x-2)(x+2) is reducible
      expect(isIrreducibleOverQ(polynomial([-4, 0, 1]))).toBe(false)
      // Linear polynomial is always irreducible
      expect(isIrreducibleOverQ(polynomial([1, 1]))).toBe(true)
    })
  })

  describe('Number Field Elements', () => {
    it('should add elements', () => {
      const a = nfElement([1, 2])
      const b = nfElement([3, 4])
      const c = nfAdd(a, b)
      expect(c.coefficients).toEqual([4, 6])
    })

    it('should subtract elements', () => {
      const a = nfElement([3, 4])
      const b = nfElement([1, 2])
      const c = nfSub(a, b)
      expect(c.coefficients).toEqual([2, 2])
    })

    it('should multiply elements in Q(√2)', () => {
      const field = createQuadraticField(2)
      // (1+α)(1-α) = 1 - α² = 1 - 2 = -1
      const a = nfElement([1, 1])
      const b = nfElement([1, -1])
      const c = nfMul(a, b, field.minimalPolynomial)
      expect(Math.abs(c.coefficients[0] - (-1))).toBeLessThan(1e-10)
    })

    it('should multiply (a+bα)(c+dα) in Q(√2)', () => {
      const field = createQuadraticField(2)
      // (2+3α)(4+5α) = 8 + 10α + 12α + 15α² = 8 + 22α + 15*2 = 38 + 22α
      const a = nfElement([2, 3])
      const b = nfElement([4, 5])
      const c = nfMul(a, b, field.minimalPolynomial)
      expect(Math.abs(c.coefficients[0] - 38)).toBeLessThan(1e-10)
      expect(Math.abs(c.coefficients[1] - 22)).toBeLessThan(1e-10)
    })
  })

  describe('Norm and Trace', () => {
    it('should compute norm in Q(√2)', () => {
      const field = createQuadraticField(2)
      // N(3 + 2√2) = 9 - 8 = 1
      const elem = nfElement([3, 2])
      const norm = nfNorm(elem, field.minimalPolynomial)
      expect(Math.abs(norm - 1)).toBeLessThan(1e-10)
    })

    it('should compute trace in Q(√2)', () => {
      const field = createQuadraticField(2)
      // Tr(3 + 2√2) = 6
      const elem = nfElement([3, 2])
      const trace = nfTrace(elem, field.minimalPolynomial)
      expect(Math.abs(trace - 6)).toBeLessThan(1e-10)
    })

    it('should have norm of unit being ±1', () => {
      const field = createQuadraticField(2)
      // 1 + √2 is a fundamental unit of Q(√2)
      // N(1 + √2) = 1 - 2 = -1
      const unit = nfElement([1, 1])
      const norm = nfNorm(unit, field.minimalPolynomial)
      expect(Math.abs(Math.abs(norm) - 1)).toBeLessThan(1e-10)
    })
  })

  describe('Number Fields', () => {
    it('should create quadratic field', () => {
      const field = createQuadraticField(2)
      expect(field.degree).toBe(2)
      expect(field.minimalPolynomial.coefficients).toEqual([-2, 0, 1])
    })

    it('should create cyclotomic field', () => {
      const field = createCyclotomicField(3)
      expect(field.degree).toBe(2)
    })
  })

  describe('Cyclotomic Polynomials', () => {
    it('should compute Φ_1(x) = x - 1', () => {
      const phi = cyclotomicPolynomial(1)
      expect(phi).toEqual([-1, 1])
    })

    it('should compute Φ_2(x) = x + 1', () => {
      const phi = cyclotomicPolynomial(2)
      expect(phi[0]).toBe(1)
      expect(phi[1]).toBe(1)
    })

    it('should compute Φ_3(x) = x² + x + 1', () => {
      const phi = cyclotomicPolynomial(3)
      expect(phi).toEqual([1, 1, 1])
    })

    it('should compute Φ_4(x) = x² + 1', () => {
      const phi = cyclotomicPolynomial(4)
      expect(phi).toEqual([1, 0, 1])
    })

    it('should compute Φ_6(x) = x² - x + 1', () => {
      const phi = cyclotomicPolynomial(6)
      expect(phi).toEqual([1, -1, 1])
    })
  })

  describe('Ideals', () => {
    it('should create zero ideal', () => {
      const field = createQuadraticField(2)
      const ideal = zeroIdeal(field)
      expect(ideal.basis.length).toBe(1)
    })

    it('should create unit ideal', () => {
      const field = createQuadraticField(2)
      const ideal = unitIdeal(field)
      expect(ideal.basis.length).toBe(1)
    })

    it('should create principal ideal', () => {
      const field = createQuadraticField(2)
      const ideal = principalIdeal(nfElement([2, 0]), field)
      expect(ideal.basis.length).toBe(2)
    })

    it('should compute ideal norm', () => {
      const field = createQuadraticField(2)
      const ideal = principalIdeal(nfElement([2, 0]), field)
      const n = idealNorm(ideal)
      expect(n).toBeGreaterThan(0)
    })
  })

  describe('Discriminant', () => {
    it('should compute discriminant of Q(√2)', () => {
      const field = createQuadraticField(2)
      const disc = fieldDiscriminant(field)
      // disc(Q(√2)) should be 8
      expect(Math.abs(disc - 8)).toBeLessThan(1e-10)
    })
  })

  describe('Algebraic Integers', () => {
    it('should identify integer 1 as algebraic integer', () => {
      const field = createQuadraticField(2)
      expect(isAlgebraicInteger(nfElement([1, 0]), field)).toBe(true)
    })

    it('should identify √2 as algebraic integer', () => {
      const field = createQuadraticField(2)
      expect(isAlgebraicInteger(nfElement([0, 1]), field)).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runAlgebraicNumberFieldsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
