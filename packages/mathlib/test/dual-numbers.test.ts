/**
 * Tests for Dual Numbers
 */

import { describe, it, expect } from 'vitest'
import {
  createDualNumbersEnv,
  dual,
  realPart,
  dualPart,
  addD,
  subD,
  mulD,
  divD,
  negD,
  conjD,
  absD,
  expD,
  lnD,
  sqrtD,
  sinD,
  cosD,
  tanD,
  sinhD,
  coshD,
  tanhD,
  asinD,
  acosD,
  atanD,
  powD,
  diff,
  diff2,
  gradient,
  jacobian,
  HyperdualNumber,
  hyperdual,
  addH,
  subH,
  mulH,
  divH,
  expH,
  sinH,
  cosH,
  sqrtH,
  FiniteField,
  createFiniteField,
  FiniteFieldElement,
  runDualNumbersTheorems,
} from '../src/LinearAlgebra/DualNumbers.js'

describe('Dual Numbers', () => {
  describe('Environment', () => {
    it('should create environment', () => {
      const env = createDualNumbersEnv()
      expect(env.has('DualNumber')).toBe(true)
      expect(env.has('HyperdualNumber')).toBe(true)
      expect(env.has('AutomaticDiff')).toBe(true)
    })
  })

  describe('Basic Operations', () => {
    it('creates dual numbers', () => {
      const d = dual(3, 4)
      expect(d.real).toBe(3)
      expect(d.dual).toBe(4)
    })

    it('extracts real and dual parts', () => {
      const d = dual(5, 7)
      expect(realPart(d)).toBe(5)
      expect(dualPart(d)).toBe(7)
    })

    it('adds dual numbers', () => {
      const a = dual(3, 4)
      const b = dual(1, 2)
      const c = addD(a, b)
      expect(c.real).toBe(4)
      expect(c.dual).toBe(6)
    })

    it('subtracts dual numbers', () => {
      const a = dual(5, 8)
      const b = dual(2, 3)
      const c = subD(a, b)
      expect(c.real).toBe(3)
      expect(c.dual).toBe(5)
    })

    it('multiplies dual numbers', () => {
      const a = dual(2, 3)
      const b = dual(4, 5)
      // (2 + 3ε)(4 + 5ε) = 8 + (10 + 12)ε = 8 + 22ε
      const c = mulD(a, b)
      expect(c.real).toBe(8)
      expect(c.dual).toBe(22)
    })

    it('divides dual numbers', () => {
      const a = dual(12, 8)
      const b = dual(3, 1)
      // (12 + 8ε) / (3 + ε) = 4 + (8*3 - 12*1)/9 ε = 4 + 4/3 ε
      const c = divD(a, b)
      expect(c.real).toBe(4)
      expect(c.dual).toBeCloseTo(4/3, 10)
    })

    it('negates dual numbers', () => {
      const a = dual(3, 4)
      const c = negD(a)
      expect(c.real).toBe(-3)
      expect(c.dual).toBe(-4)
    })

    it('computes conjugate', () => {
      const a = dual(3, 4)
      const c = conjD(a)
      expect(c.real).toBe(3)
      expect(c.dual).toBe(-4)
    })

    it('computes absolute value', () => {
      const a = dual(-3, 4)
      const c = absD(a)
      expect(c.real).toBe(3)
      expect(c.dual).toBe(-4)
    })
  })

  describe('Elementary Functions', () => {
    it('computes exp', () => {
      const a = dual(1, 2)
      const c = expD(a)
      expect(c.real).toBeCloseTo(Math.E, 10)
      expect(c.dual).toBeCloseTo(2 * Math.E, 10)
    })

    it('computes ln', () => {
      const a = dual(Math.E, 1)
      const c = lnD(a)
      expect(c.real).toBeCloseTo(1, 10)
      expect(c.dual).toBeCloseTo(1/Math.E, 10)
    })

    it('computes sqrt', () => {
      const a = dual(4, 1)
      const c = sqrtD(a)
      expect(c.real).toBe(2)
      expect(c.dual).toBe(0.25)
    })

    it('computes sin', () => {
      const a = dual(0, 1)
      const c = sinD(a)
      expect(c.real).toBeCloseTo(0, 10)
      expect(c.dual).toBeCloseTo(1, 10)
    })

    it('computes cos', () => {
      const a = dual(0, 1)
      const c = cosD(a)
      expect(c.real).toBeCloseTo(1, 10)
      expect(c.dual).toBeCloseTo(0, 10)
    })

    it('computes tan', () => {
      const a = dual(0, 1)
      const c = tanD(a)
      expect(c.real).toBeCloseTo(0, 10)
      expect(c.dual).toBeCloseTo(1, 10)
    })

    it('computes sinh', () => {
      const a = dual(0, 1)
      const c = sinhD(a)
      expect(c.real).toBeCloseTo(0, 10)
      expect(c.dual).toBeCloseTo(1, 10)
    })

    it('computes cosh', () => {
      const a = dual(0, 1)
      const c = coshD(a)
      expect(c.real).toBeCloseTo(1, 10)
      expect(c.dual).toBeCloseTo(0, 10)
    })

    it('computes tanh', () => {
      const a = dual(0, 1)
      const c = tanhD(a)
      expect(c.real).toBeCloseTo(0, 10)
      expect(c.dual).toBeCloseTo(1, 10)
    })

    it('computes asin', () => {
      const a = dual(0, 1)
      const c = asinD(a)
      expect(c.real).toBeCloseTo(0, 10)
      expect(c.dual).toBeCloseTo(1, 10)
    })

    it('computes acos', () => {
      const a = dual(1, 1)
      const c = acosD(a)
      expect(c.real).toBeCloseTo(0, 10)
    })

    it('computes atan', () => {
      const a = dual(0, 1)
      const c = atanD(a)
      expect(c.real).toBeCloseTo(0, 10)
      expect(c.dual).toBeCloseTo(1, 10)
    })

    it('computes power', () => {
      const a = dual(2, 1)
      const c = powD(a, 3)
      // (2+ε)^3 = 8 + 12ε
      expect(c.real).toBeCloseTo(8, 10)
      expect(c.dual).toBeCloseTo(12, 10)
    })
  })

  describe('Automatic Differentiation', () => {
    it('computes derivative of x^2', () => {
      const d = diff(x => mulD(x, x), 5)
      expect(d.value).toBe(25)
      expect(d.derivative).toBe(10)
    })

    it('computes derivative of sin(x)', () => {
      const d = diff(sinD, 0)
      expect(d.derivative).toBeCloseTo(1, 10)
    })

    it('computes derivative of exp(x)', () => {
      const d = diff(expD, 0)
      expect(d.derivative).toBeCloseTo(1, 10)
    })

    it('computes derivative of ln(x)', () => {
      const d = diff(lnD, 2)
      expect(d.derivative).toBeCloseTo(0.5, 10)
    })

    it('computes derivative of sqrt(x)', () => {
      const d = diff(sqrtD, 4)
      expect(d.derivative).toBeCloseTo(0.25, 10)
    })

    it('computes second derivative', () => {
      const dd = diff2(x => mulD(x, mulD(x, x)), 2) // x^3 -> 3x^2 -> 6x
      expect(dd.d1).toBeCloseTo(12, 5) // 3*2^2 = 12
      expect(dd.d2).toBeCloseTo(12, 0) // 6*2 = 12
    })

    it('computes gradient', () => {
      const f = (xs: { real: number; dual: number }[]) =>
        addD(mulD(xs[0], xs[0]), mulD(xs[1], xs[1]))
      const grad = gradient(f, [3, 4])
      expect(grad[0]).toBe(6)
      expect(grad[1]).toBe(8)
    })

    it('computes jacobian', () => {
      // jacobian takes an array of functions, each returning a scalar
      const f0 = (xs: { real: number; dual: number }[]) => mulD(xs[0], xs[0])
      const f1 = (xs: { real: number; dual: number }[]) => mulD(xs[1], xs[1])
      const J = jacobian([f0, f1], [2, 3])
      expect(J[0][0]).toBe(4) // d/dx(x^2) at x=2
      expect(J[0][1]).toBe(0)
      expect(J[1][0]).toBe(0)
      expect(J[1][1]).toBe(6) // d/dy(y^2) at y=3
    })
  })

  describe('Hyperdual Numbers', () => {
    it('creates hyperdual numbers', () => {
      const h = hyperdual(1, 2, 3, 4)
      expect(h.f0).toBe(1)
      expect(h.f1).toBe(2)
      expect(h.f2).toBe(3)
      expect(h.f12).toBe(4)
    })

    it('adds hyperdual numbers', () => {
      const a = hyperdual(1, 2, 3, 4)
      const b = hyperdual(5, 6, 7, 8)
      const c = addH(a, b)
      expect(c.f0).toBe(6)
      expect(c.f1).toBe(8)
      expect(c.f2).toBe(10)
      expect(c.f12).toBe(12)
    })

    it('subtracts hyperdual numbers', () => {
      const a = hyperdual(5, 6, 7, 8)
      const b = hyperdual(1, 2, 3, 4)
      const c = subH(a, b)
      expect(c.f0).toBe(4)
      expect(c.f1).toBe(4)
      expect(c.f2).toBe(4)
      expect(c.f12).toBe(4)
    })

    it('multiplies hyperdual numbers', () => {
      const a = hyperdual(2, 1, 0, 0)
      const b = hyperdual(3, 0, 1, 0)
      const c = mulH(a, b)
      expect(c.f0).toBe(6)
      expect(c.f1).toBe(3)
      expect(c.f2).toBe(2)
    })

    it('computes hyperdual exp', () => {
      const a = hyperdual(0, 1, 1, 0)
      const c = expH(a)
      expect(c.f0).toBeCloseTo(1, 10)
      expect(c.f1).toBeCloseTo(1, 10)
      expect(c.f2).toBeCloseTo(1, 10)
      expect(c.f12).toBeCloseTo(1, 10)
    })
  })

  describe('Finite Fields', () => {
    it('creates finite field', () => {
      const field = createFiniteField(7)
      expect(field.p).toBe(7)
      expect(field.size).toBe(7)
    })

    it('creates field elements', () => {
      const field = createFiniteField(7)
      const a = field.element(3)
      expect(a.value).toBe(3)
    })

    it('adds in finite field', () => {
      const field = createFiniteField(7)
      const a = field.element(3)
      const b = field.element(5)
      const c = field.add(a, b)
      expect(c.value).toBe(1) // (3 + 5) mod 7 = 1
    })

    it('multiplies in finite field', () => {
      const field = createFiniteField(7)
      const a = field.element(3)
      const b = field.element(5)
      const c = field.mul(a, b)
      expect(c.value).toBe(1) // (3 * 5) mod 7 = 1
    })

    it('negates in finite field', () => {
      const field = createFiniteField(7)
      const a = field.element(3)
      const c = field.neg(a)
      expect(c.value).toBe(4) // (-3) mod 7 = 4
    })

    it('inverts in finite field', () => {
      const field = createFiniteField(7)
      const a = field.element(3)
      const c = field.inv(a)
      expect(c.value).toBe(5) // 3 * 5 = 15 = 1 mod 7
      expect(field.mul(a, c).value).toBe(1)
    })

    it('raises to power in finite field', () => {
      const field = createFiniteField(7)
      const a = field.element(2)
      const c = field.pow(a, 3)
      expect(c.value).toBe(1) // 2^3 = 8 = 1 mod 7
    })

    it('handles zero properly', () => {
      const field = createFiniteField(7)
      const zero = field.element(0)
      const a = field.element(5)
      expect(field.add(zero, a).value).toBe(5)
      expect(field.mul(zero, a).value).toBe(0)
    })
  })

  describe('Theorems', () => {
    it('should pass all dual number theorem tests', () => {
      const results = runDualNumbersTheorems()
      expect(results.length).toBeGreaterThanOrEqual(20)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name} should hold`).toBe(true)
      }
    })
  })
})
