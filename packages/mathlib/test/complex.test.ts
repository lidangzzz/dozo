/**
 * Tests for Complex numbers (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createComplexEnv,
  complexZero,
  complexOne,
  complexI,
  complexMk,
  complexOfReal,
  complexAdd,
  complexSub,
  complexMul,
  complexNeg,
  complexConj,
  complexAbs,
  complexAbsSq,
  complexArg,
  complexInv,
  complexDiv,
  complexExp,
  complexLog,
  complexPow,
  complexSqrt,
  complexSin,
  complexCos,
  complexTan,
  complexSinh,
  complexCosh,
  complexEq,
  add_zero,
  add_comm,
  add_assoc,
  mul_one,
  mul_comm,
  mul_assoc,
  mul_add,
  conj_zero,
  conj_one,
  conj_I,
  conj_add,
  conj_mul,
  conj_neg,
  conj_conj,
  abs_zero,
  abs_one,
  abs_I,
  abs_mul,
  abs_conj,
  I_mul_I,
  runComplexTheorems
} from '../src/Data/Complex'

describe('Complex numbers', () => {
  it('should create environment with Complex definitions', () => {
    const env = createComplexEnv()
    expect(env.has('Complex')).toBe(true)
    expect(env.has('Complex.zero')).toBe(true)
    expect(env.has('Complex.one')).toBe(true)
    expect(env.has('Complex.I')).toBe(true)
    expect(env.has('Complex.add')).toBe(true)
  })

  it('should have zero, one, and i', () => {
    expect(complexZero.re).toBe(0)
    expect(complexZero.im).toBe(0)
    expect(complexOne.re).toBe(1)
    expect(complexOne.im).toBe(0)
    expect(complexI.re).toBe(0)
    expect(complexI.im).toBe(1)
  })

  it('should create complex numbers', () => {
    const z = complexMk(3, 4)
    expect(z.re).toBe(3)
    expect(z.im).toBe(4)

    const real = complexOfReal(5)
    expect(real.re).toBe(5)
    expect(real.im).toBe(0)
  })

  it('should add complex numbers', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(3, 4)
    const sum = complexAdd(z1, z2)
    expect(sum.re).toBe(4)
    expect(sum.im).toBe(6)
  })

  it('should subtract complex numbers', () => {
    const z1 = complexMk(3, 4)
    const z2 = complexMk(1, 2)
    const diff = complexSub(z1, z2)
    expect(diff.re).toBe(2)
    expect(diff.im).toBe(2)
  })

  it('should multiply complex numbers', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(3, 4)
    const prod = complexMul(z1, z2)
    // (1 + 2i)(3 + 4i) = 3 + 4i + 6i + 8i² = 3 + 10i - 8 = -5 + 10i
    expect(prod.re).toBe(-5)
    expect(prod.im).toBe(10)

    // i * i = -1
    const iSquared = complexMul(complexI, complexI)
    expect(iSquared.re).toBe(-1)
    expect(iSquared.im).toBe(0)
  })

  it('should negate complex numbers', () => {
    const z = complexMk(1, 2)
    const neg = complexNeg(z)
    expect(neg.re).toBe(-1)
    expect(neg.im).toBe(-2)
  })

  it('should compute conjugate', () => {
    const z = complexMk(3, 4)
    const conj = complexConj(z)
    expect(conj.re).toBe(3)
    expect(conj.im).toBe(-4)
  })

  it('should compute absolute value', () => {
    const z = complexMk(3, 4)
    expect(complexAbs(z)).toBe(5)
    expect(complexAbsSq(z)).toBe(25)
    expect(complexAbs(complexZero)).toBe(0)
    expect(complexAbs(complexOne)).toBe(1)
    expect(complexAbs(complexI)).toBe(1)
  })

  it('should compute argument', () => {
    expect(complexArg(complexOne)).toBe(0)
    expect(complexArg(complexI)).toBeCloseTo(Math.PI / 2)
    expect(complexArg(complexMk(-1, 0))).toBeCloseTo(Math.PI)
  })

  it('should invert complex numbers', () => {
    const z = complexMk(1, 1)
    const inv = complexInv(z)
    // 1/(1+i) = (1-i)/2
    expect(inv.re).toBe(0.5)
    expect(inv.im).toBe(-0.5)
  })

  it('should divide complex numbers', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(1, 1)
    const quot = complexDiv(z1, z2)
    // (1+2i)/(1+i) = (1+2i)(1-i)/(1+1) = (1-i+2i-2i²)/2 = (1+i+2)/2 = (3+i)/2
    expect(quot.re).toBe(1.5)
    expect(quot.im).toBe(0.5)
  })

  it('should compute exponential', () => {
    const z = complexMk(0, Math.PI)
    const exp = complexExp(z)
    expect(exp.re).toBeCloseTo(-1)
    expect(exp.im).toBeCloseTo(0)

    // e^0 = 1
    const expZero = complexExp(complexZero)
    expect(expZero.re).toBeCloseTo(1)
    expect(expZero.im).toBeCloseTo(0)
  })

  it('should compute logarithm', () => {
    const z = complexMk(-1, 0)
    const log = complexLog(z)
    expect(log.re).toBeCloseTo(0)
    expect(log.im).toBeCloseTo(Math.PI)
  })

  it('should compute power', () => {
    const base = complexMk(0, 1) // i
    const exp = complexMk(2, 0) // 2
    const pow = complexPow(base, exp)
    // i² = -1
    expect(pow.re).toBeCloseTo(-1)
    expect(pow.im).toBeCloseTo(0)
  })

  it('should compute square root', () => {
    const z = complexMk(-1, 0)
    const sqrt = complexSqrt(z)
    expect(sqrt.re).toBeCloseTo(0)
    expect(Math.abs(sqrt.im)).toBeCloseTo(1)
  })

  it('should compute trigonometric functions', () => {
    // sin(0) = 0
    const sinZero = complexSin(complexZero)
    expect(sinZero.re).toBeCloseTo(0)
    expect(sinZero.im).toBeCloseTo(0)

    // cos(0) = 1
    const cosZero = complexCos(complexZero)
    expect(cosZero.re).toBeCloseTo(1)
    expect(cosZero.im).toBeCloseTo(0)

    // tan(0) = 0
    const tanZero = complexTan(complexZero)
    expect(tanZero.re).toBeCloseTo(0)
    expect(tanZero.im).toBeCloseTo(0)
  })

  it('should compute hyperbolic functions', () => {
    // sinh(0) = 0
    const sinhZero = complexSinh(complexZero)
    expect(sinhZero.re).toBeCloseTo(0)
    expect(sinhZero.im).toBeCloseTo(0)

    // cosh(0) = 1
    const coshZero = complexCosh(complexZero)
    expect(coshZero.re).toBeCloseTo(1)
    expect(coshZero.im).toBeCloseTo(0)
  })

  it('should compare complex numbers', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(1, 2)
    const z3 = complexMk(1, 3)
    expect(complexEq(z1, z2)).toBe(true)
    expect(complexEq(z1, z3)).toBe(false)
  })

  it('should satisfy arithmetic laws', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(3, -1)
    const z3 = complexMk(-2, 4)

    expect(add_zero(z1)).toBe(true)
    expect(add_comm(z1, z2)).toBe(true)
    expect(add_assoc(z1, z2, z3)).toBe(true)
    expect(mul_one(z1)).toBe(true)
    expect(mul_comm(z1, z2)).toBe(true)
    expect(mul_assoc(z1, z2, z3)).toBe(true)
    expect(mul_add(z1, z2, z3)).toBe(true)
  })

  it('should satisfy conjugate laws', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(3, -1)

    expect(conj_zero()).toBe(true)
    expect(conj_one()).toBe(true)
    expect(conj_I()).toBe(true)
    expect(conj_add(z1, z2)).toBe(true)
    expect(conj_mul(z1, z2)).toBe(true)
    expect(conj_neg(z1)).toBe(true)
    expect(conj_conj(z1)).toBe(true)
  })

  it('should satisfy absolute value laws', () => {
    const z1 = complexMk(1, 2)
    const z2 = complexMk(3, -1)

    expect(abs_zero()).toBe(true)
    expect(abs_one()).toBe(true)
    expect(abs_I()).toBe(true)
    expect(abs_mul(z1, z2)).toBe(true)
    expect(abs_conj(z1)).toBe(true)
  })

  it('should satisfy i² = -1', () => {
    expect(I_mul_I()).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runComplexTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
