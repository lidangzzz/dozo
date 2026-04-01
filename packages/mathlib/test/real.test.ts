/**
 * Tests for Real numbers (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createRealEnv,
  realZero,
  realOne,
  realAdd,
  realSub,
  realMul,
  realDiv,
  realNeg,
  realInv,
  realAbs,
  realSqrt,
  realPow,
  realExp,
  realLog,
  realSin,
  realCos,
  realTan,
  realFloor,
  realCeil,
  realRound,
  realMin,
  realMax,
  realEq,
  realNe,
  realLe,
  realLt,
  realGe,
  realGt,
  realApproxEq,
  add_zero,
  add_comm,
  add_assoc,
  mul_one,
  mul_comm,
  mul_assoc,
  mul_add,
  add_neg_self,
  mul_inv_self,
  abs_nonneg,
  abs_zero,
  abs_mul,
  sqrt_sq,
  exp_log,
  log_exp,
  pythagorean,
  sin_sq_cos_sq,
  exp_zero,
  exp_add,
  runRealTheorems
} from '../src/Data/Real'

describe('Real numbers', () => {
  it('should create environment with Real definitions', () => {
    const env = createRealEnv()
    expect(env.has('Real')).toBe(true)
    expect(env.has('Real.zero')).toBe(true)
    expect(env.has('Real.one')).toBe(true)
  })

  it('should have zero and one', () => {
    expect(realZero).toBe(0)
    expect(realOne).toBe(1)
  })

  it('should perform arithmetic', () => {
    expect(realAdd(1.5, 2.5)).toBe(4)
    expect(realSub(5, 3)).toBe(2)
    expect(realMul(2, 3)).toBe(6)
    expect(realDiv(6, 2)).toBe(3)
    expect(realNeg(3)).toBe(-3)
    expect(realInv(2)).toBe(0.5)
  })

  it('should compute absolute value', () => {
    expect(realAbs(3)).toBe(3)
    expect(realAbs(-3)).toBe(3)
    expect(realAbs(0)).toBe(0)
  })

  it('should compute sqrt', () => {
    expect(realSqrt(4)).toBe(2)
    expect(realSqrt(9)).toBe(3)
    expect(realSqrt(0)).toBe(0)
  })

  it('should compute power', () => {
    expect(realPow(2, 3)).toBe(8)
    expect(realPow(3, 2)).toBe(9)
  })

  it('should compute exp and log', () => {
    expect(realExp(0)).toBeCloseTo(1)
    expect(realLog(1)).toBeCloseTo(0)
    expect(realExp(realLog(5))).toBeCloseTo(5)
  })

  it('should compute trig functions', () => {
    expect(realSin(0)).toBeCloseTo(0)
    expect(realCos(0)).toBeCloseTo(1)
    expect(realSin(Math.PI / 2)).toBeCloseTo(1)
    expect(realCos(Math.PI)).toBeCloseTo(-1)
  })

  it('should compute floor, ceil, round', () => {
    expect(realFloor(2.7)).toBe(2)
    expect(realFloor(-2.7)).toBe(-3)
    expect(realCeil(2.3)).toBe(3)
    expect(realCeil(-2.3)).toBe(-2)
    expect(realRound(2.5)).toBe(3)
    expect(realRound(2.4)).toBe(2)
  })

  it('should compute min and max', () => {
    expect(realMin(1, 2)).toBe(1)
    expect(realMax(1, 2)).toBe(2)
  })

  it('should compare values', () => {
    expect(realEq(1, 1)).toBe(true)
    expect(realNe(1, 2)).toBe(true)
    expect(realLe(1, 2)).toBe(true)
    expect(realLt(1, 2)).toBe(true)
    expect(realGe(2, 1)).toBe(true)
    expect(realGt(2, 1)).toBe(true)
  })

  it('should check approximate equality', () => {
    expect(realApproxEq(0.001, 1, 1.0001)).toBe(true)
    expect(realApproxEq(0.001, 1, 1.1)).toBe(false)
  })

  it('should satisfy additive laws', () => {
    expect(add_zero(1.5)).toBe(true)
    expect(add_comm(1.5, 2.7)).toBe(true)
    expect(add_assoc(1.5, 2.7, -0.3)).toBe(true)
    expect(add_neg_self(3.14)).toBe(true)
  })

  it('should satisfy multiplicative laws', () => {
    expect(mul_one(1.5)).toBe(true)
    expect(mul_comm(1.5, 2.7)).toBe(true)
    expect(mul_assoc(1.5, 2.7, -0.3)).toBe(true)
    expect(mul_add(1.5, 2.7, -0.3)).toBe(true)
    expect(mul_inv_self(2.5)).toBe(true)
  })

  it('should satisfy absolute value laws', () => {
    expect(abs_nonneg(1.5)).toBe(true)
    expect(abs_nonneg(-1.5)).toBe(true)
    expect(abs_zero()).toBe(true)
    expect(abs_mul(1.5, -2.7)).toBe(true)
  })

  it('should satisfy sqrt laws', () => {
    expect(sqrt_sq(3)).toBe(true)
    expect(sqrt_sq(0)).toBe(true)
  })

  it('should satisfy exponential laws', () => {
    expect(exp_log(2.5)).toBe(true)
    expect(log_exp(1.5)).toBe(true)
    expect(exp_zero()).toBe(true)
    expect(exp_add(1, 2)).toBe(true)
  })

  it('should satisfy trigonometric identity', () => {
    expect(sin_sq_cos_sq(1.5)).toBe(true)
    expect(sin_sq_cos_sq(0)).toBe(true)
    expect(sin_sq_cos_sq(Math.PI)).toBe(true)
  })

  it('should satisfy Pythagorean theorem', () => {
    expect(pythagorean(3, 4)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runRealTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
