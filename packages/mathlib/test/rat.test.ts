/**
 * Tests for Rational numbers (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createRatEnv,
  ratZero,
  ratOne,
  ratMk,
  ratFromNumber,
  ratToNumber,
  ratNeg,
  ratAdd,
  ratSub,
  ratMul,
  ratDiv,
  ratInv,
  ratAbs,
  ratCompare,
  ratEq,
  ratLe,
  ratLt,
  ratFloor,
  ratCeil,
  ratRound,
  add_zero,
  add_comm,
  add_assoc,
  mul_zero,
  mul_one,
  mul_comm,
  mul_assoc,
  mul_add,
  div_mul_cancel,
  inv_inv,
  neg_neg,
  le_refl,
  le_trans,
  runRatTheorems
} from '../src/Data/Rat'

describe('Rational numbers', () => {
  it('should create environment with Rational definitions', () => {
    const env = createRatEnv()
    expect(env.has('Rat')).toBe(true)
    expect(env.has('Rat.zero')).toBe(true)
    expect(env.has('Rat.one')).toBe(true)
    expect(env.has('Rat.add')).toBe(true)
    expect(env.has('Rat.mul')).toBe(true)
  })

  it('should create rational numbers', () => {
    const r1 = ratMk(1n, 2n)
    expect(r1.num).toBe(1n)
    expect(r1.den).toBe(2n)

    const r2 = ratMk(2n, 4n) // should reduce to 1/2
    expect(r2.num).toBe(1n)
    expect(r2.den).toBe(2n)

    const r3 = ratMk(-3n, 6n) // should reduce to -1/2
    expect(r3.num).toBe(-1n)
    expect(r3.den).toBe(2n)

    const r4 = ratMk(3n, -6n) // negative denominator
    expect(r4.num).toBe(-1n)
    expect(r4.den).toBe(2n)
  })

  it('should have zero and one', () => {
    expect(ratZero.num).toBe(0n)
    expect(ratZero.den).toBe(1n)
    expect(ratOne.num).toBe(1n)
    expect(ratOne.den).toBe(1n)
  })

  it('should convert to/from numbers', () => {
    expect(ratToNumber(ratMk(1n, 2n))).toBe(0.5)
    expect(ratToNumber(ratMk(3n, 4n))).toBe(0.75)
    expect(ratToNumber(ratFromNumber(5))).toBe(5)
  })

  it('should negate rational numbers', () => {
    const r = ratMk(1n, 2n)
    const neg = ratNeg(r)
    expect(neg.num).toBe(-1n)
    expect(neg.den).toBe(2n)

    expect(ratNeg(ratZero).num).toBe(0n)
  })

  it('should add rational numbers', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(1n, 3n)
    const sum = ratAdd(r1, r2)
    expect(sum.num).toBe(5n)
    expect(sum.den).toBe(6n)

    expect(ratEq(ratAdd(r1, ratZero), r1)).toBe(true)
  })

  it('should subtract rational numbers', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(1n, 3n)
    const diff = ratSub(r1, r2)
    expect(diff.num).toBe(1n)
    expect(diff.den).toBe(6n)
  })

  it('should multiply rational numbers', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(2n, 3n)
    const prod = ratMul(r1, r2)
    expect(prod.num).toBe(1n)
    expect(prod.den).toBe(3n)

    expect(ratEq(ratMul(r1, ratOne), r1)).toBe(true)
    expect(ratEq(ratMul(r1, ratZero), ratZero)).toBe(true)
  })

  it('should divide rational numbers', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(2n, 3n)
    const quot = ratDiv(r1, r2)
    expect(quot.num).toBe(3n)
    expect(quot.den).toBe(4n)
  })

  it('should invert rational numbers', () => {
    const r = ratMk(2n, 3n)
    const inv = ratInv(r)
    expect(inv.num).toBe(3n)
    expect(inv.den).toBe(2n)
  })

  it('should compute absolute value', () => {
    expect(ratAbs(ratMk(-1n, 2n)).num).toBe(1n)
    expect(ratAbs(ratMk(1n, 2n)).num).toBe(1n)
  })

  it('should compare rational numbers', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(1n, 3n)
    const r3 = ratMk(2n, 4n)

    expect(ratCompare(r1, r2)).toBe(1)  // 1/2 > 1/3
    expect(ratCompare(r2, r1)).toBe(-1) // 1/3 < 1/2
    expect(ratCompare(r1, r3)).toBe(0)  // 1/2 = 2/4

    expect(ratEq(r1, r3)).toBe(true)
    expect(ratLe(r2, r1)).toBe(true)
    expect(ratLt(r2, r1)).toBe(true)
  })

  it('should compute floor, ceil, round', () => {
    expect(ratFloor(ratMk(5n, 2n))).toBe(2n)   // 2.5 -> 2
    expect(ratFloor(ratMk(-5n, 2n))).toBe(-3n) // -2.5 -> -3
    expect(ratCeil(ratMk(5n, 2n))).toBe(3n)    // 2.5 -> 3
    expect(ratCeil(ratMk(-5n, 2n))).toBe(-2n)  // -2.5 -> -2
    expect(ratRound(ratMk(5n, 2n))).toBe(3n)   // 2.5 -> 3
    expect(ratRound(ratMk(3n, 2n))).toBe(2n)   // 1.5 -> 2
  })

  it('should satisfy arithmetic laws', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(1n, 3n)
    const r3 = ratMk(3n, 4n)

    // add_zero
    expect(add_zero(r1)).toBe(true)

    // add_comm
    expect(add_comm(r1, r2)).toBe(true)

    // add_assoc
    expect(add_assoc(r1, r2, r3)).toBe(true)

    // mul_zero
    expect(mul_zero(r1)).toBe(true)

    // mul_one
    expect(mul_one(r1)).toBe(true)

    // mul_comm
    expect(mul_comm(r1, r2)).toBe(true)

    // mul_assoc
    expect(mul_assoc(r1, r2, r3)).toBe(true)

    // mul_add (distributivity)
    expect(mul_add(r1, r2, r3)).toBe(true)
  })

  it('should satisfy division/inverse laws', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(2n, 3n)

    expect(div_mul_cancel(r1, r2)).toBe(true)
    expect(inv_inv(r1)).toBe(true)
  })

  it('should satisfy negation laws', () => {
    const r = ratMk(1n, 2n)
    expect(neg_neg(r)).toBe(true)
  })

  it('should satisfy order laws', () => {
    const r1 = ratMk(1n, 2n)
    const r2 = ratMk(1n, 3n)
    const r3 = ratMk(3n, 4n)

    expect(le_refl(r1)).toBe(true)
    expect(le_trans(r1, r2, r3)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runRatTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
