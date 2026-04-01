/**
 * Tests for Nat operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createNatEnv,
  natFromNumber,
  natToNumber,
  natAdd,
  natMul,
  isZero,
  isSucc,
  getSuccPred,
  natEq,
  natPred,
  natSub,
  natPow,
  runNatTheorems,
  zero,
  one,
  two,
  three,
  five,
  ten,
  hundred
} from '../src/Data/Nat'

describe('Nat operations', () => {
  it('should create environment with Nat definitions', () => {
    const env = createNatEnv()
    expect(env.has('Nat')).toBe(true)
    expect(env.has('zero')).toBe(true)
    expect(env.has('succ')).toBe(true)
    expect(env.has('add')).toBe(true)
    expect(env.has('mul')).toBe(true)
    expect(env.has('pred')).toBe(true)
    expect(env.has('sub')).toBe(true)
    expect(env.has('pow')).toBe(true)
    expect(env.has('LE')).toBe(true)
    expect(env.has('LT')).toBe(true)
  })

  it('should check zero and succ correctly', () => {
    expect(isZero(zero)).toBe(true)
    expect(isZero(one)).toBe(false)
    expect(isSucc(one)).toBe(true)
    expect(getSuccPred(one)).toEqual(zero)
    expect(getSuccPred(two)).toEqual(one)
  })

  it('should convert numbers to and from Nat', () => {
    expect(natToNumber(zero)).toBe(0)
    expect(natToNumber(one)).toBe(1)
    expect(natToNumber(two)).toBe(2)
    expect(natToNumber(hundred)).toBe(100)
  })

  it('should add Nats correctly', () => {
    expect(natAdd(zero, zero)).toEqual(zero)
    expect(natAdd(zero, one)).toEqual(one)
    expect(natAdd(one, zero)).toEqual(one)
    expect(natAdd(one, one)).toEqual(two)
    expect(natAdd(two, three)).toEqual(natFromNumber(5))
    expect(natAdd(ten, hundred)).toEqual(natFromNumber(110))
  })

  it('should multiply Nats correctly', () => {
    expect(natMul(zero, one)).toEqual(zero)
    expect(natMul(one, one)).toEqual(one)
    expect(natMul(two, three)).toEqual(natFromNumber(6))
    expect(natMul(three, five)).toEqual(natFromNumber(15))
    expect(natMul(ten, hundred)).toEqual(natFromNumber(1000))
  })

  it('should compare Nats correctly', () => {
    expect(natEq(zero, zero)).toBe(true)
    expect(natEq(one, one)).toBe(true)
    expect(natEq(two, three)).toBe(false)
    expect(natEq(three, five)).toBe(false)
  })

  it('should compute predecessor correctly', () => {
    expect(natPred(one)).toEqual(zero)
    expect(natPred(three)).toEqual(two)
  })

  it('should subtract Nats correctly', () => {
    expect(natSub(three, zero)).toEqual(three)
    expect(natSub(ten, five)).toEqual(natFromNumber(5))
    expect(natSub(five, zero)).toEqual(five)
  })

  it('should compute power correctly', () => {
    expect(natPow(two, natFromNumber(0))).toEqual(one)
    expect(natPow(ten, natFromNumber(0))).toEqual(one)
    expect(natPow(two, ten)).toEqual(natFromNumber(1024))
  })

  it('should pass all theorem tests', () => {
    const results = runNatTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
