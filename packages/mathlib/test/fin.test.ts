/**
 * Tests for Fin operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFinEnv,
  finMk,
  finVal,
  finBound,
  finAdd,
  finSub,
  finMul,
  finNeg,
  finCompare,
  finEq,
  finLe,
  finLt,
  finSucc,
  finPred,
  finLast,
  finRange,
  runFinTheorems
} from '../src/Data/Fin'

describe('Fin operations', () => {
  it('should create environment with Fin definitions', () => {
    const env = createFinEnv()
    expect(env.has('Fin')).toBe(true)
    expect(env.has('Fin.mk')).toBe(true)
    expect(env.has('Fin.val')).toBe(true)
  })

  it('should create Fin values with bounds', () => {
    const f = finMk(5, 3)
    expect(finVal(f)).toBe(3)
    expect(finBound(f)).toBe(5)

    expect(() => finMk(5, 5)).toThrow()
    expect(() => finMk(5, -1)).toThrow()
  })

  it('should add Fin values', () => {
    const f1 = finMk(5, 2)
    const f2 = finMk(5, 3)
    const sum = finAdd(f1, f2)
    expect(finVal(sum)).toBe(0) // (2 + 3) % 5 = 0
    expect(finBound(sum)).toBe(5)
  })

  it('should subtract Fin values', () => {
    const f1 = finMk(5, 2)
    const f2 = finMk(5, 4)
    const diff = finSub(f1, f2)
    expect(finVal(diff)).toBe(3) // (2 - 4 + 5) % 5 = 3
  })

  it('should multiply Fin values', () => {
    const f1 = finMk(7, 3)
    const f2 = finMk(7, 4)
    const prod = finMul(f1, f2)
    expect(finVal(prod)).toBe(5) // (3 * 4) % 7 = 5
  })

  it('should negate Fin values', () => {
    const f = finMk(5, 2)
    const neg = finNeg(f)
    expect(finVal(neg)).toBe(3) // -2 mod 5 = 3

    const zero = finMk(5, 0)
    expect(finVal(finNeg(zero))).toBe(0)
  })

  it('should compare Fin values', () => {
    const f1 = finMk(5, 2)
    const f2 = finMk(5, 3)
    const f3 = finMk(5, 2)

    expect(finCompare(f1, f2)).toBe(-1)
    expect(finCompare(f2, f1)).toBe(1)
    expect(finCompare(f1, f3)).toBe(0)

    expect(finLe(f1, f2)).toBe(true)
    expect(finLe(f2, f1)).toBe(false)
    expect(finLe(f1, f3)).toBe(true)

    expect(finLt(f1, f2)).toBe(true)
    expect(finLt(f1, f3)).toBe(false)

    expect(finEq(f1, f3)).toBe(true)
    expect(finEq(f1, f2)).toBe(false)
  })

  it('should compute successor and predecessor', () => {
    const f = finMk(5, 2)
    expect(finVal(finSucc(f))).toBe(3)

    expect(() => finSucc(finMk(5, 4))).toThrow()
    expect(() => finPred(finMk(5, 0))).toThrow()
    expect(finVal(finPred(f))).toBe(1)
  })

  it('should compute last element', () => {
    const last = finLast(5)
    expect(finVal(last)).toBe(4)
    expect(finBound(last)).toBe(5)
  })

  it('should generate range', () => {
    const range = finRange(5)
    expect(range.length).toBe(5)
    for (let i = 0; i < 5; i++) {
      expect(finVal(range[i])).toBe(i)
      expect(finBound(range[i])).toBe(5)
    }
  })

  it('should pass all theorem tests', () => {
    const results = runFinTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
