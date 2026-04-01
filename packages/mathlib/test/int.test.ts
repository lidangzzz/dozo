/**
 * Tests for Int operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createIntEnv,
  intZero,
  intOne,
  intNeg,
  intAdd,
  intSub,
  intMul,
  intDiv,
  intMod,
  intAbs,
  intCompare,
  intLe,
  intLt,
  intEq,
  runIntTheorems
} from '../src/Data/Int'

describe('Int operations', () => {
  it('should create environment with Int definitions', () => {
    const env = createIntEnv()
    expect(env.has('Int')).toBe(true)
    expect(env.has('Int.zero')).toBe(true)
    expect(env.has('Int.one')).toBe(true)
    expect(env.has('Int.neg')).toBe(true)
    expect(env.has('Int.add')).toBe(true)
    expect(env.has('Int.sub')).toBe(true)
    expect(env.has('Int.mul')).toBe(true)
    expect(env.has('Int.div')).toBe(true)
    expect(env.has('Int.mod')).toBe(true)
  })

  it('should compute negation correctly', () => {
    expect(intNeg(0)).toBe(0)
    expect(intNeg(5)).toBe(-5)
    expect(intNeg(-5)).toBe(5)
  })

  it('should compute addition correctly', () => {
    expect(intAdd(0, 0)).toBe(0)
    expect(intAdd(5, 3)).toBe(8)
    expect(intAdd(-5, 3)).toBe(-2)
    expect(intAdd(5, -3)).toBe(2)
    expect(intAdd(-5, -3)).toBe(-8)
  })

  it('should compute subtraction correctly', () => {
    expect(intSub(0, 0)).toBe(0)
    expect(intSub(5, 3)).toBe(2)
    expect(intSub(-5, 3)).toBe(-8)
    expect(intSub(5, -3)).toBe(8)
    expect(intSub(-5, -3)).toBe(-2)
  })

  it('should compute multiplication correctly', () => {
    expect(intMul(0, 5)).toBe(0)
    expect(intMul(5, 0)).toBe(0)
    expect(intMul(5, 3)).toBe(15)
    expect(intMul(-5, 3)).toBe(-15)
    expect(intMul(5, -3)).toBe(-15)
    expect(intMul(-5, -3)).toBe(15)
  })

  it('should compute division correctly', () => {
    expect(intDiv(10, 2)).toBe(5)
    expect(intDiv(-10, 2)).toBe(-5)
    expect(intDiv(10, -2)).toBe(-5)
    expect(intDiv(-10, -2)).toBe(5)
    expect(intDiv(7, 2)).toBe(3)
    expect(() => intDiv(5, 0)).toThrow('Division by zero')
  })

  it('should compute modulo correctly', () => {
    expect(intMod(7, 3)).toBe(1)
    expect(intMod(-7, 3)).toBe(-1)
    expect(intMod(7, -3)).toBe(1)
    expect(() => intMod(5, 0)).toThrow('Modulo by zero')
  })

  it('should compute absolute value correctly', () => {
    expect(intAbs(0)).toBe(0)
    expect(intAbs(5)).toBe(5)
    expect(intAbs(-5)).toBe(5)
  })

  it('should compare integers correctly', () => {
    expect(intCompare(1, 2)).toBe(-1)
    expect(intCompare(2, 2)).toBe(0)
    expect(intCompare(3, 2)).toBe(1)
    expect(intCompare(-1, 1)).toBe(-1)
  })

  it('should compute le and lt correctly', () => {
    expect(intLe(1, 2)).toBe(true)
    expect(intLe(2, 2)).toBe(true)
    expect(intLe(3, 2)).toBe(false)
    expect(intLt(1, 2)).toBe(true)
    expect(intLt(2, 2)).toBe(false)
  })

  it('should pass all theorem tests', () => {
    const results = runIntTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
