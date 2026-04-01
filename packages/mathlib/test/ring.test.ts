/**
 * Tests for Ring Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createRingEnv,
  intRing,
  modRing,
  polyRing,
  polyEval,
  polyDegree,
  ringAddZero,
  ringAddComm,
  ringAddAssoc,
  ringMulOne,
  ringMulAssoc,
  ringMulComm,
  ringDistrib,
  ringNegAdd,
  ringZeroMul,
  runRingTheorems
} from '../src/Algebra/Ring'

describe('Ring Theory', () => {
  it('should create environment', () => {
    const env = createRingEnv()
    expect(env.has('Ring')).toBe(true)
    expect(env.has('Ideal')).toBe(true)
  })

  it('should perform integer ring operations', () => {
    expect(intRing.add(3, 4)).toBe(7)
    expect(intRing.mul(3, 4)).toBe(12)
    expect(intRing.neg(5)).toBe(-5)
    expect(intRing.eq(3, 3)).toBe(true)
  })

  it('should perform modular ring operations', () => {
    const z5 = modRing(5)
    expect(z5.add(3, 4)).toBe(2) // 7 mod 5 = 2
    expect(z5.mul(3, 4)).toBe(2) // 12 mod 5 = 2
    expect(z5.neg(3)).toBe(2) // -3 mod 5 = 2
  })

  it('should perform polynomial operations', () => {
    const p1 = [1, 2] // 1 + 2x
    const p2 = [3, 4] // 3 + 4x
    expect(polyRing.add(p1, p2)).toEqual([4, 6])
    // (1 + 2x)(3 + 4x) = 3 + 10x + 8x²
    expect(polyRing.mul(p1, p2)).toEqual([3, 10, 8])
  })

  it('should evaluate polynomials', () => {
    const p = [1, 2, 3] // 1 + 2x + 3x²
    expect(polyEval(p, 0)).toBe(1)
    expect(polyEval(p, 1)).toBe(6)
    expect(polyEval(p, 2)).toBe(17)
  })

  it('should compute polynomial degree', () => {
    expect(polyDegree([1])).toBe(0)
    expect(polyDegree([1, 2])).toBe(1)
    expect(polyDegree([1, 2, 3])).toBe(2)
  })

  it('should satisfy integer ring laws', () => {
    expect(ringAddZero(intRing, 42)).toBe(true)
    expect(ringAddComm(intRing, 3, 7)).toBe(true)
    expect(ringAddAssoc(intRing, 2, 3, 5)).toBe(true)
    expect(ringMulOne(intRing, 42)).toBe(true)
    expect(ringMulAssoc(intRing, 2, 3, 5)).toBe(true)
    expect(ringMulComm(intRing, 3, 7)).toBe(true)
    expect(ringDistrib(intRing, 2, 3, 5)).toBe(true)
    expect(ringNegAdd(intRing, 42)).toBe(true)
    expect(ringZeroMul(intRing, 42)).toBe(true)
  })

  it('should satisfy modular ring laws', () => {
    const z5 = modRing(5)
    expect(ringAddZero(z5, 3)).toBe(true)
    expect(ringMulOne(z5, 3)).toBe(true)
    expect(ringDistrib(z5, 2, 3, 4)).toBe(true)
  })

  it('should satisfy polynomial ring laws', () => {
    const p1 = [1, 2]
    const p2 = [3, 4]
    const p3 = [5, 6]
    expect(ringAddZero(polyRing, p1)).toBe(true)
    expect(ringAddComm(polyRing, p1, p2)).toBe(true)
    expect(ringMulOne(polyRing, p1)).toBe(true)
    expect(ringMulAssoc(polyRing, p1, p2, p3)).toBe(true)
    expect(ringDistrib(polyRing, p1, p2, p3)).toBe(true)
  })

  it('should pass all ring theorem tests', () => {
    const results = runRingTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
