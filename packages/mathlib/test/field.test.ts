/**
 * Tests for Field Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFieldEnv,
  realField,
  complexField,
  finiteField,
  quadraticRoots,
  fieldMulInv,
  fieldNoZeroDivisors,
  fieldMulComm,
  fieldDistrib,
  runFieldTheorems
} from '../src/Algebra/Field'

describe('Field Theory', () => {
  it('should create environment', () => {
    const env = createFieldEnv()
    expect(env.has('Field')).toBe(true)
    expect(env.has('FieldExtension')).toBe(true)
  })

  it('should perform real field operations', () => {
    expect(realField.add(3, 4)).toBe(7)
    expect(realField.mul(3, 4)).toBe(12)
    expect(realField.neg(5)).toBe(-5)
    expect(realField.inv(2)).toBe(0.5)
    expect(realField.inv(0)).toBeNull()
  })

  it('should perform complex field operations', () => {
    const a = { re: 1, im: 2 }
    const b = { re: 3, im: 4 }

    // (1+2i) + (3+4i) = 4+6i
    const sum = complexField.add(a, b)
    expect(sum.re).toBe(4)
    expect(sum.im).toBe(6)

    // (1+2i) * (3+4i) = -5+10i
    const prod = complexField.mul(a, b)
    expect(prod.re).toBe(-5)
    expect(prod.im).toBe(10)

    // 1/(1+2i) = (1-2i)/5 = 0.2-0.4i
    const inv = complexField.inv(a)
    expect(inv!.re).toBeCloseTo(0.2)
    expect(inv!.im).toBeCloseTo(-0.4)
  })

  it('should perform finite field operations', () => {
    const f7 = finiteField(7)
    expect(f7.add(3, 5)).toBe(1) // 8 mod 7 = 1
    expect(f7.mul(3, 5)).toBe(1) // 15 mod 7 = 1
    expect(f7.neg(3)).toBe(4) // -3 mod 7 = 4

    // 3 * 5 = 1 in Z7, so 5 is inverse of 3
    const inv3 = f7.inv(3)
    expect(inv3).toBe(5)

    // 2 * 4 = 1 in Z7, so 4 is inverse of 2
    const inv2 = f7.inv(2)
    expect(inv2).toBe(4)
  })

  it('should find quadratic roots', () => {
    // x² - 3x + 2 = (x-1)(x-2)
    const roots1 = quadraticRoots(1, -3, 2)
    expect(roots1.length).toBe(2)
    expect(roots1.every(r => Math.abs(r.im) < 1e-10)).toBe(true)

    // x² + 1 = 0 has complex roots ±i
    const roots2 = quadraticRoots(1, 0, 1)
    expect(roots2.length).toBe(2)
    expect(roots2.every(r => Math.abs(r.re) < 1e-10)).toBe(true)
    expect(roots2.every(r => Math.abs(r.im) > 0.9)).toBe(true)
  })

  it('should satisfy field properties for reals', () => {
    expect(fieldMulInv(realField, 2)).toBe(true)
    expect(fieldNoZeroDivisors(realField, 2, 3)).toBe(true)
    expect(fieldMulComm(realField, 2, 3)).toBe(true)
    expect(fieldDistrib(realField, 2, 3, 4)).toBe(true)
  })

  it('should satisfy field properties for complex numbers', () => {
    const a = { re: 1, im: 2 }
    const b = { re: 3, im: 4 }
    const c = { re: 5, im: -1 }

    expect(fieldMulInv(complexField, a)).toBe(true)
    expect(fieldMulComm(complexField, a, b)).toBe(true)
    expect(fieldDistrib(complexField, a, b, c)).toBe(true)
  })

  it('should satisfy field properties for finite field', () => {
    const f7 = finiteField(7)

    expect(fieldMulInv(f7, 3)).toBe(true)
    expect(fieldNoZeroDivisors(f7, 2, 3)).toBe(true)
    expect(fieldMulComm(f7, 2, 3)).toBe(true)
    expect(fieldDistrib(f7, 2, 3, 4)).toBe(true)
  })

  it('should pass all field theorem tests', () => {
    const results = runFieldTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
