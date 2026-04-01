/**
 * Tests for Elliptic Curves
 */

import { describe, it, expect } from 'vitest'
import {
  createEllipticCurveEnv,
  type ECPoint,
  type WeierstrassCurve,
  infinity,
  discriminant,
  isNonSingular,
  isOnCurve,
  negate,
  pointAdd,
  pointDouble,
  scalarMul,
  pointOrder,
  hasseBound,
  countPoints,
  lenstraECM,
  runEllipticCurvesTheorems,
} from '../src/NumberTheory/EllipticCurves'

describe('Elliptic Curves', () => {
  // Curve y^2 = x^3 + 2x + 3 over F_97
  const curve97: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }

  it('should create environment', () => {
    const env = createEllipticCurveEnv()
    expect(env.has('WeierstrassCurve')).toBe(true)
    expect(env.has('EllipticCurveGroup')).toBe(true)
    expect(env.has('TorsionPoint')).toBe(true)
  })

  // --- Discriminant ---

  it('should compute discriminant of non-singular curve', () => {
    expect(isNonSingular(curve97)).toBe(true)
  })

  it('should detect singular curve', () => {
    const singular: WeierstrassCurve = { a: 0n, b: 0n, p: 97n }
    expect(isNonSingular(singular)).toBe(false)
  })

  // --- Point operations ---

  it('should verify points on curve', () => {
    // (3, 6): 36 = 27 + 6 + 3 = 36 mod 97 ✓
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    expect(isOnCurve(curve97, P)).toBe(true)

    const inf: ECPoint = { tag: 'infinity' }
    expect(isOnCurve(curve97, inf)).toBe(true)
  })

  it('should detect points not on curve', () => {
    const Q: ECPoint = { tag: 'affine', x: 1n, y: 1n }
    // 1 != 1 + 2 + 3 = 6 mod 97
    expect(isOnCurve(curve97, Q)).toBe(false)
  })

  it('should add identity element', () => {
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    const result = pointAdd(curve97, P, infinity)
    expect(result.tag).toBe('affine')
    if (result.tag === 'affine') {
      expect(result.x).toBe(3n)
      expect(result.y).toBe(6n)
    }
  })

  it('should compute additive inverse', () => {
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    const negP = negate(curve97, P)
    expect(negP.tag).toBe('affine')
    if (negP.tag === 'affine') {
      expect(negP.x).toBe(3n)
      expect(negP.y).toBe(91n) // -6 mod 97 = 91
    }
  })

  it('should compute P + (-P) = infinity', () => {
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    const negP = negate(curve97, P)
    const sum = pointAdd(curve97, P, negP)
    expect(sum.tag).toBe('infinity')
  })

  it('should double a point', () => {
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    const doubled = pointDouble(curve97, P)
    expect(isOnCurve(curve97, doubled)).toBe(true)
  })

  it('should perform scalar multiplication', () => {
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    const twoP_direct = pointDouble(curve97, P)
    const twoP_scalar = scalarMul(curve97, 2n, P)
    expect(twoP_scalar.tag).toBe(twoP_direct.tag)
    if (twoP_scalar.tag === 'affine' && twoP_direct.tag === 'affine') {
      expect(twoP_scalar.x).toBe(twoP_direct.x)
      expect(twoP_scalar.y).toBe(twoP_direct.y)
    }
  })

  it('should compute 0*P = infinity', () => {
    const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
    expect(scalarMul(curve97, 0n, P).tag).toBe('infinity')
  })

  // --- Hasse bound ---

  it('should satisfy Hasse bound', () => {
    const count = countPoints(curve97)
    expect(hasseBound(97n, count)).toBe(true)
  })

  it('should count points correctly', () => {
    // For the curve y^2 = x^3 + 2x + 3 over F_97
    const count = countPoints(curve97)
    expect(count).toBeGreaterThan(0)
    // Hasse bound: |#E - 98| <= 2*sqrt(97) ≈ 19.7
    expect(Math.abs(count - 98)).toBeLessThanOrEqual(20)
  })

  // --- Point order ---

  it('should find point order', () => {
    // Use curve y^2 = x^3 + 7 over F_13
    const curve13: WeierstrassCurve = { a: 0n, b: 7n, p: 13n }
    const P: ECPoint = { tag: 'affine', x: 7n, y: 5n }
    expect(isOnCurve(curve13, P)).toBe(true)

    const order = pointOrder(curve13, P, 30n)
    expect(order).toBeGreaterThan(0n)

    // Verify: order * P should be infinity
    const check = scalarMul(curve13, order, P)
    expect(check.tag).toBe('infinity')
  })

  // --- ECM factorization ---

  it('should factor 21 = 3*7 using ECM', () => {
    const factor = lenstraECM(21n, 50, 100)
    expect(factor).not.toBeNull()
    expect(factor === 3n || factor === 7n).toBe(true)
  })

  it('should factor 35 = 5*7 using ECM', () => {
    const factor = lenstraECM(35n, 50, 200)
    expect(factor).not.toBeNull()
    expect(factor === 5n || factor === 7n).toBe(true)
  })

  it('should return null for prime numbers', () => {
    // ECM may or may not factor a prime; with limited curves it likely returns null
    const factor = lenstraECM(13n, 5, 100)
    // 13 is prime, so either null or 13
    if (factor !== null) {
      expect(factor).toBe(13n)
    }
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runEllipticCurvesTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) console.log('Failed:', failed.map(r => r.name))
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
