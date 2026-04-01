/**
 * Tests for RingTheory.Localization (inspired by mathlib4's RingTheory.Localization.*)
 */

import { describe, it, expect } from 'vitest'
import {
  // Environment
  createLocalizationEnv,

  // Type
  LocalizedElement,

  // Construction
  localizedElement,
  localizeFromRing,

  // Arithmetic
  localizeAdd,
  localizeMul,
  localizeNeg,
  localizeSub,
  localizeInv,

  // Comparison
  localizeEq,

  // Unit checking
  isUnit,

  // Norm
  localizeNorm,

  // Fraction field
  fractionField,
  rationalsFromInts,

  // Theorems
  runLocalizationTheorems,
} from '../src/RingTheory/Localization.lean'

describe('RingTheory.Localization', () => {

  // ============================================================================
  // Environment
  // ============================================================================

  describe('createLocalizationEnv', () => {
    it('should create environment with all axioms', () => {
      const env = createLocalizationEnv()
      expect(env.has('LocalizedRing')).toBe(true)
      expect(env.has('LocalizationMap')).toBe(true)
      expect(env.has('FractionField')).toBe(true)
      expect(env.has('IsUnit')).toBe(true)
    })
  })

  // ============================================================================
  // Localized Element Construction
  // ============================================================================

  describe('localizedElement', () => {
    it('creates and reduces a fraction: 6/4 => 3/2', () => {
      const el = localizedElement(6, 4)
      expect(el.numerator).toBe(3)
      expect(el.denominator).toBe(2)
    })

    it('normalizes negative denominator: 3/(-4) => -3/4', () => {
      const el = localizedElement(3, -4)
      expect(el.numerator).toBe(-3)
      expect(el.denominator).toBe(4)
    })

    it('normalizes zero element: 0/5 => 0/1', () => {
      const el = localizedElement(0, 5)
      expect(el.numerator).toBe(0)
      expect(el.denominator).toBe(1)
    })

    it('creates element 1/1', () => {
      const el = localizedElement(1, 1)
      expect(el.numerator).toBe(1)
      expect(el.denominator).toBe(1)
    })

    it('creates fully reduced negative fraction: -6/4 => -3/2', () => {
      const el = localizedElement(-6, 4)
      expect(el.numerator).toBe(-3)
      expect(el.denominator).toBe(2)
    })

    it('throws on zero denominator', () => {
      expect(() => localizedElement(1, 0)).toThrow('Denominator cannot be zero')
    })

    it('creates localized element with modulus', () => {
      const el = localizedElement(7, 3, 5)
      // 7 mod 5 = 2, 3 mod 5 = 3, gcd(2,3)=1, inv(1)=1
      expect(el.numerator).toBe(2)
      expect(el.denominator).toBe(3)
    })

    it('throws on zero denominator with modulus', () => {
      expect(() => localizedElement(1, 5, 5)).toThrow('Denominator cannot be zero in localization')
    })
  })

  describe('localizeFromRing', () => {
    it('creates n/1 from ring element n', () => {
      const el = localizeFromRing(5)
      expect(el.numerator).toBe(5)
      expect(el.denominator).toBe(1)
    })

    it('creates 0/1 from zero', () => {
      const el = localizeFromRing(0)
      expect(el.numerator).toBe(0)
      expect(el.denominator).toBe(1)
    })

    it('respects modulus', () => {
      const el = localizeFromRing(7, 5)
      expect(el.numerator).toBe(2)
      expect(el.denominator).toBe(1)
    })
  })

  // ============================================================================
  // Localized Element Arithmetic
  // ============================================================================

  describe('localizeAdd', () => {
    it('adds 1/2 + 1/3 = 5/6', () => {
      const a = localizedElement(1, 2)
      const b = localizedElement(1, 3)
      const sum = localizeAdd(a, b)
      expect(sum.numerator).toBe(5)
      expect(sum.denominator).toBe(6)
    })

    it('adds fractions with same denominator', () => {
      const a = localizedElement(1, 4)
      const b = localizedElement(2, 4)
      const sum = localizeAdd(a, b)
      expect(sum.numerator).toBe(3)
      expect(sum.denominator).toBe(4)
    })

    it('adds zero element', () => {
      const a = localizedElement(3, 5)
      const zero = localizedElement(0, 1)
      const sum = localizeAdd(a, zero)
      expect(sum.numerator).toBe(3)
      expect(sum.denominator).toBe(5)
    })

    it('adds with modulus', () => {
      // 1/2 + 1/3 in Z/5Z: 5/6 => 0/1 mod 5
      const a = localizedElement(1, 2, 5)
      const b = localizedElement(1, 3, 5)
      const sum = localizeAdd(a, b, 5)
      expect(sum.numerator).toBe(0)
      expect(sum.denominator).toBe(1)
    })
  })

  describe('localizeMul', () => {
    it('multiplies 2/3 * 3/4 = 1/2', () => {
      const a = localizedElement(2, 3)
      const b = localizedElement(3, 4)
      const prod = localizeMul(a, b)
      expect(prod.numerator).toBe(1)
      expect(prod.denominator).toBe(2)
    })

    it('multiplies by zero', () => {
      const a = localizedElement(3, 5)
      const zero = localizedElement(0, 1)
      const prod = localizeMul(a, zero)
      expect(prod.numerator).toBe(0)
      expect(prod.denominator).toBe(1)
    })

    it('multiplies by identity 1/1', () => {
      const a = localizedElement(3, 5)
      const one = localizedElement(1, 1)
      const prod = localizeMul(a, one)
      expect(prod.numerator).toBe(3)
      expect(prod.denominator).toBe(5)
    })

    it('multiplies with modulus', () => {
      // 2/3 * 3/4 in Z/5Z => 6/12 => 1/2 mod 5
      const a = localizedElement(2, 3, 5)
      const b = localizedElement(3, 4, 5)
      const prod = localizeMul(a, b, 5)
      expect(prod.numerator).toBe(1)
      expect(prod.denominator).toBe(2)
    })
  })

  describe('localizeNeg', () => {
    it('negates 3/4 => -3/4', () => {
      const a = localizedElement(3, 4)
      const neg = localizeNeg(a)
      expect(neg.numerator).toBe(-3)
      expect(neg.denominator).toBe(4)
    })

    it('negates negative fraction', () => {
      const a = localizedElement(-3, 4)
      const neg = localizeNeg(a)
      expect(neg.numerator).toBe(3)
      expect(neg.denominator).toBe(4)
    })

    it('negates zero', () => {
      const zero = localizedElement(0, 1)
      const neg = localizeNeg(zero)
      // localizedElement(-0, 1): sign=1, absNum = -0*1 = -0 = 0, absDen = 1
      // In JavaScript, -0 === 0 is true with == but not Object.is
      expect(neg.numerator).toBe(0)
      expect(neg.denominator).toBe(1)
    })

    it('negates with modulus', () => {
      const a = localizedElement(2, 3, 5)
      const neg = localizeNeg(a, 5)
      // localizeNeg computes n - modOp(num, n) = 5 - 2 = 3, denominator 3
      // Then localizedElement(3, 3, 5): gcd(3,3)=3, inv(3,5)=2
      // numerator = 3*2 = 6 mod 5 = 1, denominator = 3*2 = 6 mod 5 = 1
      expect(neg.numerator).toBe(1)
      expect(neg.denominator).toBe(1)
    })
  })

  describe('localizeSub', () => {
    it('subtracts 3/4 - 1/4 = 1/2', () => {
      const a = localizedElement(3, 4)
      const b = localizedElement(1, 4)
      const diff = localizeSub(a, b)
      expect(diff.numerator).toBe(1)
      expect(diff.denominator).toBe(2)
    })

    it('subtracting from itself gives zero', () => {
      const a = localizedElement(3, 5)
      const diff = localizeSub(a, a)
      expect(diff.numerator).toBe(0)
      expect(diff.denominator).toBe(1)
    })
  })

  describe('localizeInv', () => {
    it('inverts 3/4 => 4/3', () => {
      const a = localizedElement(3, 4)
      const inv = localizeInv(a)
      expect(inv).not.toBeNull()
      expect(inv!.numerator).toBe(4)
      expect(inv!.denominator).toBe(3)
    })

    it('inverts inverse gives back original: (3/7)^-1^-1 = 3/7', () => {
      const a = localizedElement(3, 7)
      const inv = localizeInv(a)
      expect(inv).not.toBeNull()
      const invInv = localizeInv(inv!)
      expect(invInv).not.toBeNull()
      expect(localizeEq(invInv!, a)).toBe(true)
    })

    it('returns null for zero element', () => {
      const zero = localizedElement(0, 1)
      expect(localizeInv(zero)).toBeNull()
    })

    it('inverts with modulus', () => {
      const a = localizedElement(2, 3, 5)
      const inv = localizeInv(a, 5)
      expect(inv).not.toBeNull()
    })
  })

  // ============================================================================
  // Comparison
  // ============================================================================

  describe('localizeEq', () => {
    it('recognizes 2/4 = 1/2', () => {
      const a = localizedElement(2, 4)
      const b = localizedElement(1, 2)
      expect(localizeEq(a, b)).toBe(true)
    })

    it('recognizes 1/2 != 1/3', () => {
      const a = localizedElement(1, 2)
      const b = localizedElement(1, 3)
      expect(localizeEq(a, b)).toBe(false)
    })

    it('recognizes identity equality', () => {
      const a = localizedElement(3, 5)
      expect(localizeEq(a, a)).toBe(true)
    })

    it('compares with modulus', () => {
      const a = localizedElement(2, 4, 5)
      const b = localizedElement(3, 6, 5)
      expect(localizeEq(a, b, 5)).toBe(true)
    })
  })

  // ============================================================================
  // Unit Checking
  // ============================================================================

  describe('isUnit', () => {
    it('3 is a unit in Z/7Z', () => {
      expect(isUnit(3, 7)).toBe(true)
    })

    it('2 is not a unit in Z/4Z', () => {
      expect(isUnit(2, 4)).toBe(false)
    })

    it('1 is always a unit', () => {
      expect(isUnit(1, 7)).toBe(true)
      expect(isUnit(1, 12)).toBe(true)
    })

    it('0 is never a unit', () => {
      expect(isUnit(0, 7)).toBe(false)
      expect(isUnit(0, 12)).toBe(false)
    })

    it('returns false for modulus <= 1', () => {
      expect(isUnit(1, 1)).toBe(false)
      expect(isUnit(1, 0)).toBe(false)
    })
  })

  // ============================================================================
  // Norm
  // ============================================================================

  describe('localizeNorm', () => {
    it('computes norm as |num * den|', () => {
      const a = localizedElement(3, 5)
      expect(localizeNorm(a)).toBe(15)
    })

    it('norm of zero is 0', () => {
      const zero = localizedElement(0, 1)
      expect(localizeNorm(zero)).toBe(0)
    })

    it('norm of 1/1 is 1', () => {
      const one = localizedElement(1, 1)
      expect(localizeNorm(one)).toBe(1)
    })
  })

  // ============================================================================
  // Fraction Field
  // ============================================================================

  describe('fractionField', () => {
    it('fraction field of Z/5Z is non-empty', () => {
      const ff = fractionField(5)
      expect(ff.length).toBeGreaterThan(0)
      // Contains 0/1 and 1/1 at minimum
      expect(ff.some(e => e.numerator === 0 && e.denominator === 1)).toBe(true)
      expect(ff.some(e => e.numerator === 1 && e.denominator === 1)).toBe(true)
    })

    it('fraction field of Z/3Z is non-empty', () => {
      const ff = fractionField(3)
      expect(ff.length).toBeGreaterThan(0)
    })

    it('fraction field of Z/7Z is non-empty', () => {
      const ff = fractionField(7)
      expect(ff.length).toBeGreaterThan(0)
    })

    it('returns empty for modulus <= 1', () => {
      expect(fractionField(1)).toEqual([])
      expect(fractionField(0)).toEqual([])
    })
  })

  describe('rationalsFromInts', () => {
    it('maps integer n to n/1', () => {
      const r = rationalsFromInts(7)
      expect(r.numerator).toBe(7)
      expect(r.denominator).toBe(1)
    })

    it('maps zero to 0/1', () => {
      const r = rationalsFromInts(0)
      expect(r.numerator).toBe(0)
      expect(r.denominator).toBe(1)
    })

    it('maps negative integers', () => {
      const r = rationalsFromInts(-5)
      expect(r.numerator).toBe(-5)
      expect(r.denominator).toBe(1)
    })
  })

  // ============================================================================
  // Theorem Runner
  // ============================================================================

  describe('runLocalizationTheorems', () => {
    it('should pass all theorem tests', () => {
      const results = runLocalizationTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result).toBe(true)
      }
    })
  })
})
