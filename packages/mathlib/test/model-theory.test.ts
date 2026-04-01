/**
 * Tests for Model Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createModelTheoryEnv,
  evaluateFormula,
  isIsomorphism,
  compactnessCheck,
  lowenheimSkolemCheck,
} from '../src/Logic/ModelTheory'

describe('Model Theory', () => {
  it('should create environment with axioms', () => {
    const env = createModelTheoryEnv()
    expect(env.has('Structure')).toBe(true)
    expect(env.has('Formula')).toBe(true)
    expect(env.has('Theory')).toBe(true)
  })

  describe('Formula Evaluation', () => {
    it('should evaluate equality', () => {
      const s = new Map([['x', 3], ['y', 3]])
      expect(evaluateFormula(s, 'x = y')).toBe(true)
    })

    it('should evaluate inequality', () => {
      const s = new Map([['x', 3], ['y', 5]])
      expect(evaluateFormula(s, 'x = y')).toBe(false)
    })

    it('should evaluate less-than', () => {
      const s = new Map([['x', 3], ['y', 5]])
      expect(evaluateFormula(s, 'x < y')).toBe(true)
    })

    it('should evaluate greater-than', () => {
      const s = new Map([['x', 5], ['y', 3]])
      expect(evaluateFormula(s, 'x > y')).toBe(true)
    })

    it('should evaluate conjunction', () => {
      const s = new Map([['x', 3], ['y', 5]])
      expect(evaluateFormula(s, 'x < y & y > x')).toBe(true)
    })

    it('should evaluate disjunction', () => {
      const s = new Map([['x', 5], ['y', 3]])
      expect(evaluateFormula(s, 'x < y | x > y')).toBe(true)
    })

    it('should evaluate negation', () => {
      const s = new Map([['x', 3], ['y', 5]])
      expect(evaluateFormula(s, '~(x > y)')).toBe(true)
    })

    it('should evaluate arithmetic: addition', () => {
      const s = new Map([['x', 3], ['y', 2]])
      expect(evaluateFormula(s, 'x + y = 5')).toBe(true)
    })

    it('should evaluate arithmetic: multiplication', () => {
      const s = new Map([['x', 3], ['y', 4]])
      expect(evaluateFormula(s, 'x * y = 12')).toBe(true)
    })

    it('should evaluate complex formula', () => {
      const s = new Map([['x', 2], ['y', 3], ['z', 6]])
      expect(evaluateFormula(s, 'x * y = z')).toBe(true)
    })

    it('should handle literal numbers in formulas', () => {
      const s = new Map([['x', 5]])
      expect(evaluateFormula(s, 'x = 5')).toBe(true)
      expect(evaluateFormula(s, 'x > 3')).toBe(true)
    })
  })

  describe('Isomorphism', () => {
    it('should identify isomorphic structures (same values)', () => {
      const s1 = new Map([['a', 1], ['b', 2]])
      const s2 = new Map([['x', 1], ['y', 2]])
      expect(isIsomorphism(s1, s2)).toBe(true)
    })

    it('should reject non-isomorphic structures (different sizes)', () => {
      const s1 = new Map([['a', 1]])
      const s2 = new Map([['x', 1], ['y', 2]])
      expect(isIsomorphism(s1, s2)).toBe(false)
    })

    it('should reject non-isomorphic structures (different values)', () => {
      const s1 = new Map([['a', 1], ['b', 2]])
      const s2 = new Map([['x', 1], ['y', 3]])
      expect(isIsomorphism(s1, s2)).toBe(false)
    })

    it('should handle empty structures', () => {
      const s1 = new Map<string, number>()
      const s2 = new Map<string, number>()
      expect(isIsomorphism(s1, s2)).toBe(true)
    })

    it('should identify isomorphic structures (permuted values)', () => {
      const s1 = new Map([['a', 1], ['b', 2], ['c', 3]])
      const s2 = new Map([['x', 3], ['y', 1], ['z', 2]])
      expect(isIsomorphism(s1, s2)).toBe(true)
    })
  })

  describe('Compactness Check', () => {
    it('should verify satisfiable theory', () => {
      expect(compactnessCheck(['x < y', 'y < 3'])).toBe(true)
    })

    it('should verify single tautology-like formula', () => {
      expect(compactnessCheck(['x = x'])).toBe(true)
    })

    it('should handle empty theory', () => {
      expect(compactnessCheck([])).toBe(true)
    })

    it('should detect unsatisfiable theory', () => {
      expect(compactnessCheck(['x < y', 'y < x'])).toBe(false)
    })
  })

  describe('Lowenheim-Skolem Check', () => {
    it('should pass for any finite structure', () => {
      const s = new Map([['a', 1], ['b', 2], ['c', 3]])
      expect(lowenheimSkolemCheck(s)).toBe(true)
    })

    it('should pass for empty structure', () => {
      const s = new Map<string, number>()
      expect(lowenheimSkolemCheck(s)).toBe(true)
    })

    it('should pass for single-element structure', () => {
      const s = new Map([['a', 42]])
      expect(lowenheimSkolemCheck(s)).toBe(true)
    })
  })
})
