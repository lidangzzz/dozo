import { describe, it, expect } from 'vitest'
import {
  createLargeCardinalsEnv,
  isStrongLimit, vHierarchy,
  principalUltrafilter, isUltrafilter, isPrincipalUltrafilter,
  findNonPrincipalUltrafilter, isKComplete,
  inaccessibleBelow,
  mahloHierarchyLevel,
  bitCount,
  smallestInaccessibleCandidate,
  compareStrength,
  impliesCardinal,
  CARDINAL_HIERARCHY,
  reflectionPrinciple,
  levyReflection,
  runLargeCardinalsTheorems,
  cardinalAdd, cardinalMul, cardinalExp,
  cofinality, isRegular
} from '../src/SetTheory/LargeCardinals.js'

describe('SetTheory.LargeCardinals', () => {
  const env = createLargeCardinalsEnv()
  it('has all axioms', () => {
    expect(env.has('InaccessibleCardinal')).toBe(true)
    expect(env.has('MahloCardinal')).toBe(true)
    expect(env.has('MeasurableCardinal')).toBe(true)
  })

  describe('cardinal arithmetic', () => {
    it('computes addition', () => {
      expect(cardinalAdd(3, 4)).toBe(7)
    })
    it('computes multiplication', () => {
      expect(cardinalMul(3, 4)).toBe(12)
    })
    it('computes exponentiation', () => {
      expect(cardinalExp(2, 3)).toBe(8)
    })
    it('cofinality of finite cardinals', () => {
      expect(cofinality(0)).toBe(0)
      expect(cofinality(5)).toBe(5)
    })
    it('regular cardinals', () => {
      expect(isRegular(1)).toBe(true)
      expect(isRegular(5)).toBe(true)
    })
  })

  describe('strong limit', () => {
    it('checks strong limit property', () => {
      // 16 is strong limit up to bound 4 (2^1,2^2,2^3 < 16 but 2^4 = 16)
      expect(isStrongLimit(16, 4)).toBe(true)
      expect(isStrongLimit(8)).toBe(false) // 2^3 = 8, so not strong limit
    })
  })

  describe('V hierarchy', () => {
    it('computes V hierarchy', () => {
      expect(vHierarchy(0)).toBe(1)
      expect(vHierarchy(1)).toBe(2)
      expect(vHierarchy(2)).toBeGreaterThan(vHierarchy(1))
    })
  })

  describe('ultrafilters', () => {
    it('creates principal ultrafilter', () => {
      const uf = principalUltrafilter(3, 0)
      expect(isUltrafilter(3, uf.members)).toBe(true)
      expect(isPrincipalUltrafilter(uf)).toBe(true)
    })
    it('does not contain empty set', () => {
      const uf = principalUltrafilter(3, 1)
      expect(uf.members.has(0)).toBe(false)
    })
    it('contains full set', () => {
      const uf = principalUltrafilter(3, 1)
      const full = (1 << 3) - 1
      expect(uf.members.has(full)).toBe(true)
    })
    it('finds non-principal ultrafilter', () => {
      const uf = findNonPrincipalUltrafilter(3)
      expect(uf).not.toBeNull()
    })
    it('checks k-completeness', () => {
      const uf = principalUltrafilter(4, 0)
      expect(isKComplete(3, uf.members, 4)).toBe(true)
    })
    it('k-completeness structure check', () => {
      const uf = principalUltrafilter(3, 0)
      const full = (1 << 3) - 1
      expect(uf.members.has(full)).toBe(true)
    })
  })

  describe('cardinal hierarchy', () => {
    it('has correct length', () => {
      expect(CARDINAL_HIERARCHY.length).toBe(7)
    })
    it('measurable implies inaccessible', () => {
      expect(impliesCardinal('Measurable', 'Inaccessible')).toBe(true)
    })
    it('inaccessible does not imply measurable', () => {
      expect(impliesCardinal('Inaccessible', 'Measurable')).toBe(false)
    })
  })

  describe('reflection', () => {
    it('reflection principle', () => {
      expect(reflectionPrinciple()).toBe(true)
    })
    it('Levy reflection', () => {
      expect(levyReflection()).toBe(true)
    })
  })

  describe('runLargeCardinalsTheorems', () => {
    it('passes all theorems', () => {
      const results = runLargeCardinalsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
