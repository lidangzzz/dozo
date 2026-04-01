/**
 * Tests for Monoids and Semigroups (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMonoidEnv,
  isAssociative,
  freeMonoid,
  multiplicativeMonoidN,
  additiveMonoidN,
  isIdentity,
  verifyMonoidLaws,
  additiveGroupN,
  multiplicativeGroupN,
  verifyInverseLaw,
  verifyGroupLaws,
  isSubmonoid,
  isSubgroup,
  isMonoidHomomorphism,
  isGroupHomomorphism,
  isCyclicGroup,
  elementOrder,
  stringMonoid,
  runMonoidTheorems
} from '../src/Algebra/Monoid'

describe('Monoids and Semigroups', () => {
  describe('Semigroup', () => {
    it('should verify associativity', () => {
      const m = additiveMonoidN(10)
      expect(isAssociative(m)).toBe(true)
    })
  })

  describe('Monoid', () => {
    it('should create additive monoid mod n', () => {
      const m = additiveMonoidN(5)
      expect(m.one).toBe(0)
      expect(m.mul(2, 3)).toBe(0) // 2 + 3 = 5 ≡ 0 (mod 5)
      expect(m.mul(1, 4)).toBe(0) // 1 + 4 = 5 ≡ 0 (mod 5)
    })

    it('should create multiplicative monoid mod n', () => {
      const m = multiplicativeMonoidN(6)
      expect(m.one).toBe(1)
      expect(m.mul(2, 3)).toBe(0) // 2 * 3 = 6 ≡ 0 (mod 6)
      expect(m.mul(2, 2)).toBe(4)
    })

    it('should verify identity is identity', () => {
      const m = additiveMonoidN(5)
      expect(isIdentity(m, 0)).toBe(true)
    })

    it('should verify monoid laws', () => {
      const m = additiveMonoidN(7)
      expect(verifyMonoidLaws(m)).toBe(true)
    })

    it('should create free monoid', () => {
      const m = freeMonoid<number>()
      expect(m.one).toEqual([])
      expect(m.mul([1], [2, 3])).toEqual([1, 2, 3])
    })
  })

  describe('Group', () => {
    it('should create additive group Z/nZ', () => {
      const g = additiveGroupN(5)
      expect(g.one).toBe(0)
      expect(g.inv(2)).toBe(3) // -2 ≡ 3 (mod 5)
      expect(g.inv(0)).toBe(0)
    })

    it('should verify inverse law', () => {
      const g = additiveGroupN(7)
      expect(verifyInverseLaw(g)).toBe(true)
    })

    it('should verify group laws', () => {
      const g = additiveGroupN(11)
      expect(verifyGroupLaws(g)).toBe(true)
    })

    it('should create multiplicative group (Z/nZ)*', () => {
      const g = multiplicativeGroupN(7)
      expect(g).not.toBeNull()
      if (g) {
        expect(g.one).toBe(1)
        expect(g.elements).toContain(1)
        expect(g.elements).toContain(2)
        expect(g.elements).toContain(3)
        expect(g.elements.length).toBe(6) // φ(7) = 6
      }
    })

    it('should have correct inverses in multiplicative group', () => {
      const g = multiplicativeGroupN(7)
      if (g) {
        expect(g.mul(3, g.inv(3))).toBe(1)
        expect(g.inv(2)).toBe(4) // 2 * 4 = 8 ≡ 1 (mod 7)
      }
    })

    it('should verify multiplicative group laws', () => {
      const g = multiplicativeGroupN(11)
      if (g) {
        expect(verifyGroupLaws(g)).toBe(true)
      }
    })
  })

  describe('Submonoid and Subgroup', () => {
    it('should identify valid submonoid', () => {
      const m = additiveMonoidN(6)
      const sub = [0, 2, 4]
      expect(isSubmonoid(m, sub)).toBe(true)
    })

    it('should reject invalid submonoid (no identity)', () => {
      const m = additiveMonoidN(6)
      const sub = [2, 4]
      expect(isSubmonoid(m, sub)).toBe(false)
    })

    it('should identify valid subgroup', () => {
      const g = additiveGroupN(6)
      const sub = [0, 2, 4] // Subgroup of order 3
      expect(isSubgroup(g, sub)).toBe(true)
    })

    it('should reject invalid subgroup (not closed under inverses)', () => {
      const g = additiveGroupN(6)
      const sub = [0, 1]
      expect(isSubgroup(g, sub)).toBe(false) // 1 + 1 = 2 not in sub
    })
  })

  describe('Homomorphisms', () => {
    it('should identify monoid homomorphism', () => {
      const source = additiveMonoidN(5)
      const target = additiveMonoidN(10)
      // f: Z/5 -> Z/10, f(x) = 2x
      const f = (x: number) => (2 * x) % 10
      expect(isMonoidHomomorphism(f, source, target)).toBe(true)
    })

    it('should identify group homomorphism', () => {
      const source = additiveGroupN(5)
      const target = additiveGroupN(10)
      const f = (x: number) => (2 * x) % 10
      expect(isGroupHomomorphism(f, source, target)).toBe(true)
    })
  })

  describe('Cyclic Groups', () => {
    it('should identify cyclic group Z/5Z', () => {
      const g = additiveGroupN(5)
      expect(isCyclicGroup(g)).toBe(true)
    })

    it('should identify cyclic group Z/pZ for prime p', () => {
      for (const p of [2, 3, 5, 7, 11]) {
        const g = additiveGroupN(p)
        expect(isCyclicGroup(g)).toBe(true)
      }
    })

    it('should compute element order', () => {
      const g = additiveGroupN(6)
      expect(elementOrder(g, 0)).toBe(1) // Identity
      expect(elementOrder(g, 1)).toBe(6) // 1 is generator
      expect(elementOrder(g, 2)).toBe(3) // 2 + 2 + 2 = 0
      expect(elementOrder(g, 3)).toBe(2) // 3 + 3 = 0
    })
  })

  describe('String Monoid', () => {
    it('should create string monoid', () => {
      const m = stringMonoid(['a', 'b'])
      expect(m.one).toBe('')
      expect(m.mul('ab', 'cd')).toBe('abcd')
    })

    it('should have empty string as identity', () => {
      const m = stringMonoid(['x'])
      expect(m.mul('', 'test')).toBe('test')
      expect(m.mul('test', '')).toBe('test')
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createMonoidEnv()
      expect(env.has('Monoid')).toBe(true)
      expect(env.has('Semigroup')).toBe(true)
      expect(env.has('Group')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runMonoidTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
