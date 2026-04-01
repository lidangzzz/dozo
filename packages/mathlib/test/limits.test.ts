/**
 * Tests for Category Theory Limits (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCategoryAdvancedEnv,
  discreteCategory,
  preorderCategory,
  preservesIdentity,
  preservesComposition,
  isFunctor,
  isNaturalTransformation,
  isTerminal,
  isInitial,
  isProduct,
  isCoproduct,
  isEqualizer,
  yonedaLemma,
  oppositeCategory,
  monoidCategory,
  verifyMonoidAxioms,
  runCategoryAdvancedTheorems,
} from '../src/Category/Limits'

describe('Category Limits', () => {
  it('should create environment with Functor, NaturalTransformation, Adjunction', () => {
    const env = createCategoryAdvancedEnv()
    expect(env.has('Functor')).toBe(true)
    expect(env.has('NaturalTransformation')).toBe(true)
    expect(env.has('Adjunction')).toBe(true)
  })

  // --- Discrete Category ---
  describe('discrete category', () => {
    const cat = discreteCategory(['A', 'B', 'C'])

    it('should have identity morphisms only', () => {
      expect(cat.hom('A', 'A').length).toBe(1)
      expect(cat.hom('A', 'B').length).toBe(0)
      expect(cat.hom('B', 'C').length).toBe(0)
    })

    it('should NOT have objects as terminal (no morphisms between different objects)', () => {
      expect(isTerminal(cat, 'A')).toBe(false)
      expect(isTerminal(cat, 'B')).toBe(false)
    })

    it('should NOT have objects as initial', () => {
      expect(isInitial(cat, 'A')).toBe(false)
      expect(isInitial(cat, 'C')).toBe(false)
    })

    it('should have terminal/initial for single-object discrete category', () => {
      const cat1 = discreteCategory(['X'])
      expect(isTerminal(cat1, 'X')).toBe(true)
      expect(isInitial(cat1, 'X')).toBe(true)
    })
  })

  // --- Preorder Category ---
  describe('preorder category', () => {
    const nums = ['1', '2', '3', '4']
    const cat = preorderCategory(nums, (a, b) => parseInt(a) <= parseInt(b))

    it('should have morphisms for comparable elements', () => {
      expect(cat.hom('1', '2').length).toBe(1)
      expect(cat.hom('2', '1').length).toBe(0)
      expect(cat.hom('1', '4').length).toBe(1)
    })

    it('should have 1 as initial object', () => {
      expect(isInitial(cat, '1')).toBe(true)
    })

    it('should have 4 as terminal object', () => {
      expect(isTerminal(cat, '4')).toBe(true)
    })

    it('should not have 2 as terminal', () => {
      expect(isTerminal(cat, '2')).toBe(false)
    })
  })

  // --- Monoid Categories ---
  describe('monoid categories', () => {
    it('should verify Z/5Z+ monoid axioms', () => {
      const { associative, leftIdentity, rightIdentity } = verifyMonoidAxioms(
        [0, 1, 2, 3, 4],
        (a, b) => (a + b) % 5,
        0,
        (a, b) => a === b
      )
      expect(associative).toBe(true)
      expect(leftIdentity).toBe(true)
      expect(rightIdentity).toBe(true)
    })

    it('should verify Z/7Z* multiplication monoid', () => {
      const { associative, leftIdentity, rightIdentity } = verifyMonoidAxioms(
        [1, 2, 3, 4, 5, 6],
        (a, b) => (a * b) % 7,
        1,
        (a, b) => a === b
      )
      expect(associative).toBe(true)
      expect(leftIdentity).toBe(true)
      expect(rightIdentity).toBe(true)
    })

    it('should verify Boolean AND monoid', () => {
      const { associative, leftIdentity, rightIdentity } = verifyMonoidAxioms(
        [true, false],
        (a, b) => a && b,
        true,
        (a, b) => a === b
      )
      expect(associative).toBe(true)
      expect(leftIdentity).toBe(true)
      expect(rightIdentity).toBe(true)
    })
  })

  // --- Functor Laws ---
  describe('functor laws', () => {
    it('should verify identity functor', () => {
      const cat = discreteCategory(['X', 'Y'])
      const idF = {
        source: cat,
        target: cat,
        mapObject: (o: string) => o,
        mapMorphism: (m: { from: string; to: string; name: string }) => m,
      }
      expect(isFunctor(idF, ['X', 'Y'], [], (a, b) => a.name === b.name)).toBe(true)
    })
  })

  // --- Duality ---
  describe('duality', () => {
    it('should reverse initial and terminal in opposite category', () => {
      const nums = ['1', '2', '3']
      const cat = preorderCategory(nums, (a, b) => parseInt(a) <= parseInt(b))
      const rev = (m: { from: string; to: string; name: string }) =>
        ({ from: m.to, to: m.from, name: `rev(${m.name})` })
      const opp = oppositeCategory(cat, rev)
      expect(isInitial(opp, '3')).toBe(true)
      expect(isTerminal(opp, '1')).toBe(true)
    })
  })

  // --- Yoneda ---
  describe('Yoneda lemma', () => {
    it('should hold for thin preorder category', () => {
      const objects = ['1', '2', '3']
      expect(yonedaLemma(objects, (a, b) => parseInt(a) <= parseInt(b) ? 1 : 0)).toBe(true)
    })
  })

  // --- Equalizer ---
  describe('equalizer', () => {
    it('should verify identity equalizer', () => {
      const cat = discreteCategory(['A'])
      const idA = cat.id('A')
      expect(isEqualizer(cat, 'A', idA, 'A', 'A', idA, idA, (a, b) => a.name === b.name)).toBe(true)
    })
  })

  // --- Theorems ---
  it('should pass all category advanced theorem tests', () => {
    const results = runCategoryAdvancedTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
