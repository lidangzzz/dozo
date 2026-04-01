/**
 * Tests for Topos Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createToposTheoryEnv,
  HeytingAlgebra,
  createHeytingAlgebra,
  PowerObject,
  createPowerObject,
  ElementaryTopos,
  createSetTopos,
  createFiniteSetTopos,
  Presheaf,
  createPresheafTopos,
  GeometricMorphism,
  identityGeometricMorphism,
  checkGeometricMorphism,
  InternalLogic,
  createInternalLogic,
  createKripkeJoyalSemantics,
  GrothendieckTopology,
  createTrivialTopology,
  createDenseTopology,
  isValidGrothendieckTopology,
  runToposTheoryTheorems
} from '../src/Category/ToposTheory'

describe('Topos Theory', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createToposTheoryEnv()
      expect(env.has('Topos')).toBe(true)
      expect(env.has('SubobjectClassifier')).toBe(true)
      expect(env.has('PowerObject')).toBe(true)
      expect(env.has('GeometricMorphism')).toBe(true)
    })
  })

  describe('Heyting Algebra', () => {
    it('should have meet operation', () => {
      const H = createHeytingAlgebra()
      expect(H.meet(true, true)).toBe(true)
      expect(H.meet(true, false)).toBe(false)
      expect(H.meet(false, true)).toBe(false)
      expect(H.meet(false, false)).toBe(false)
    })

    it('should have join operation', () => {
      const H = createHeytingAlgebra()
      expect(H.join(true, true)).toBe(true)
      expect(H.join(true, false)).toBe(true)
      expect(H.join(false, false)).toBe(false)
    })

    it('should have implication', () => {
      const H = createHeytingAlgebra()
      expect(H.implies(true, true)).toBe(true)
      expect(H.implies(true, false)).toBe(false)
      expect(H.implies(false, true)).toBe(true)
      expect(H.implies(false, false)).toBe(true)
    })

    it('should have negation', () => {
      const H = createHeytingAlgebra()
      expect(H.neg(true)).toBe(false)
      expect(H.neg(false)).toBe(true)
    })

    it('should satisfy commutativity of meet', () => {
      const H = createHeytingAlgebra()
      expect(H.meet(true, false)).toBe(H.meet(false, true))
    })

    it('should satisfy associativity of meet', () => {
      const H = createHeytingAlgebra()
      expect(H.meet(H.meet(true, false), true)).toBe(H.meet(true, H.meet(false, true)))
    })

    it('should satisfy absorption', () => {
      const H = createHeytingAlgebra()
      expect(H.meet(true, H.join(true, false))).toBe(true)
      expect(H.join(false, H.meet(true, false))).toBe(false)
    })
  })

  describe('Power Object', () => {
    it('should create power object with correct cardinality', () => {
      const po = createPowerObject([1, 2])
      expect(po.elements.length).toBe(4)
    })

    it('should have empty set', () => {
      const po = createPowerObject([1, 2])
      expect(po.elements.some(s => s.size === 0)).toBe(true)
    })

    it('should have full set', () => {
      const po = createPowerObject([1, 2])
      expect(po.elements.some(s => s.size === 2)).toBe(true)
    })

    it('should check membership', () => {
      const po = createPowerObject([1, 2, 3])
      const subset = new Set([1, 3])
      expect(po.membership(1, subset)).toBe(true)
      expect(po.membership(2, subset)).toBe(false)
      expect(po.membership(3, subset)).toBe(true)
    })

    it('should create characteristic map', () => {
      const po = createPowerObject(['a', 'b'])
      const subset = new Set(['a'])
      const chi = po.characteristicMap(subset)
      expect(chi('a')).toBe(true)
      expect(chi('b')).toBe(false)
    })
  })

  describe('Finite Set Topos', () => {
    it('should create a set topos', () => {
      const { topos } = createFiniteSetTopos([1, 2, 3])
      expect(topos.carrier.length).toBe(3)
    })

    it('should have power object', () => {
      const { powerObject } = createFiniteSetTopos([1, 2])
      expect(powerObject.elements.length).toBe(4)
    })

    it('should have Heyting algebra', () => {
      const { heyting } = createFiniteSetTopos([1])
      expect(heyting.top).toBe(true)
      expect(heyting.bottom).toBe(false)
    })

    it('should compute products', () => {
      const { topos } = createFiniteSetTopos([1, 2])
      const p = topos.product(1, 2)
      expect(p).toEqual([1, 2])
    })
  })

  describe('Presheaf Topos', () => {
    it('should create presheaf topos', () => {
      const { subobjectClassifier } = createPresheafTopos(
        ['a', 'b'],
        [['a', 'b']]
      )
      expect(subobjectClassifier.onObjects.has('a')).toBe(true)
      expect(subobjectClassifier.onObjects.has('b')).toBe(true)
    })

    it('should have sieves as truth values', () => {
      const { subobjectClassifier } = createPresheafTopos(
        ['a', 'b'],
        [['a', 'b']]
      )
      const sievesOnA = subobjectClassifier.onObjects.get('a')
      expect(sievesOnA).toBeDefined()
      expect(sievesOnA!.size).toBeGreaterThan(0)
    })
  })

  describe('Geometric Morphisms', () => {
    it('should create identity morphism', () => {
      const gm = identityGeometricMorphism<number>()
      expect(gm.directImage(1)).toBe(1)
      expect(gm.inverseImage(1)).toBe(1)
    })

    it('should verify identity morphism as adjunction', () => {
      const gm = identityGeometricMorphism<Set<number>>()
      expect(checkGeometricMorphism(gm, [1, 2])).toBe(true)
    })
  })

  describe('Internal Logic', () => {
    it('should create internal logic from Heyting algebra', () => {
      const H = createHeytingAlgebra()
      const logic = createInternalLogic(H)
      expect(logic.truth).toBe(true)
      expect(logic.falsity).toBe(false)
    })

    it('should compute conjunction', () => {
      const logic = createInternalLogic(createHeytingAlgebra())
      expect(logic.conjunction(true, true)).toBe(true)
      expect(logic.conjunction(true, false)).toBe(false)
    })

    it('should compute disjunction', () => {
      const logic = createInternalLogic(createHeytingAlgebra())
      expect(logic.disjunction(false, true)).toBe(true)
      expect(logic.disjunction(false, false)).toBe(false)
    })

    it('should compute negation', () => {
      const logic = createInternalLogic(createHeytingAlgebra())
      expect(logic.negation(true)).toBe(false)
      expect(logic.negation(false)).toBe(true)
    })
  })

  describe('Grothendieck Topology', () => {
    it('should create trivial topology', () => {
      const topology = createTrivialTopology(['a', 'b'], [['a', 'b']])
      expect(topology.covers.get('a')).toBeDefined()
      expect(topology.covers.get('b')).toBeDefined()
    })

    it('should create dense topology', () => {
      const topology = createDenseTopology(['a', 'b'], [['a', 'b']])
      expect(topology.covers.get('a')!.length).toBeGreaterThan(0)
      expect(topology.covers.get('b')!.length).toBeGreaterThan(0)
    })

    it('should validate trivial topology', () => {
      const topology = createTrivialTopology(['a', 'b'], [['a', 'b']])
      expect(isValidGrothendieckTopology(['a', 'b'], [['a', 'b']], topology)).toBe(true)
    })
  })

  describe('Kripke-Joyal Semantics', () => {
    it('should evaluate formulas at stages', () => {
      const kj = createKripkeJoyalSemantics(['a', 'b'], [['a', 'b']])
      expect(kj.forces('a', (s) => s === 'a')).toBe(true)
      expect(kj.forces('a', (s) => s === 'b')).toBe(false)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runToposTheoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
