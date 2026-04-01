/**
 * Tests for Model Categories (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createModelCategoriesEnv,
  MorphismClass,
  Morphism,
  morphism,
  CommutativeSquare,
  hasLeftLiftingProperty,
  hasRightLiftingProperty,
  Factorization,
  factorizeCofibrationTrivialFibration,
  factorizeTrivialCofibrationFibration,
  ModelCategory,
  createModelCategory,
  isWeakEquivalence,
  isFibration,
  isCofibration,
  isTrivialFibration,
  isTrivialCofibration,
  classifyMorphism,
  Homotopy,
  HomotopyEquivalence,
  isFibrant,
  isCofibrant,
  cofibrantReplacement,
  fibrantReplacement,
  QuillenAdjunction,
  createQuillenAdjunction,
  leftDerivedFunctor,
  rightDerivedFunctor,
  createSerreModelStructure,
  createTrivialModelStructure,
  runModelCategoriesTheorems
} from '../src/Category/ModelCategories'

describe('Model Categories', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createModelCategoriesEnv()
      expect(env.has('ModelCategory')).toBe(true)
      expect(env.has('WeakEquivalence')).toBe(true)
      expect(env.has('Fibration')).toBe(true)
      expect(env.has('Cofibration')).toBe(true)
    })
  })

  describe('Morphisms', () => {
    it('should create morphisms', () => {
      const f = morphism('A', 'B', 'f')
      expect(f.dom).toBe('A')
      expect(f.cod).toBe('B')
      expect(f.name).toBe('f')
    })
  })

  describe('Serre Model Structure', () => {
    it('should create Serre model structure', () => {
      const mc = createSerreModelStructure()
      expect(mc.objects.length).toBe(5)
      expect(mc.morphisms.length).toBe(9)
    })

    it('should identify weak equivalences', () => {
      const mc = createSerreModelStructure()
      expect(isWeakEquivalence(mc, morphism('*', 'S^1', '*→S1'))).toBe(true)
      expect(isWeakEquivalence(mc, morphism('S^1', '*', 'S1→*'))).toBe(false)
    })

    it('should identify fibrations', () => {
      const mc = createSerreModelStructure()
      expect(isFibration(mc, morphism('S^1', '*', 'S1→*'))).toBe(true)
      expect(isFibration(mc, morphism('*', 'S^1', '*→S1'))).toBe(false)
    })

    it('should identify cofibrations', () => {
      const mc = createSerreModelStructure()
      expect(isCofibration(mc, morphism('*', 'S^1', '*→S1'))).toBe(true)
      expect(isCofibration(mc, morphism('S^1', '*', 'S1→*'))).toBe(false)
    })

    it('should classify morphisms', () => {
      const mc = createSerreModelStructure()
      expect(classifyMorphism(mc, morphism('*', 'S^1', '*→S1'))).toBe('trivial-cofibration')
      expect(classifyMorphism(mc, morphism('S^1', '*', 'S1→*'))).toBe('fibration')
    })
  })

  describe('Factorization', () => {
    it('should factorize as cofibration + trivial fibration', () => {
      const f = morphism('A', 'B', 'f')
      const fact = factorizeCofibrationTrivialFibration(f, 'X')
      expect(fact.firstClass).toBe('cofibration')
      expect(fact.secondClass).toBe('trivial-fibration')
      expect(fact.intermediate).toBe('X')
    })

    it('should factorize as trivial cofibration + fibration', () => {
      const f = morphism('A', 'B', 'f')
      const fact = factorizeTrivialCofibrationFibration(f, 'Y')
      expect(fact.firstClass).toBe('trivial-cofibration')
      expect(fact.secondClass).toBe('fibration')
    })
  })

  describe('Lifting Properties', () => {
    it('should check left lifting property', () => {
      const lifts = new Set(['f,g', 'f,h'])
      const f = morphism('A', 'B', 'f')
      const g = morphism('C', 'D', 'g')
      const h = morphism('E', 'F', 'h')
      expect(hasLeftLiftingProperty(f, g, lifts)).toBe(true)
      expect(hasLeftLiftingProperty(f, h, lifts)).toBe(true)
      expect(hasLeftLiftingProperty(g, f, lifts)).toBe(false)
    })

    it('should check right lifting property', () => {
      const lifts = new Set(['f,g'])
      const f = morphism('A', 'B', 'f')
      const g = morphism('C', 'D', 'g')
      expect(hasRightLiftingProperty(g, f, lifts)).toBe(true)
    })
  })

  describe('Replacements', () => {
    it('should compute cofibrant replacement', () => {
      const rep = cofibrantReplacement('X', 'QX', '∅')
      expect(rep.firstClass).toBe('cofibration')
      expect(rep.first.dom).toBe('∅')
    })

    it('should compute fibrant replacement', () => {
      const rep = fibrantReplacement('X', 'RX', '*')
      expect(rep.firstClass).toBe('trivial-cofibration')
      expect(rep.second.cod).toBe('*')
    })
  })

  describe('Quillen Adjunctions', () => {
    it('should create Quillen adjunction', () => {
      const qa = createQuillenAdjunction(
        (x: string) => `L(${x})`,
        (x: string) => `R(${x})`
      )
      expect(qa.leftAdjoint('A')).toBe('L(A)')
      expect(qa.rightAdjoint('B')).toBe('R(B)')
    })

    it('should compute left derived functor', () => {
      const qa = createQuillenAdjunction(
        (x: string) => `L(${x})`,
        (x: string) => `R(${x})`
      )
      const lf = leftDerivedFunctor(qa, (x: string) => `Q(${x})`)
      expect(lf('A')).toBe('L(Q(A))')
    })

    it('should compute right derived functor', () => {
      const qa = createQuillenAdjunction(
        (x: string) => `L(${x})`,
        (x: string) => `R(${x})`
      )
      const rf = rightDerivedFunctor(qa, (x: string) => `R(${x})`)
      expect(rf('B')).toBe('R(R(B))')
    })
  })

  describe('Trivial Model Structure', () => {
    it('should create trivial model structure', () => {
      const objs = ['A', 'B']
      const morps = [morphism('A', 'B', 'f'), morphism('B', 'A', 'g')]
      const mc = createTrivialModelStructure(objs, morps)
      expect(isWeakEquivalence(mc, morps[0])).toBe(true)
      expect(isFibration(mc, morps[0])).toBe(true)
      expect(isCofibration(mc, morps[0])).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runModelCategoriesTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
