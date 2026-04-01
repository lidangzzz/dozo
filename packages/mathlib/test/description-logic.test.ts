/**
 * Tests for Description Logic (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDescriptionLogicEnv,
  Concept,
  TOP,
  BOTTOM,
  atomicConcept,
  notConcept,
  andConcept,
  orConcept,
  existsConcept,
  forallConcept,
  Interpretation,
  createEmptyInterpretation,
  evaluateConcept,
  TBoxAxiom,
  ABoxAxiom,
  KnowledgeBase,
  createEmptyKB,
  checkSubsumption,
  checkSatisfiability,
  checkEquivalence,
  checkInstance,
  checkRoleAssertion,
  isNNF,
  toNNF,
  runDescriptionLogicTheorems
} from '../src/Logic/DescriptionLogic'

describe('Description Logic', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createDescriptionLogicEnv()
      expect(env.has('Concept')).toBe(true)
      expect(env.has('Role')).toBe(true)
      expect(env.has('Individual')).toBe(true)
      expect(env.has('ABox')).toBe(true)
      expect(env.has('TBox')).toBe(true)
    })
  })

  describe('Concept Constructors', () => {
    it('should create TOP concept', () => {
      expect(TOP.tag).toBe('top')
    })

    it('should create BOTTOM concept', () => {
      expect(BOTTOM.tag).toBe('bottom')
    })

    it('should create atomic concept', () => {
      const c = atomicConcept('Human')
      expect(c.tag).toBe('atomic')
      if (c.tag === 'atomic') {
        expect(c.name).toBe('Human')
      }
    })

    it('should create negation', () => {
      const c = notConcept(atomicConcept('Human'))
      expect(c.tag).toBe('negation')
    })

    it('should create conjunction', () => {
      const c = andConcept(TOP, BOTTOM)
      expect(c.tag).toBe('conjunction')
    })

    it('should create disjunction', () => {
      const c = orConcept(TOP, BOTTOM)
      expect(c.tag).toBe('disjunction')
    })

    it('should create existential restriction', () => {
      const c = existsConcept('hasChild', TOP)
      expect(c.tag).toBe('exists')
    })

    it('should create universal restriction', () => {
      const c = forallConcept('hasChild', TOP)
      expect(c.tag).toBe('forall')
    })
  })

  describe('Interpretation', () => {
    it('should create empty interpretation', () => {
      const interp = createEmptyInterpretation()
      expect(interp.domain.size).toBe(0)
    })

    it('should evaluate TOP to domain', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      const ext = evaluateConcept(TOP, interp)
      expect(ext.size).toBe(2)
    })

    it('should evaluate BOTTOM to empty set', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      const ext = evaluateConcept(BOTTOM, interp)
      expect(ext.size).toBe(0)
    })

    it('should evaluate atomic concept', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.conceptInterpretation.set('Human', new Set(['a']))
      const ext = evaluateConcept(atomicConcept('Human'), interp)
      expect(ext.has('a')).toBe(true)
      expect(ext.has('b')).toBe(false)
    })

    it('should evaluate negation', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.conceptInterpretation.set('Human', new Set(['a']))
      const ext = evaluateConcept(notConcept(atomicConcept('Human')), interp)
      expect(ext.has('a')).toBe(false)
      expect(ext.has('b')).toBe(true)
    })

    it('should evaluate conjunction', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.domain.add('c')
      interp.conceptInterpretation.set('Human', new Set(['a', 'b']))
      interp.conceptInterpretation.set('Male', new Set(['a', 'c']))
      const ext = evaluateConcept(andConcept(atomicConcept('Human'), atomicConcept('Male')), interp)
      expect(ext.has('a')).toBe(true)
      expect(ext.has('b')).toBe(false)
      expect(ext.has('c')).toBe(false)
    })

    it('should evaluate disjunction', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.domain.add('c')
      interp.conceptInterpretation.set('Human', new Set(['a']))
      interp.conceptInterpretation.set('Male', new Set(['b']))
      const ext = evaluateConcept(orConcept(atomicConcept('Human'), atomicConcept('Male')), interp)
      expect(ext.size).toBe(2)
    })

    it('should evaluate existential restriction', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.conceptInterpretation.set('Child', new Set(['b']))
      interp.roleInterpretation.set('hasChild', new Set([['a', 'b']]))
      const ext = evaluateConcept(existsConcept('hasChild', atomicConcept('Child')), interp)
      expect(ext.has('a')).toBe(true)
    })

    it('should evaluate universal restriction', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.domain.add('c')
      interp.conceptInterpretation.set('Child', new Set(['b']))
      interp.roleInterpretation.set('hasChild', new Set([['a', 'b']]))
      const ext = evaluateConcept(forallConcept('hasChild', atomicConcept('Child')), interp)
      expect(ext.has('a')).toBe(true)
      expect(ext.has('c')).toBe(true) // No children, so vacuously true
    })
  })

  describe('Knowledge Base', () => {
    it('should create empty KB', () => {
      const kb = createEmptyKB()
      expect(kb.tbox.length).toBe(0)
      expect(kb.abox.length).toBe(0)
    })
  })

  describe('Reasoning', () => {
    it('should check subsumption', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.conceptInterpretation.set('Human', new Set(['a', 'b']))
      interp.conceptInterpretation.set('Male', new Set(['a']))
      expect(checkSubsumption(atomicConcept('Male'), atomicConcept('Human'), interp)).toBe(true)
    })

    it('should check satisfiability', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.conceptInterpretation.set('Human', new Set(['a']))
      expect(checkSatisfiability(atomicConcept('Human'), interp)).toBe(true)
    })

    it('should check equivalence', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.conceptInterpretation.set('Human', new Set(['a']))
      interp.conceptInterpretation.set('Person', new Set(['a']))
      expect(checkEquivalence(atomicConcept('Human'), atomicConcept('Person'), interp)).toBe(true)
    })

    it('should check instance', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.conceptInterpretation.set('Human', new Set(['a']))
      expect(checkInstance('a', atomicConcept('Human'), interp)).toBe(true)
      expect(checkInstance('a', BOTTOM, interp)).toBe(false)
    })

    it('should check role assertion', () => {
      const interp = createEmptyInterpretation()
      interp.domain.add('a')
      interp.domain.add('b')
      interp.roleInterpretation.set('parentOf', new Set([['a', 'b']]))
      expect(checkRoleAssertion('a', 'b', 'parentOf', interp)).toBe(true)
      expect(checkRoleAssertion('b', 'a', 'parentOf', interp)).toBe(false)
    })
  })

  describe('NNF', () => {
    it('should check if concept is in NNF', () => {
      expect(isNNF(atomicConcept('Human'))).toBe(true)
      expect(isNNF(notConcept(atomicConcept('Human')))).toBe(true)
      expect(isNNF(notConcept(andConcept(TOP, BOTTOM)))).toBe(false)
    })

    it('should convert to NNF', () => {
      const concept = notConcept(andConcept(TOP, BOTTOM))
      const nnf = toNNF(concept)
      expect(isNNF(nnf)).toBe(true)
      expect(nnf.tag).toBe('disjunction')
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runDescriptionLogicTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
