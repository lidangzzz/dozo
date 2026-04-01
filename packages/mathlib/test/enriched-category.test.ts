import { describe, it, expect } from 'vitest'
import {
  createEnrichedCategoryEnv,
  buildSampleMonoidalCategory,
  monoidalUnitLaws,
  monoidalAssociativity,
  buildEnrichedCategory,
  enrichedAssociativity,
  enrichedIdentityLaw,
  buildClosedMonoidalCategory,
  closedAdjunction,
  selfEnrichment,
  verifySelfEnrichment,
  identityEnrichedFunctor,
  composeEnrichedFunctors,
  identityNatTrans,
  enrichedNaturality,
  runEnrichedCategoryTheorems,
} from '../src/Category/EnrichedCategory.js'

describe('Category.EnrichedCategory', () => {
  const env = createEnrichedCategoryEnv()
  it('has all axioms', () => {
    expect(env.has('MonoidalCategory')).toBe(true)
    expect(env.has('EnrichedCategory')).toBe(true)
    expect(env.has('EnrichedFunctor')).toBe(true)
    expect(env.has('ClosedCategory')).toBe(true)
  })

  describe('monoidal category', () => {
    it('satisfies unit laws and associativity', () => {
      const V = buildSampleMonoidalCategory()
      expect(monoidalUnitLaws(V)).toBe(true)
      expect(monoidalAssociativity(V)).toBe(true)
    })
  })

  describe('enriched category', () => {
    it('can be built', () => {
      const V = buildSampleMonoidalCategory()
      const C = buildEnrichedCategory(V, ['X', 'Y'], (a, b) =>
        a === b ? V.unitObj : 'V'
      )
      expect(C.objects.length).toBe(2)
    })
    it('satisfies associativity', () => {
      const V = buildSampleMonoidalCategory()
      const C = buildEnrichedCategory(V, ['X', 'Y'], (a, b) =>
        a === b ? V.unitObj : 'V'
      )
      expect(enrichedAssociativity(C)).toBe(true)
    })
    it('satisfies identity law', () => {
      const V = buildSampleMonoidalCategory()
      const C = buildEnrichedCategory(V, ['X', 'Y'], (a, b) =>
        a === b ? V.unitObj : 'V'
      )
      expect(enrichedIdentityLaw(C)).toBe(true)
    })
  })

  describe('closed monoidal category', () => {
    it('satisfies closed adjunction', () => {
      const V = buildClosedMonoidalCategory()
      expect(closedAdjunction(V)).toBe(true)
    })
    it('self-enrichment', () => {
      const V = buildClosedMonoidalCategory()
      expect(verifySelfEnrichment(V)).toBe(true)
    })
  })

  describe('enriched functors', () => {
    it('identity functor preserves objects', () => {
      const V = buildSampleMonoidalCategory()
      const C = buildEnrichedCategory(V, ['X', 'Y'], (a, b) =>
        a === b ? V.unitObj : 'V'
      )
      const idF = identityEnrichedFunctor(C)
      expect(idF.mapObj('X')).toBe('X')
      expect(idF.mapObj('Y')).toBe('Y')
    })

    it('preserves composition', () => {
      const V = buildSampleMonoidalCategory()
      const C = buildEnrichedCategory(V, ['X', 'Y'], (a, b) =>
        a === b ? V.unitObj : 'V'
      )
      const idF = identityEnrichedFunctor(C)
      const comp = composeEnrichedFunctors(idF, idF)
      for (const obj of C.objects) {
        expect(comp.mapObj('X')).toBe('X')
        expect(comp.mapObj('Y')).toBe('Y')
        expect(comp.source).toEqual(C)
        expect(comp.target.baseCategory).toBe(V)
      }
    })
  })

  describe('natural transformations', () => {
    it('identity natural transformation', () => {
      const V = buildSampleMonoidalCategory()
      const C = buildEnrichedCategory(V, ['X', 'Y'], (a, b) =>
        a === b ? V.unitObj : 'V'
      )
      const idF = identityEnrichedFunctor(C)
      const idAlpha = identityNatTrans(idF)
      expect(idAlpha.source).toEqual(idF)
      expect(idAlpha.target).toEqual(idF)

      expect(enrichedNaturality(idAlpha, 'X', 'Y')).toBe(true)
    })
  })

  describe('runEnrichedCategoryTheorems', () => {
    it('passes all theorems', () => {
      const results = runEnrichedCategoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
