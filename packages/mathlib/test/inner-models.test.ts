import { describe, it, expect } from 'vitest'
import {
  createInnerModelsEnv, emptySet, makeSet, hfSetKey, hfSetEqual, hfSetMember,
  hfSetSubset, hfSetUnion, hfSetIntersection, hfSetDifference, hfPowerSet,
  transitiveClosure, vonNeumannOrdinal, setRank, setCardinality,
  constructibleLevel, definablePowerSet, isConstructible,
  formulaEquals, formulaMember, formulaNot, formulaAnd, formulaOr,
  formulaForallIn, formulaExistsIn,
  axiomsInL, relativeConsistencyZFC, relativeConsistencyGCH, gchHoldsInL,
  jensenLevel, projectum, shoenfieldAbsoluteness, isAbsoluteForInnerModels,
  runInnerModelsTheorems,
} from '../src/SetTheory/InnerModels.js'

describe('SetTheory.InnerModels', () => {
  describe('createInnerModelsEnv', () => {
    it('creates environment', () => {
      const env = createInnerModelsEnv()
      expect(env.has('ConstructibleUniverse')).toBe(true)
      expect(env.has('InnerModel')).toBe(true)
    })
  })

  describe('HF set operations', () => {
    it('empty set', () => {
      const e = emptySet()
      expect(setCardinality(e)).toBe(0)
      expect(hfSetKey(e)).toBe('{}')
    })

    it('makeSet deduplicates', () => {
      const e = emptySet()
      const s = makeSet([e, e])
      expect(setCardinality(s)).toBe(1)
    })

    it('equality is commutative', () => {
      const e = emptySet()
      const s1 = makeSet([e, makeSet([e])])
      const s2 = makeSet([makeSet([e]), e])
      expect(hfSetEqual(s1, s2)).toBe(true)
    })

    it('membership', () => {
      const e = emptySet()
      const s = makeSet([e])
      expect(hfSetMember(e, s)).toBe(true)
      expect(hfSetMember(s, e)).toBe(false)
    })

    it('subset', () => {
      const e = emptySet()
      const a = makeSet([e])
      const b = makeSet([e, makeSet([e])])
      expect(hfSetSubset(a, b)).toBe(true)
      expect(hfSetSubset(b, a)).toBe(false)
    })

    it('union', () => {
      const e = emptySet()
      const a = makeSet([e])
      const b = makeSet([makeSet([e])])
      expect(setCardinality(hfSetUnion(a, b))).toBe(2)
    })

    it('intersection', () => {
      const e = emptySet()
      const a = makeSet([e, makeSet([e])])
      const b = makeSet([e])
      const inter = hfSetIntersection(a, b)
      expect(setCardinality(inter)).toBe(1)
    })

    it('difference', () => {
      const e = emptySet()
      const a = makeSet([e, makeSet([e])])
      const b = makeSet([e])
      expect(setCardinality(hfSetDifference(a, b))).toBe(1)
    })

    it('power set', () => {
      const s = vonNeumannOrdinal(2)
      const ps = hfPowerSet(s)
      expect(setCardinality(ps)).toBe(4)
    })
  })

  describe('ordinals', () => {
    it('von Neumann ordinal', () => {
      const ord3 = vonNeumannOrdinal(3)
      expect(setCardinality(ord3)).toBe(3)
      expect(setRank(ord3)).toBe(3)
    })
  })

  describe('transitive closure', () => {
    it('computes transitive closure', () => {
      const inner = makeSet([emptySet()])
      const outer = makeSet([inner])
      const tc = transitiveClosure(outer)
      expect(hfSetMember(outer, tc)).toBe(true)
      expect(hfSetMember(inner, tc)).toBe(true)
    })
  })

  describe('constructible universe', () => {
    it('L_0 is empty', () => {
      expect(setCardinality(constructibleLevel(0))).toBe(0)
    })

    it('L_1 = {∅}', () => {
      const L1 = constructibleLevel(1)
      expect(setCardinality(L1)).toBe(1)
      expect(hfSetMember(emptySet(), L1)).toBe(true)
    })

    it('empty set is constructible', () => {
      expect(isConstructible(emptySet(), 1)).toBe(true)
    })
  })

  describe('formulas', () => {
    it('membership formula', () => {
      const e = emptySet()
      const s = makeSet([e])
      expect(formulaMember(0, 1).evaluate([e, s])).toBe(true)
    })

    it('negation', () => {
      const e = emptySet()
      const s = makeSet([e])
      expect(formulaNot(formulaMember(0, 1)).evaluate([e, s])).toBe(false)
    })

    it('bounded exists', () => {
      const e = emptySet()
      const one = makeSet([e])
      const two = makeSet([e, one])
      const f = formulaExistsIn(2, 1, formulaEquals(2, 0))
      expect(f.evaluate([e, two])).toBe(true)
    })
  })

  describe('relative consistency', () => {
    it('L satisfies ZFC', () => {
      expect(relativeConsistencyZFC()).toBe(true)
    })

    it('GCH holds in L', () => {
      expect(gchHoldsInL()).toBe(true)
    })

    it('relative consistency of GCH', () => {
      expect(relativeConsistencyGCH()).toBe(true)
    })

    it('axioms in L', () => {
      expect(axiomsInL().length).toBe(9)
    })
  })

  describe('fine structure', () => {
    it('Jensen J_0 is empty', () => {
      expect(setCardinality(jensenLevel(0))).toBe(0)
    })

    it('projectum', () => {
      expect(projectum(1)).toBe(2)
    })
  })

  describe('absoluteness', () => {
    it('Shoenfield absoluteness', () => {
      expect(shoenfieldAbsoluteness()).toBe(true)
    })

    it('Delta0 is absolute', () => {
      expect(isAbsoluteForInnerModels('Delta0')).toBe(true)
    })
  })

  describe('runInnerModelsTheorems', () => {
    it('passes all theorems', () => {
      const results = runInnerModelsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
