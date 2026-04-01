import { describe, it, expect } from 'vitest'
import {
  createForcingEnv,
  leq,
  lt,
  isValidElement,
  downset,
  upset,
  isValidPoset,
  compatible,
  isMaximal,
  isMinimal,
  emptyCohenCondition,
  extendCohen,
  cohenExtends,
  cohenForcing,
  isGenericFilter,
  allFilters,
  genericFilter,
  booleanValuedModel,
  bvAnd,
  bvOr,
  bvNot,
  bvIsTop,
  productForcing,
  martinAxiom,
  collapseForcing,
  chIndependence,
  forcingRelation,
  runForcingTheorems,
} from '../src/SetTheory/Forcing'
import type { FinitePoset, ForcingFormula } from '../src/SetTheory/Forcing'

describe('Forcing', () => {
  const chain3: FinitePoset = {
    elements: [0, 1, 2],
    order: [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]],
  }

  const antichain2: FinitePoset = {
    elements: [0, 1],
    order: [[0, 0], [1, 1]],
  }

  it('creates environment', () => {
    const env = createForcingEnv()
    expect(env.has('Forcing')).toBe(true)
    expect(env.has('GenericFilter')).toBe(true)
    expect(env.has('BooleanValued')).toBe(true)
  })

  it('poset ordering', () => {
    expect(leq(chain3, 0, 1)).toBe(true)
    expect(leq(chain3, 1, 0)).toBe(false)
    expect(leq(chain3, 0, 0)).toBe(true)
  })

  it('strict ordering', () => {
    expect(lt(chain3, 0, 1)).toBe(true)
    expect(lt(chain3, 0, 0)).toBe(false)
    expect(lt(chain3, 2, 0)).toBe(false)
  })

  it('valid element', () => {
    expect(isValidElement(chain3, 1)).toBe(true)
    expect(isValidElement(chain3, 5)).toBe(false)
  })

  it('downset and upset', () => {
    const ds = downset(chain3, 1)
    expect(ds).toContain(0)
    expect(ds).toContain(1)
    const us = upset(chain3, 1)
    expect(us).toContain(1)
    expect(us).toContain(2)
  })

  it('valid poset', () => {
    expect(isValidPoset(chain3)).toBe(true)
    expect(isValidPoset(antichain2)).toBe(true)
  })

  it('compatible elements', () => {
    expect(compatible(antichain2, 0, 1)).toBeNull()
  })

  it('maximal and minimal', () => {
    expect(isMaximal(chain3, 2)).toBe(true)
    expect(isMaximal(chain3, 0)).toBe(false)
    expect(isMinimal(chain3, 0)).toBe(true)
    expect(isMinimal(chain3, 2)).toBe(false)
  })

  it('Cohen conditions', () => {
    const p = emptyCohenCondition()
    expect(p.mapping.size).toBe(0)
    const q = extendCohen(p, 0, 1)
    expect(q.mapping.get(0)).toBe(1)
    expect(cohenExtends(q, p)).toBe(true)
    expect(cohenExtends(p, q)).toBe(false)
  })

  it('Cohen forcing builds function', () => {
    const p1 = emptyCohenCondition()
    const p2 = extendCohen(p1, 0, 1)
    const p3 = extendCohen(p2, 1, 0)
    const f = cohenForcing([p1, p2, p3])
    expect(f.get(0)).toBe(1)
    expect(f.get(1)).toBe(0)
  })

  it('generic filter', () => {
    const filter = [0, 1, 2]
    expect(isGenericFilter(chain3, filter)).toBe(true)
  })

  it('all filters', () => {
    const filters = allFilters(chain3)
    expect(filters.length).toBeGreaterThan(0)
  })

  it('genericFilter finds a filter', () => {
    const denseSets: number[][][] = [[[0, 1, 2]], [[1, 2]]]
    const gf = genericFilter(chain3, denseSets)
    expect(gf.length).toBeGreaterThan(0)
  })

  it('boolean-valued model', () => {
    const bv = booleanValuedModel([0, 1, 2], x => x > 0)
    expect(bv).toBeInstanceOf(Set)
    expect(bv.size).toBe(2)
  })

  it('boolean operations', () => {
    const a = new Set([0, 1])
    const b = new Set([1, 2])
    expect(bvAnd(a, b)).toEqual(new Set([1]))
    expect(bvOr(a, b)).toEqual(new Set([0, 1, 2]))
    expect(bvNot([0, 1, 2], a)).toEqual(new Set([2]))
  })

  it('bvIsTop', () => {
    expect(bvIsTop([0, 1, 2], new Set([0, 1, 2]))).toBe(true)
    expect(bvIsTop([0, 1, 2], new Set([0, 1]))).toBe(false)
  })

  it('collapse forcing', () => {
    expect(collapseForcing([1, 2, 3], [4, 5])).toBe(true)
    expect(collapseForcing([1], [2, 3])).toBe(false)
  })

  it('CH independence demonstration', () => {
    expect(chIndependence(3)).toBe(true)
  })

  it('product forcing', () => {
    const prod = productForcing(antichain2, antichain2)
    expect(isValidPoset(prod)).toBe(true)
  })

  it('Martin axiom for finite poset', () => {
    expect(martinAxiom(chain3, 5)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runForcingTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
