/**
 * Tests for Higher Category Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createHigherCategoryEnv,
  buildSample2Category,
  verifyInterchangeLaw,
  verify2CategoryIdentityLaws,
  buildSampleBicategory,
  verifyPentagonIdentity,
  verifyTriangleIdentityBicat,
  standardSimplex,
  verifySimplicialIdentities,
  verifySimplexCounts,
  buildSampleInfinityGroupoid,
  verifyInverses1,
  verifyInverses2,
  createPathType,
  verifyPathReflexivity,
  verifyPathSymmetry,
  verifyPathTransitivity,
  runHigherCategoryTheorems,
} from '../src/Category/HigherCategory'

describe('Higher Category Theory', () => {
  it('should create environment', () => {
    const env = createHigherCategoryEnv()
    expect(env.has('TwoCategory')).toBe(true)
    expect(env.has('Bicategory')).toBe(true)
    expect(env.has('SimplicialSet')).toBe(true)
    expect(env.has('InfinityGroupoid')).toBe(true)
    expect(env.has('HomotopyType')).toBe(true)
  })

  it('should build a 2-category', () => {
    const cat = buildSample2Category()
    expect(cat.objects).toEqual(['A', 'B'])
    expect(cat.oneMorphisms.length).toBe(4) // f, g, id_A, id_B
    expect(cat.twoMorphisms.length).toBe(3)
  })

  it('should verify interchange law', () => {
    const cat = buildSample2Category()
    const testValues = [0, 1, 2, 3, 5]
    expect(verifyInterchangeLaw(cat, testValues)).toBe(true)
  })

  it('should verify 2-category identity laws', () => {
    const cat = buildSample2Category()
    expect(verify2CategoryIdentityLaws(cat, [0, 1, 2, 3])).toBe(true)
  })

  it('should build a bicategory', () => {
    const bicat = buildSampleBicategory()
    expect(bicat.objects).toEqual(['A', 'B', 'C'])
    expect(bicat.oneMorphisms.length).toBe(6)
  })

  it('should verify pentagon identity', () => {
    const bicat = buildSampleBicategory()
    expect(verifyPentagonIdentity(bicat, [0, 1, 2, 3])).toBe(true)
  })

  it('should verify bicategory triangle identity', () => {
    const bicat = buildSampleBicategory()
    expect(verifyTriangleIdentityBicat(bicat, [0, 1, 2, 3])).toBe(true)
  })

  it('should build standard simplices', () => {
    const ss0 = standardSimplex(0)
    expect(ss0.simplexCounts[0]).toBe(1) // one 0-simplex

    const ss1 = standardSimplex(1)
    expect(ss1.simplexCounts[0]).toBe(2) // two 0-simplices
    expect(ss1.simplexCounts[1]).toBe(1) // one 1-simplex

    const ss2 = standardSimplex(2)
    expect(ss2.simplexCounts[0]).toBe(3) // three 0-simplices (vertices)
    expect(ss2.simplexCounts[1]).toBe(3) // three 1-simplices (edges)
    expect(ss2.simplexCounts[2]).toBe(1) // one 2-simplex (triangle)
  })

  it('should verify simplex counts', () => {
    expect(verifySimplexCounts(0)).toBe(true)
    expect(verifySimplexCounts(1)).toBe(true)
    expect(verifySimplexCounts(2)).toBe(true)
    expect(verifySimplexCounts(3)).toBe(true)
  })

  it('should verify simplicial identities', () => {
    const ss = standardSimplex(2)
    expect(verifySimplicialIdentities(ss)).toBe(true)
  })

  it('should verify infinity-groupoid inverses', () => {
    const gpd = buildSampleInfinityGroupoid()
    expect(verifyInverses1(gpd, [0, 1, 2, 3, 5])).toBe(true)
    expect(verifyInverses2(gpd)).toBe(true)
  })

  it('should verify path type properties', () => {
    const pt = createPathType('Nat', ['0', '1', '2'])
    expect(verifyPathReflexivity(pt)).toBe(true)
    expect(verifyPathSymmetry(pt)).toBe(true)
    expect(verifyPathTransitivity(pt)).toBe(true)
  })

  it('should pass all higher category theorem tests', () => {
    const results = runHigherCategoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem ${r.name} failed`).toBe(true)
    })
  })
})
