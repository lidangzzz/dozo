/**
 * Tests for Functor Category Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createFunctorCategoryEnv,
  createNatTrans,
  verifyNaturality,
  verticalCompose,
  identityNatTrans,
  yonedaEmbedding,
  verifyYonedaBijection,
  createFunctorCategory,
  verifyTriangleIdentities,
  freeForgetfulAdjunction,
  representablePresheaf,
  verifyPresheafFunctoriality,
  isRepresentable,
  buildTestCategory,
  runFunctorCategoryTheorems,
  type SmallFunctor,
} from '../src/Category/FunctorCategory'

describe('Functor Category', () => {
  it('should create environment', () => {
    const env = createFunctorCategoryEnv()
    expect(env.has('FunctorCategory')).toBe(true)
    expect(env.has('NaturalTransformation')).toBe(true)
    expect(env.has('Presheaf')).toBe(true)
    expect(env.has('Representable')).toBe(true)
    expect(env.has('Yoneda')).toBe(true)
    expect(env.has('AdjointFunctor')).toBe(true)
  })

  it('should build a test category', () => {
    const cat = buildTestCategory()
    expect(cat.objects).toEqual(['A', 'B'])
    expect(cat.morphisms.length).toBe(2)
  })

  it('should verify naturality of identity natural transformation', () => {
    const cat = buildTestCategory()
    const idFunctor: SmallFunctor = {
      mapObj: (obj: string) => obj,
      mapMorph: (f: (x: number) => number) => f,
    }
    const idNT = identityNatTrans(idFunctor, cat.objects)
    expect(verifyNaturality(idNT, cat.morphisms, [0, 1, 2, 3])).toBe(true)
  })

  it('should compose natural transformations vertically', () => {
    const cat = buildTestCategory()
    const idFunctor: SmallFunctor = {
      mapObj: (obj: string) => obj,
      mapMorph: (f: (x: number) => number) => f,
    }
    const nt1 = identityNatTrans(idFunctor, cat.objects)
    const nt2 = identityNatTrans(idFunctor, cat.objects)
    const composed = verticalCompose(nt1, nt2)
    expect(composed).not.toBeNull()
    expect(verifyNaturality(composed!, cat.morphisms, [0, 1, 2, 3])).toBe(true)
  })

  it('should compute Yoneda embedding', () => {
    const cat = buildTestCategory()
    const embedding = yonedaEmbedding(cat)
    expect(embedding.has('A')).toBe(true)
    expect(embedding.has('B')).toBe(true)
    expect(embedding.get('A')!.get('A')!.length).toBeGreaterThanOrEqual(1) // id_A
    expect(embedding.get('A')!.get('B')!.length).toBeGreaterThanOrEqual(1) // g: B -> A
  })

  it('should verify Yoneda bijection', () => {
    const cat = buildTestCategory()
    expect(verifyYonedaBijection(cat)).toBe(true)
  })

  it('should create functor category', () => {
    const cat = buildTestCategory()
    const functorCat = createFunctorCategory(cat)
    expect(functorCat.functors.length).toBeGreaterThanOrEqual(3) // identity + 2 constant
    expect(functorCat.natTransformations.length).toBeGreaterThanOrEqual(1)
  })

  it('should verify triangle identities for adjunction', () => {
    const adj = freeForgetfulAdjunction()
    expect(verifyTriangleIdentities(adj, [0, 1, 2, 3, 5])).toBe(true)
  })

  it('should verify presheaf functoriality', () => {
    const cat = buildTestCategory()
    const presheaf = representablePresheaf(cat, 'A')
    expect(verifyPresheafFunctoriality(presheaf, cat)).toBe(true)
  })

  it('should detect representable presheaf', () => {
    const cat = buildTestCategory()
    const presheafA = representablePresheaf(cat, 'A')
    expect(isRepresentable(presheafA, cat)).toBe('A')
  })

  it('should pass all functor category theorem tests', () => {
    const results = runFunctorCategoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach((r: { name: string; result: boolean }) => {
      expect(r.result, `Theorem ${r.name} failed`).toBe(true)
    })
  })
})
