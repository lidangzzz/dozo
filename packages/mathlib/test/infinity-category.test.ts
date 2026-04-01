import { describe, it, expect } from 'vitest'
import {
  createInfinityCategoryEnv,
  standardSimplex, emptySimplicialSet, getSimplices, countSimplices,
  verifySimplicialIdentities,
  identitySimplicialMap, composeSimplicialMaps,
  simplicialMapCommutesFace,
  nerve, homotopyCategory, isQuasiCategory, isKanComplex, mappingSpace,
  innerHorn, boundary,
  runInfinityCategoryTheorems
} from '../src/Category/HigherCategoryNew.js'

describe('Category.HigherCategoryNew', () => {
  describe('createInfinityCategoryEnv', () => {
    it('creates environment', () => {
      const env = createInfinityCategoryEnv()
      expect(env.has('SimplicialSet')).toBe(true)
      expect(env.has('QuasiCategory')).toBe(true)
    })
  })

  describe('standard simplex', () => {
    it('delta^0 has 1 simplex', () => {
      const d0 = standardSimplex(0)
      expect(countSimplices(d0, 0)).toBe(1)
    })
    it('delta^1 has 2 vertices and 1 edge', () => {
      const d1 = standardSimplex(1)
      expect(countSimplices(d1, 0)).toBe(2)
      expect(countSimplices(d1, 1)).toBe(1)
    })
    it('delta^2 has 3 vertices and 3 edges', () => {
      const d2 = standardSimplex(2)
      expect(countSimplices(d2, 0)).toBe(3)
      expect(countSimplices(d2, 1)).toBe(3)
      expect(countSimplices(d2, 2)).toBe(1)
    })
    it('delta^3 has correct structure', () => {
      const d3 = standardSimplex(3)
      expect(countSimplices(d3, 0)).toBe(4)
      expect(countSimplices(d3, 1)).toBe(6)
      expect(countSimplices(d3, 2)).toBe(4)
      expect(countSimplices(d3, 3)).toBe(1)
    })
  })

  describe('face maps', () => {
    it('removes vertex', () => {
      const d2 = standardSimplex(2)
      expect(d2.faceMap(2, 0, '012')).toBe('12')
    })
    it('degeneracy repeats vertex', () => {
      const d1 = standardSimplex(1)
      expect(d1.degeneracyMap(0, 0, '0')).toBe('00')
    })
  })

  describe('simplicial identities', () => {
    it('hold for delta^2', () => {
      const d2 = standardSimplex(2)
      expect(verifySimplicialIdentities(d2, 2)).toBe(true)
    })
  })

  describe('identity simplicial map', () => {
    it('preserves simplices', () => {
      const d1 = standardSimplex(1)
      const id = identitySimplicialMap(d1)
      expect(id.mapSimplex(1, '01')).toBe('01')
    })
  })

  describe('compose simplicial maps', () => {
    it('composes correctly', () => {
      const d1 = standardSimplex(1)
      const id = identitySimplicialMap(d1)
      const comp = composeSimplicialMaps(id, id)
      expect(comp.mapSimplex(0, '0')).toBe('0')
    })
  })

  describe('nerve', () => {
    it('creates nerve from category', () => {
      const objects = ['A', 'B']
      const morphisms = [
        { name: 'f', dom: 'A', cod: 'B' },
        { name: 'id_A', dom: 'A', cod: 'A' },
        { name: 'id_B', dom: 'B', cod: 'B' },
      ]
      const N = nerve(objects, morphisms)
      expect(countSimplices(N, 0)).toBe(2)
      expect(countSimplices(N, 1)).toBe(3)
    })
    it('nerve is quasi-category', () => {
      const objects = ['A', 'B']
      const morphisms = [
        { name: 'f', dom: 'A', cod: 'B' },
        { name: 'id_A', dom: 'A', cod: 'A' },
        { name: 'id_B', dom: 'B', cod: 'B' },
      ]
      const N = nerve(objects, morphisms)
      expect(isQuasiCategory(N)).toBe(true)
    })
  })

  describe('homotopy category', () => {
    it('computes homotopy category', () => {
      const objects = ['A', 'B']
      const morphisms = [
        { name: 'f', dom: 'A', cod: 'B' },
        { name: 'id_A', dom: 'A', cod: 'A' },
        { name: 'id_B', dom: 'B', cod: 'B' },
      ]
      const N = nerve(objects, morphisms)
      const hC = homotopyCategory(N)
      expect(hC.objects.length).toBe(2)
      expect(hC.morphisms.length).toBe(3)
    })
  })

  describe('inner horn', () => {
    it('has correct structure', () => {
      const horn = innerHorn(2, 1)
      expect(countSimplices(horn, 0)).toBe(3)
      expect(countSimplices(horn, 1)).toBe(2)
      // missing the 1 of 3 faces
    })
  })

  describe('boundary', () => {
    it('has correct structure', () => {
      const bdy = boundary(2)
      expect(countSimplices(bdy, 0)).toBe(3)
      expect(countSimplices(bdy, 1)).toBe(3)
      // all faces but no interior
    })
  })

  describe('runInfinityCategoryTheorems', () => {
    it('passes all theorems', () => {
      const results = runInfinityCategoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
