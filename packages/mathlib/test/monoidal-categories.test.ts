/**
 * Tests for Monoidal Categories (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMonoidalCategoriesEnv,
  MonoidalCategory,
  createSetMonoidalCategory,
  createListMonoidalCategory,
  checkPentagon,
  checkTriangle,
  BraidedMonoidalCategory,
  SymmetricMonoidalCategory,
  ClosedMonoidalCategory,
  createCartesianClosedCategory,
  MonoidalFunctor,
  runMonoidalCategoriesTheorems
} from '../src/Category/MonoidalCategories'

describe('Monoidal Categories', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createMonoidalCategoriesEnv()
      expect(env.has('MonoidalCategory')).toBe(true)
      expect(env.has('TensorProduct')).toBe(true)
      expect(env.has('UnitObject')).toBe(true)
      expect(env.has('Associator')).toBe(true)
    })
  })

  describe('Set Monoidal Category', () => {
    it('should create a set monoidal category', () => {
      const cat = createSetMonoidalCategory()
      expect(cat.unit).toBeInstanceOf(Set)
      expect(typeof cat.tensor).toBe('function')
    })

    it('should have tensor product of sets', () => {
      const cat = createSetMonoidalCategory()
      const a = new Set([1, 2])
      const b = new Set([3, 4])
      const tensor = cat.tensor(a, b)
      expect(tensor.size).toBe(4)
      expect(tensor.has(1)).toBe(true)
      expect(tensor.has(2)).toBe(true)
      expect(tensor.has(3)).toBe(true)
      expect(tensor.has(4)).toBe(true)
    })

    it('should have unit object', () => {
      const cat = createSetMonoidalCategory()
      expect(cat.unit.size).toBe(0)
    })
  })

  describe('List Monoidal Category', () => {
    it('should create a list monoidal category', () => {
      const cat = createListMonoidalCategory()
      expect(Array.isArray(cat.unit)).toBe(true)
      expect(cat.unit.length).toBe(0)
    })

    it('should have tensor product as concatenation', () => {
      const cat = createListMonoidalCategory()
      const a = [1, 2]
      const b = [3, 4]
      const tensor = cat.tensor(a, b)
      expect(tensor).toEqual([1, 2, 3, 4])
    })

    it('should have associator', () => {
      const cat = createListMonoidalCategory()
      expect(typeof cat.associator).toBe('function')
    })

    it('should have left unitor', () => {
      const cat = createListMonoidalCategory()
      expect(typeof cat.leftUnitor).toBe('function')
    })

    it('should have right unitor', () => {
      const cat = createListMonoidalCategory()
      expect(typeof cat.rightUnitor).toBe('function')
    })
  })

  describe('Coherence Conditions', () => {
    it('should check pentagon identity', () => {
      const cat = createSetMonoidalCategory()
      const a = new Set([1])
      const b = new Set([2])
      const c = new Set([3])
      const d = new Set([4])
      expect(checkPentagon(cat, a, b, c, d)).toBe(true)
    })

    it('should check triangle identity', () => {
      const cat = createListMonoidalCategory()
      expect(checkTriangle(cat, [1], [2])).toBe(true)
    })
  })

  describe('Closed Monoidal Category', () => {
    it('should create cartesian closed category', () => {
      const cat = createCartesianClosedCategory()
      expect(typeof cat.internalHom).toBe('function')
      expect(typeof cat.curry).toBe('function')
      expect(typeof cat.eval).toBe('function')
    })

    it('should have internal hom', () => {
      const cat = createCartesianClosedCategory()
      const a = 1
      const b = 2
      const hom = cat.internalHom(a, b)
      expect(typeof hom).toBe('function')
    })

    it('should have currying', () => {
      const cat = createCartesianClosedCategory()
      const f = (x: [number, number]) => x[0] + x[1]
      const curried = cat.curry(f)
      expect(typeof curried).toBe('function')
      const partiallyApplied = curried(5)
      expect(typeof partiallyApplied).toBe('function')
    })

    it('should have evaluation', () => {
      const cat = createCartesianClosedCategory()
      const a = 5
      const b = 3
      const evalMap = cat.eval(a, b)
      expect(typeof evalMap).toBe('function')
    })
  })

  describe('Theorems', () => {
    it('should pass all monoidal category theorems', () => {
      const results = runMonoidalCategoriesTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
