/**
 * Tests for Category Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCategoryEnv,
  createFnCategory,
  discreteCategory,
  identity_left,
  identity_right,
  associativity,
  monoidLaws,
  numberAddMonoid,
  numberMulMonoid,
  stringConcatMonoid,
  booleanAndMonoid,
  booleanOrMonoid,
  arrayConcatMonoid,
  cat_id_left,
  cat_id_right,
  cat_assoc,
  monoid_add_laws,
  monoid_mul_laws,
  monoid_string_laws,
  monoid_and_laws,
  monoid_or_laws,
  monoid_array_laws,
  runCategoryTheorems
} from '../src/Category/Basic'

describe('Category Theory', () => {
  it('should create environment', () => {
    const env = createCategoryEnv()
    expect(env.has('Category')).toBe(true)
    expect(env.has('Functor')).toBe(true)
    expect(env.has('NaturalTransformation')).toBe(true)
  })

  it('should create function category', () => {
    const cat = createFnCategory()
    expect(cat.objects.size).toBe(3)
  })

  it('should create discrete category', () => {
    const cat = discreteCategory([1, 2, 3])
    expect(cat.objects.size).toBe(3)
  })

  it('should satisfy identity laws for functions', () => {
    const cat = createFnCategory()
    const f = (x: number) => x * 2
    const eq = (a: (x: number) => number, b: (x: number) => number) => {
      for (let x = 0; x < 10; x++) {
        if (a(x) !== b(x)) return false
      }
      return true
    }

    expect(identity_left(cat, 0, f, eq)).toBe(true)
    expect(identity_right(cat, 0, f, eq)).toBe(true)
  })

  it('should satisfy associativity', () => {
    const f = (x: number) => x + 1
    const g = (x: number) => x * 2
    const h = (x: number) => x * x
    const compose = (a: (x: number) => number, b: (x: number) => number) => (x: number) => a(b(x))
    const eq = (a: (x: number) => number, b: (x: number) => number) => {
      for (let x = 0; x < 10; x++) {
        if (a(x) !== b(x)) return false
      }
      return true
    }

    expect(associativity(compose, f, g, h, eq)).toBe(true)
  })

  it('should satisfy monoid laws for addition', () => {
    const laws = monoidLaws(numberAddMonoid, (a, b) => a === b, 3, 5, 7)
    expect(laws.leftIdentity).toBe(true)
    expect(laws.rightIdentity).toBe(true)
    expect(laws.associativity).toBe(true)
    expect(laws.commutativity).toBe(true)
  })

  it('should satisfy monoid laws for multiplication', () => {
    const laws = monoidLaws(numberMulMonoid, (a, b) => a === b, 3, 5, 7)
    expect(laws.leftIdentity).toBe(true)
    expect(laws.rightIdentity).toBe(true)
    expect(laws.associativity).toBe(true)
  })

  it('should satisfy monoid laws for string concatenation', () => {
    const laws = monoidLaws(stringConcatMonoid, (a, b) => a === b, 'hello', 'world', '!')
    expect(laws.leftIdentity).toBe(true)
    expect(laws.rightIdentity).toBe(true)
    expect(laws.associativity).toBe(true)
  })

  it('should satisfy monoid laws for boolean AND', () => {
    const laws = monoidLaws(booleanAndMonoid, (a, b) => a === b, true, false)
    expect(laws.leftIdentity).toBe(true)
    expect(laws.rightIdentity).toBe(true)
    expect(laws.associativity).toBe(true)
  })

  it('should satisfy monoid laws for boolean OR', () => {
    const laws = monoidLaws(booleanOrMonoid, (a, b) => a === b, true, false)
    expect(laws.leftIdentity).toBe(true)
    expect(laws.rightIdentity).toBe(true)
    expect(laws.associativity).toBe(true)
  })

  it('should satisfy monoid laws for array concatenation', () => {
    const eq = (a: any[], b: any[]) => JSON.stringify(a) === JSON.stringify(b)
    const laws = monoidLaws(arrayConcatMonoid, eq, [1, 2], [3, 4], [5])
    expect(laws.leftIdentity).toBe(true)
    expect(laws.rightIdentity).toBe(true)
    expect(laws.associativity).toBe(true)
  })

  it('should pass all category theorem tests', () => {
    const results = runCategoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
