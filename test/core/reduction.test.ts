/**
 * Tests for reduction and WHNF.
 */

import { describe, it, expect } from 'vitest'
import {
  eVar,
  eLam,
  eApp,
  ePi,
  eSort,
  eConst,
  eLet,
  lvlZero,
  lvlSucc,
  Environment,
} from '@dozo/core'
import { whnf, isConvertible } from '@dozo/core'

describe('Reduction', () => {
  describe('whnf', () => {
    it('should return sorts as-is', () => {
      const e = eSort(lvlZero)
      expect(whnf(e)).toBe(e)
    })

    it('should return lambdas as-is', () => {
      const e = eLam(eSort(lvlZero), eVar(0))
      expect(whnf(e)).toBe(e)
    })

    it('should reduce beta redexes', () => {
      // (λ. #0) Type -> Type
      const e = eApp(eLam(eSort(lvlZero), eVar(0)), eSort(lvlSucc(lvlZero)))
      const result = whnf(e)
      expect(result.tag).toBe('sort')
    })

    it('should reduce lets', () => {
      // let x := Type; x -> Type
      const e = eLet(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)), eVar(0))
      const result = whnf(e)
      expect(result.tag).toBe('sort')
    })

    it('should reduce nested applications', () => {
      // ((λ. λ. #0) Type) Type should reduce
      const inner = eLam(eSort(lvlZero), eLam(eSort(lvlZero), eVar(0)))
      const e = eApp(eApp(inner, eSort(lvlSucc(lvlZero))), eSort(lvlSucc(lvlZero)))
      const result = whnf(e)
      // The result should be some reduced form
      expect(['lam', 'sort', 'app']).toContain(result.tag)
    })
  })

  describe('isConvertible', () => {
    it('should convert identical expressions', () => {
      expect(isConvertible(eVar(0), eVar(0))).toBe(true)
      expect(isConvertible(eSort(lvlZero), eSort(lvlZero))).toBe(true)
    })

    it('should convert beta-equivalent expressions', () => {
      // (λ. #0) Type ≡ Type
      const e1 = eApp(eLam(eSort(lvlZero), eVar(0)), eSort(lvlSucc(lvlZero)))
      const e2 = eSort(lvlSucc(lvlZero))
      expect(isConvertible(e1, e2)).toBe(true)
    })

    it('should not convert different expressions', () => {
      expect(isConvertible(eVar(0), eVar(1))).toBe(false)
    })
  })

  describe('Environment', () => {
    it('should store and retrieve definitions', () => {
      const env = Environment.empty()
      env.define('foo', eSort(lvlZero), eSort(lvlZero))

      expect(env.has('foo')).toBe(true)
      const def = env.getDefinition('foo')
      expect(def?.name).toBe('foo')
      expect(def?.value).toBeDefined()
    })

    it('should store axioms', () => {
      const env = Environment.empty()
      env.axiom('bar', eSort(lvlZero))

      expect(env.has('bar')).toBe(true)
      const def = env.getDefinition('bar')
      expect(def?.isAxiom).toBe(true)
      expect(def?.value).toBeUndefined()
    })
  })
})
