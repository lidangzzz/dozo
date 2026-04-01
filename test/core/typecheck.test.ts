/**
 * Tests for type checking.
 */

import { describe, it, expect } from 'vitest'
import {
  eVar,
  eLam,
  eApp,
  ePi,
  eSort,
  eConst,
  lvlZero,
  lvlSucc,
  Environment,
  emptyContext,
} from '@dozo/core'
import { infer, check, typeCheck, TypeError } from '@dozo/core'

describe('Type Checking', () => {
  describe('infer', () => {
    it('should infer type of sorts', () => {
      // Type : Type 1
      const e = eSort(lvlSucc(lvlZero))
      const type = infer(e, emptyContext(), Environment.empty())
      expect(type.tag).toBe('sort')
    })

    it('should infer type of Pi types', () => {
      // (x : Type) -> Type : Type 1
      const e = ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))
      const type = infer(e, emptyContext(), Environment.empty())
      expect(type.tag).toBe('sort')
    })

    it('should infer type of applications', () => {
      // Test with a variable from context
      const env = Environment.empty()
      // Define id : A -> A where A : Prop
      env.axiom('A', eSort(lvlZero))
      env.define('id', ePi(eConst('A'), eConst('A')), eLam(eConst('A'), eVar(0)))

      // Context: x : A
      const ctx = [{ name: 'x', type: eConst('A') }]
      // id x : A
      const e = eApp(eConst('id'), eVar(0))
      const type = infer(e, ctx, env)
      expect(type.tag).toBe('const')
    })
  })

  describe('check', () => {
    it('should check identity function', () => {
      // fun (x : Type) => x : Type -> Type
      const fn = eLam(eSort(lvlSucc(lvlZero)), eVar(0))
      const type = ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))

      expect(() => check(fn, type, emptyContext(), Environment.empty())).not.toThrow()
    })

    it('should reject ill-typed applications', () => {
      // Type should not be applicable
      const e = eApp(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))

      expect(() => infer(e, emptyContext(), Environment.empty())).toThrow(TypeError)
    })
  })

  describe('typeCheck', () => {
    it('should type check closed terms', () => {
      const result = typeCheck(eSort(lvlSucc(lvlZero)))
      expect(result.success).toBe(true)
      expect(result.type).toBeDefined()
    })

    it('should fail for open terms', () => {
      const result = typeCheck(eVar(0))
      expect(result.success).toBe(false)
    })
  })

  describe('Environment integration', () => {
    it('should resolve constants from environment', () => {
      const env = Environment.empty()
      env.define('X', eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))

      const result = typeCheck(eConst('X'), env)
      expect(result.success).toBe(true)
    })
  })
})
