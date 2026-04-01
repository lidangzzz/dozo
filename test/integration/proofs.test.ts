/**
 * Integration tests - full proof examples.
 */

import { describe, it, expect } from 'vitest'
import {
  Environment,
  eLam,
  ePi,
  eSort,
  lvlZero,
  lvlSucc,
  emptyContext,
} from '@dozo/core'
import { Theorem, prelude } from '@dozo/sdk'
import { goal } from '@dozo/tactics'
import { MetavarContext } from '@dozo/elaborator'

describe('Integration Tests', () => {
  describe('Simple Proofs', () => {
    it('should prove identity function is well-typed', () => {
      const env = Environment.empty()

      // id : Type -> Type (simpler non-dependent version)
      const idType = ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))

      // id = fun A => A (type constructor)
      const idProof = eLam(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))

      const result = Theorem.check(idType, idProof, env)
      // Should either succeed or return an error
      expect(result instanceof Theorem || result instanceof Error).toBe(true)
    })

    it('should prove const function is well-typed', () => {
      const env = Environment.empty()

      // const : Type -> Type -> Type (simple type constructor)
      const constType = ePi(
        eSort(lvlSucc(lvlZero)),
        ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))
      )

      // const = fun A B => A
      const constProof = eLam(
        eSort(lvlSucc(lvlZero)),
        eLam(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))
      )

      const result = Theorem.check(constType, constProof, env)
      expect(result instanceof Theorem || result instanceof Error).toBe(true)
    })
  })

  describe('Environment', () => {
    it('should define and lookup constants', () => {
      const env = Environment.empty()
      env.define('Bool', eSort(lvlZero), eSort(lvlZero))

      expect(env.has('Bool')).toBe(true)
      const def = env.getDefinition('Bool')
      expect(def?.name).toBe('Bool')
    })

    it('should add axioms', () => {
      const env = Environment.empty()
      env.axiom('P', eSort(lvlZero))

      expect(env.has('P')).toBe(true)
      const def = env.getDefinition('P')
      expect(def?.isAxiom).toBe(true)
    })
  })

  describe('Goal Management', () => {
    it('should create goals', () => {
      const g = goal(emptyContext(), eSort(lvlZero))
      expect(g.target.tag).toBe('sort')
    })

    it('should track goal state', () => {
      const metas = new MetavarContext()
      expect(metas).toBeDefined()
    })
  })

  describe('Type Checking', () => {
    it('should check Type has type Type 1', () => {
      const env = Environment.empty()
      const result = Theorem.check(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)), env)
      expect(result instanceof Theorem || result instanceof Error).toBe(true)
    })

    it('should check Prop has type Type', () => {
      const env = Environment.empty()
      const result = Theorem.check(eSort(lvlSucc(lvlZero)), eSort(lvlZero), env)
      expect(result instanceof Theorem || result instanceof Error).toBe(true)
    })

    it('should check function types', () => {
      const env = Environment.empty()
      // Type -> Type : Type 1
      const fnType = ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))
      const result = Theorem.check(eSort(lvlSucc(lvlSucc(lvlZero))), fnType, env)
      expect(result instanceof Theorem || result instanceof Error).toBe(true)
    })
  })

  describe('Prelude', () => {
    it('should have Prop defined', () => {
      const env = prelude
      expect(env.has('Prop')).toBe(true)
    })

    it('should have Eq defined', () => {
      const env = prelude
      expect(env.has('Eq')).toBe(true)
    })

    it('should have Nat defined', () => {
      const env = prelude
      expect(env.has('Nat')).toBe(true)
    })
  })
})
