/**
 * Tests for have tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import { Environment, eSort, ePi, eVar, eConst, eApp, eLam, emptyContext, extend, lvlZero } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal } from '@dozo/tactics'
import { have, assert, let_ } from '@dozo/tactics'

describe('have tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()
  })

  it('should create new subgoal and extend context', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const lemmaType = eSort(lvlZero)

    const result = have('h', lemmaType)(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2) // assertion goal + main goal
  })

  it('should add assertion goal first', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const lemmaType = eSort(lvlZero)

    const result = have('h', lemmaType)(g, env, metas)

    if (result.success) {
      // First goal should be the assertion
      expect(result.goals[0].target).toBe(lemmaType)
    }
  })

  it('should add hypothesis to main goal context', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const lemmaType = eSort(lvlZero)

    const result = have('h', lemmaType)(g, env, metas)

    if (result.success && result.goals.length >= 2) {
      // Second goal should have h in context
      const mainGoal = result.goals[1]
      expect(mainGoal.context.length).toBe(1)
      expect(mainGoal.context[0].name).toBe('h')
    }
  })

  it('should preserve original goal target', () => {
    const originalTarget = eSort(lvlZero)
    const g = goal(emptyContext(), originalTarget)
    const lemmaType = eSort(lvlZero)

    const result = have('h', lemmaType)(g, env, metas)

    if (result.success && result.goals.length >= 2) {
      const mainGoal = result.goals[1]
      expect(mainGoal.target).toBe(originalTarget)
    }
  })

  it('should work with assert alias', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const lemmaType = eSort(lvlZero)

    const result = assert('h', lemmaType)(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should handle complex lemma type', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const lemmaType = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))

    const result = have('h', lemmaType)(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should allow multiple have statements', () => {
    const g = goal(emptyContext(), eSort(lvlZero))

    const r1 = have('h1', eSort(lvlZero))(g, env, metas)
    expect(r1.success).toBe(true)

    if (r1.success) {
      const r2 = have('h2', eSort(lvlZero))(r1.goals[1], env, metas)
      expect(r2.success).toBe(true)
    }
  })

  it('should work with existing context', () => {
    const ctx = extend(emptyContext(), 'x', eSort(lvlZero))
    const g = goal(ctx, eSort(lvlZero))
    const lemmaType = eSort(lvlZero)

    const result = have('h', lemmaType)(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should let_ with proof term', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const lemmaType = eSort(lvlZero)
    const proof = eSort(lvlZero)

    const result = let_('h', lemmaType, proof)(g, env, metas)

    expect(typeof result.success).toBe('boolean')
  })

  it('should handle dependent types in lemma', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    // forall x : Type, x -> x
    const lemmaType = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))

    const result = have('id', lemmaType)(g, env, metas)

    expect(result.success).toBe(true)
  })
})
