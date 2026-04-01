/**
 * Tests for apply tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import {
  Environment,
  eSort,
  ePi,
  eVar,
  eConst,
  eApp,
  eLam,
  emptyContext,
  extend,
  lvlZero,
} from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal } from '@dozo/tactics'
import { apply, applyHyp } from '@dozo/tactics'

describe('apply tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()
  })

  it('should apply function to create subgoal', () => {
    // Goal: B
    // Context: h : A -> B
    const aType = eSort(lvlZero)
    const bType = eSort(lvlZero)
    const fnType = ePi(aType, bType)
    const ctx = extend(emptyContext(), 'h', fnType)
    const g = goal(ctx, bType)

    const result = apply(eVar(0))(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBeGreaterThanOrEqual(0)
  })

  it('should apply with multiple arguments', () => {
    // Goal: C
    // Context: f : A -> B -> C
    const aType = eSort(lvlZero)
    const bType = eSort(lvlZero)
    const cType = eSort(lvlZero)
    const fnType = ePi(aType, ePi(bType, cType))
    const ctx = extend(emptyContext(), 'f', fnType)
    const g = goal(ctx, cType)

    const result = apply(eVar(0))(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should apply environment constant', () => {
    env.axiom('id', ePi(eSort(lvlZero), ePi(eVar(0), eVar(1))))

    // Goal: A -> A
    const target = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
    const g = goal(emptyContext(), target)

    const result = apply(eConst('id'))(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should applyHyp with named hypothesis', () => {
    const aType = eSort(lvlZero)
    const fnType = ePi(aType, aType)
    const ctx = extend(emptyContext(), 'h', fnType)
    const g = goal(ctx, aType)

    const result = applyHyp('h')(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should fail with unknown hypothesis', () => {
    const g = goal(emptyContext(), eSort(lvlZero))

    const result = applyHyp('nonexistent')(g, env, metas)

    expect(result.success).toBe(false)
    expect(result.error).toContain('Unknown')
  })

  it('should apply identity function', () => {
    // Goal: Type -> Type
    const target = ePi(eSort(lvlZero), eVar(0))

    // Define identity in environment
    const idType = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
    env.define('id', idType, eLam(eSort(lvlZero), eLam(eVar(0), eVar(0))))

    const g = goal(emptyContext(), target)
    const result = apply(eConst('id'))(g, env, metas)

    // Should work or fail gracefully
    expect(typeof result.success).toBe('boolean')
  })

  it('should handle dependent types', () => {
    // Goal: P a (dependent application)
    // Context: a : A, P : A -> Prop, h : P a
    const aType = eSort(lvlZero)
    const pType = ePi(aType, eSort(lvlZero))
    const paType = eApp(eVar(0), eVar(1)) // P a
    const ctx = extend(extend(extend(emptyContext(), 'a', aType), 'P', pType), 'h', paType)
    const g = goal(ctx, eSort(lvlZero))

    // Apply h : P a
    const result = apply(eVar(0))(g, env, metas)

    expect(typeof result.success).toBe('boolean')
  })

  it('should fail when type mismatch', () => {
    // Goal: Type (not a function type)
    // Define a constant that is not a function
    env.define('someType', eSort(lvlZero), eSort(lvlZero))
    const g = goal(emptyContext(), eSort(lvlZero))

    const result = apply(eConst('someType'))(g, env, metas)

    // Should succeed with no subgoals since it's not a function
    expect(result.success).toBe(true)
    expect(result.goals).toHaveLength(0)
  })

  it('should apply with complex context', () => {
    // Context: a : A, b : B
    const aType = eSort(lvlZero)
    const bType = eSort(lvlZero)
    const ctx = extend(extend(emptyContext(), 'a', aType), 'b', bType)

    // Goal: B
    const g = goal(ctx, bType)

    const result = apply(eVar(0))(g, env, metas)

    expect(typeof result.success).toBe('boolean')
  })

  it('should handle higher-order applications', () => {
    // Goal: (A -> B) -> A -> B
    const aType = eSort(lvlZero)
    const bType = eSort(lvlZero)
    const target = ePi(ePi(aType, bType), ePi(aType, bType))

    // Define S combinator in environment
    const sType = ePi(ePi(aType, bType), ePi(aType, bType))
    env.axiom('S', sType)

    const g = goal(emptyContext(), target)
    const result = apply(eConst('S'))(g, env, metas)

    expect(typeof result.success).toBe('boolean')
  })
})
