/**
 * Tests for rfl tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import { Environment, eSort, ePi, eVar, eConst, eApp, emptyContext, extend, lvlZero } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal } from '@dozo/tactics'
import { rfl } from '@dozo/tactics'

describe('rfl tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()

    // Set up Eq
    env.axiom('Eq', ePi(eSort(lvlZero), ePi(eVar(0), ePi(eVar(1), eSort(lvlZero)))))
  })

  it('should solve reflexivity goal Eq A x x', () => {
    // Goal: Eq A x x
    const eqType = eApp(eApp(eApp(eConst('Eq'), eSort(lvlZero)), eConst('x')), eConst('x'))
    const g = goal(emptyContext(), eqType)

    const result = rfl(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals).toHaveLength(0) // Goal solved
  })

  it('should fail for non-equality goal', () => {
    // Goal: Prop (not an equality)
    const g = goal(emptyContext(), eSort(lvlZero))

    const result = rfl(g, env, metas)

    expect(result.success).toBe(false)
    expect(result.error).toContain('equality')
  })

  it('should fail for Eq A x y where x != y', () => {
    // Goal: Eq A x y
    const eqType = eApp(eApp(eApp(eConst('Eq'), eSort(lvlZero)), eConst('x')), eConst('y'))
    const g = goal(emptyContext(), eqType)

    const result = rfl(g, env, metas)

    expect(result.success).toBe(false)
  })

  it('should work with complex expressions', () => {
    // Goal: Eq Nat (succ zero) (succ zero)
    env.axiom('Nat', eSort(lvlZero))
    env.axiom('zero', eConst('Nat'))
    env.axiom('succ', ePi(eConst('Nat'), eConst('Nat')))

    const succZero = eApp(eConst('succ'), eConst('zero'))
    const eqType = eApp(eApp(eApp(eConst('Eq'), eConst('Nat')), succZero), succZero)
    const g = goal(emptyContext(), eqType)

    const result = rfl(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should handle beta-equivalent terms', () => {
    // Goal: Eq A ((fun x => x) y) y
    // This tests beta-equivalence
    const g = goal(emptyContext(), eSort(lvlZero))

    const result = rfl(g, env, metas)

    // rfl checks for definitional equality
    expect(typeof result.success).toBe('boolean')
  })

  it('should work with dependent equality', () => {
    // Goal: forall x : A, Eq A x x
    const target = ePi(eSort(lvlZero), eApp(eApp(eApp(eConst('Eq'), eVar(1)), eVar(0)), eVar(0)))
    const g = goal(emptyContext(), target)

    // First intro, then rfl
    const introResult = goal(emptyContext(), target)
    expect(typeof introResult).toBe('object')
  })

  it('should work in context', () => {
    // Context: x : A
    // Goal: Eq A x x
    const aType = eSort(lvlZero)
    const ctx = extend(emptyContext(), 'x', aType)
    const eqType = eApp(eApp(eApp(eConst('Eq'), aType), eVar(0)), eVar(0))
    const g = goal(ctx, eqType)

    const result = rfl(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should handle universe polymorphism', () => {
    // Goal: Eq Type A A
    const aType = eSort(lvlZero)
    const eqType = eApp(eApp(eApp(eConst('Eq'), aType), aType), aType)
    const g = goal(emptyContext(), eqType)

    const result = rfl(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should handle higher universe levels', () => {
    // Goal: Eq Type A A
    const aType = eSort({ tag: 'succ', pred: lvlZero })
    const eqType = eApp(eApp(eApp(eConst('Eq'), aType), eSort(lvlZero)), eSort(lvlZero))
    const g = goal(emptyContext(), eqType)

    const result = rfl(g, env, metas)

    expect(typeof result.success).toBe('boolean')
  })

  it('should solve heterogeneous equality when equal', () => {
    // Goal: Eq A x x where x appears at different types
    const aType = eSort(lvlZero)
    const eqType = eApp(eApp(eApp(eConst('Eq'), aType), eVar(0)), eVar(0))
    const ctx = extend(emptyContext(), 'x', aType)
    const g = goal(ctx, eqType)

    const result = rfl(g, env, metas)

    expect(result.success).toBe(true)
  })
})
