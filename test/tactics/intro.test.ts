/**
 * Tests for intro tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import {
  Environment,
  eSort,
  ePi,
  eLam,
  eVar,
  eConst,
  lvlZero,
  emptyContext,
  extend,
} from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal, type Goal } from '@dozo/tactics'
import { intro, introNamed, intros } from '@dozo/tactics'

describe('intro tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()
  })

  it('should introduce a hypothesis from A -> A', () => {
    // Goal: A -> A
    const target = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
    const g = goal(emptyContext(), target)

    const result = intro(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals).toHaveLength(1)
  })

  it('should introduce named hypothesis', () => {
    const target = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
    const g = goal(emptyContext(), target)

    const result = introNamed('A')(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should introduce multiple hypotheses with intros', () => {
    // Goal: A -> B -> A
    const target = ePi(
      eSort(lvlZero), // A : Prop
      ePi(eSort(lvlZero), ePi(eVar(1), eVar(2))) // B -> A
    )
    const g = goal(emptyContext(), target)

    const result = intros(['A', 'B'])(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals).toHaveLength(1)
  })

  it('should fail on non-Pi type', () => {
    // Goal: Type (not a Pi)
    const target = eSort(lvlZero)
    const g = goal(emptyContext(), target)

    const result = intro(g, env, metas)

    expect(result.success).toBe(false)
    expect(result.error).toContain('Pi')
  })

  it('should introduce from dependent Pi type', () => {
    // Goal: (x : Type) -> x -> x
    const target = ePi(
      eSort(lvlZero),
      ePi(eVar(0), eVar(0))
    )
    const g = goal(emptyContext(), target)

    const result = intro(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should handle nested introductions', () => {
    // Goal: A -> B -> C -> A
    const target = ePi(
      eSort(lvlZero), // A
      ePi(
        eSort(lvlZero), // B
        ePi(eSort(lvlZero), ePi(eVar(2), eVar(4))) // C -> A
      )
    )
    const g = goal(emptyContext(), target)

    const r1 = intro(g, env, metas)
    expect(r1.success).toBe(true)

    const r2 = intro(r1.goals[0], env, metas)
    expect(r2.success).toBe(true)

    const r3 = intro(r2.goals[0], env, metas)
    expect(r3.success).toBe(true)
  })

  it('should preserve context in new goal', () => {
    // Context with hypothesis H : Type, goal: Type -> Type
    const ctx = extend(emptyContext(), 'H', eSort(lvlZero))
    const target = ePi(eSort(lvlZero), eSort(lvlZero))
    const g = goal(ctx, target)

    const result = intro(g, env, metas)

    expect(result.success).toBe(true)
    // The new context should have the introduced variable + original H
  })

  it('should use default name when name not provided', () => {
    const target = ePi(eSort(lvlZero), eVar(0))
    const g = goal(emptyContext(), target)

    const result = intro(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should introduce from higher universe Pi', () => {
    // Goal: (A : Type 1) -> A
    const target = ePi(
      eSort({ tag: 'succ', pred: { tag: 'succ', pred: { tag: 'zero' } } }),
      eVar(0)
    )
    const g = goal(emptyContext(), target)

    const result = intro(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should intros with empty names array', () => {
    // Goal: A -> A
    const target = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
    const g = goal(emptyContext(), target)

    // intros([]) should still introduce all available Pis
    const result = intros([])(g, env, metas)

    expect(result.success).toBe(true)
    // Should have introduced all Pis
  })
})
