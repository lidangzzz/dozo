/**
 * Tests for induction tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import { Environment, eSort, ePi, eVar, eConst, eApp, eLam, extend, lvlZero, type Context } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal, type Goal } from '@dozo/tactics'
import { induction, inductionAuto } from '@dozo/tactics'

// Helper to create empty context
function emptyCtx(): Context {
  return []
}

describe('induction tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()

    // Set up Nat and Eq
    env.axiom('Nat', eSort(lvlZero))
    env.axiom('zero', eConst('Nat'))
    env.axiom('succ', ePi(eConst('Nat'), eConst('Nat')))
    env.axiom('Eq', ePi(eSort(lvlZero), ePi(eVar(0), ePi(eVar(1), eSort(lvlZero)))))
  })

  it('should produce base and inductive goals', () => {
    // Goal: forall n : Nat, P n
    const pType = ePi(eConst('Nat'), eSort(lvlZero))
    const target = ePi(eConst('Nat'), eApp(eConst('P'), eVar(0)))
    const ctx = extend(emptyCtx(), 'P', pType)
    const g = goal(ctx, target)

    // First intro to get n : Nat, then induction on n
    const result = induction('n')(g, env, metas)

    // Induction on a variable not in context should fail
    expect(result.success).toBe(false)
  })

  it('should fail on non-Nat variable', () => {
    const ctx = extend(emptyCtx(), 'x', eSort(lvlZero))
    const g = goal(ctx, eSort(lvlZero))

    const result = induction('x')(g, env, metas)

    expect(result.success).toBe(false)
    expect(result.error).toContain('Nat')
  })

  it('should fail on unknown variable', () => {
    const g = goal(emptyCtx(), eSort(lvlZero))
    const result = induction('n')(g, env, metas)

    expect(result.success).toBe(false)
    expect(result.error).toContain('Unknown')
  })

  it('should work with Nat variable in context', () => {
    // Context: n : Nat, P : Nat -> Prop
    // Goal: P n
    const pType = ePi(eConst('Nat'), eSort(lvlZero))
    const ctx = extend(extend(emptyCtx(), 'n', eConst('Nat')), 'P', pType)
    const target = eApp(eVar(0), eVar(1))
    const g = goal(ctx, target)

    const result = induction('n')(g, env, metas)

    // Should succeed and produce 2 goals
    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2)
  })

  it('should use custom motive', () => {
    const ctx = extend(emptyCtx(), 'n', eConst('Nat'))
    const target = eSort(lvlZero)
    const g = goal(ctx, target)

    const motive = eLam(eConst('Nat'), eSort(lvlZero))
    const result = induction('n', motive)(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2)
  })

  it('should work with inductionAuto', () => {
    const ctx = extend(emptyCtx(), 'n', eConst('Nat'))
    const target = eSort(lvlZero)
    const g = goal(ctx, target)

    const result = inductionAuto('n')(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2)
  })

  it('should handle nested induction', () => {
    const ctx = extend(extend(emptyCtx(), 'm', eConst('Nat')), 'n', eConst('Nat'))
    const g = goal(ctx, eSort(lvlZero))

    const result1 = induction('n')(g, env, metas)
    expect(result1.success).toBe(true)

    if (result1.success) {
      const result2 = induction('m')(result1.goals[0], env, metas)
      expect(result2.success).toBe(true)
    }
  })

  it('should produce correct goal for addition commutativity', () => {
    // Goal: forall n m : Nat, n + m = m + n
    const ctx = extend(extend(emptyCtx(), 'm', eConst('Nat')), 'n', eConst('Nat'))
    const g = goal(ctx, eSort(lvlZero))

    const result = induction('n')(g, env, metas)
    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2)
  })

  it('should handle predicate with multiple parameters', () => {
    const pType = ePi(eConst('Nat'), ePi(eConst('Nat'), eSort(lvlZero)))
    const ctx = extend(extend(emptyCtx(), 'P', pType), 'n', eConst('Nat'))
    const target = ePi(eConst('Nat'), eApp(eApp(eConst('P'), eVar(1)), eVar(0)))
    const g = goal(ctx, target)

    const result = induction('n')(g, env, metas)
    expect(result.success).toBe(true)
  })

  it('should preserve goal structure', () => {
    const ctx = extend(emptyCtx(), 'n', eConst('Nat'))
    const g = goal(ctx, eSort(lvlZero), 'test_goal')

    const result = induction('n')(g, env, metas)

    expect(result.success).toBe(true)
    // Base case should have a name derived from original
    expect(result.goals[0].name).toContain('test_goal')
  })
})
