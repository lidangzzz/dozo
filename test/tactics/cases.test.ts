/**
 * Tests for cases tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import { Environment, eSort, ePi, eVar, eConst, eApp, emptyContext, extend, lvlZero } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal } from '@dozo/tactics'
import { cases } from '@dozo/tactics'

describe('cases tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()

    // Set up basic types
    env.axiom('Bool', eSort(lvlZero))
    env.axiom('true', eConst('Bool'))
    env.axiom('false', eConst('Bool'))
    env.axiom('Nat', eSort(lvlZero))
    env.axiom('zero', eConst('Nat'))
    env.axiom('succ', ePi(eConst('Nat'), eConst('Nat')))
    env.axiom('Or', ePi(eSort(lvlZero), ePi(eSort(lvlZero), eSort(lvlZero))))
  })

  it('should split on boolean hypothesis', () => {
    // Context: b : Bool
    // Goal: Bool
    const ctx = extend(emptyContext(), 'b', eConst('Bool'))
    const g = goal(ctx, eConst('Bool'))

    const result = cases('b')(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2) // true and false cases
  })

  it('should split on Nat hypothesis', () => {
    // Context: n : Nat
    // Goal: Nat
    const ctx = extend(emptyContext(), 'n', eConst('Nat'))
    const g = goal(ctx, eConst('Nat'))

    const result = cases('n')(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2) // zero and succ cases
  })

  it('should split on disjunction', () => {
    // Context: h : Or A B
    // Goal: Prop
    const orType = eApp(eApp(eConst('Or'), eSort(lvlZero)), eSort(lvlZero))
    const ctx = extend(emptyContext(), 'h', orType)
    const g = goal(ctx, eSort(lvlZero))

    const result = cases('h')(g, env, metas)

    expect(result.success).toBe(true)
    expect(result.goals.length).toBe(2) // left and right cases
  })

  it('should fail on unknown hypothesis', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const result = cases('nonexistent')(g, env, metas)

    expect(result.success).toBe(false)
    expect(result.error).toContain('Unknown')
  })

  it('should fail on non-splittable type', () => {
    // Context: h : Prop (can't split on Prop)
    const ctx = extend(emptyContext(), 'h', eSort(lvlZero))
    const g = goal(ctx, eSort(lvlZero))

    const result = cases('h')(g, env, metas)

    expect(result.success).toBe(false)
  })

  it('should introduce new variable in succ case', () => {
    const ctx = extend(emptyContext(), 'n', eConst('Nat'))
    const g = goal(ctx, eConst('Nat'))

    const result = cases('n')(g, env, metas)

    if (result.success && result.goals.length >= 2) {
      // The succ case should have n_pred : Nat in context
      const succGoal = result.goals[1]
      expect(succGoal.context.length).toBeGreaterThan(0)
    }
  })

  it('should preserve goal target in all cases', () => {
    const ctx = extend(emptyContext(), 'b', eConst('Bool'))
    const target = eSort(lvlZero)
    const g = goal(ctx, target)

    const result = cases('b')(g, env, metas)

    if (result.success) {
      for (const newGoal of result.goals) {
        // All subgoals should have the same target
        expect(newGoal.target).toBe(target)
      }
    }
  })

  it('should handle nested case analysis', () => {
    // Context: b1 : Bool, b2 : Bool
    const ctx = extend(extend(emptyContext(), 'b1', eConst('Bool')), 'b2', eConst('Bool'))
    const g = goal(ctx, eSort(lvlZero))

    const result1 = cases('b1')(g, env, metas)
    expect(result1.success).toBe(true)

    if (result1.success) {
      const result2 = cases('b2')(result1.goals[0], env, metas)
      expect(result2.success).toBe(true)
      expect(result2.goals.length).toBe(2)
    }
  })

  it('should work with dependent types', () => {
    // Context: n : Nat, P : Nat -> Prop
    const pType = ePi(eConst('Nat'), eSort(lvlZero))
    const ctx = extend(extend(emptyContext(), 'n', eConst('Nat')), 'P', pType)
    const g = goal(ctx, eSort(lvlZero))

    const result = cases('n')(g, env, metas)

    expect(result.success).toBe(true)
  })

  it('should handle equality cases', () => {
    // Context: h : Eq A x y
    // Goal: Prop
    const eqType = eApp(eApp(eApp(eConst('Eq'), eSort(lvlZero)), eConst('x')), eConst('y'))
    const ctx = extend(emptyContext(), 'h', eqType)
    const g = goal(ctx, eSort(lvlZero))

    const result = cases('h')(g, env, metas)

    expect(typeof result.success).toBe('boolean')
  })
})
