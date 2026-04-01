/**
 * Tests for built-in tactics.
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
} from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import {
  goal,
  goalEmpty,
  GoalState,
  intro,
  intros,
  apply,
  exact,
  rfl,
} from '@dozo/tactics'

describe('Tactics', () => {
  const emptyEnv = Environment.empty()
  let metas: MetavarContext

  beforeEach(() => {
    metas = new MetavarContext()
  })

  describe('intro', () => {
    it('should introduce hypothesis from Pi type', () => {
      // Goal: (x : Type) -> Type
      const target = ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))
      const g = goalEmpty(target)

      const result = intro(g, emptyEnv, metas)
      expect(result.success).toBe(true)
      expect(result.goals).toHaveLength(1)

      // New goal should be: Type with x : Type in context
      const newGoal = result.goals[0]
      expect(newGoal.context.length).toBe(1)
    })

    it('should fail on non-Pi target', () => {
      // Goal: Type
      const target = eSort(lvlSucc(lvlZero))
      const g = goalEmpty(target)

      const result = intro(g, emptyEnv, metas)
      expect(result.success).toBe(false)
    })
  })

  describe('intros', () => {
    it('should introduce multiple hypotheses', () => {
      // Goal: (x : Type) -> (y : Type) -> Type
      const target = ePi(
        eSort(lvlSucc(lvlZero)),
        ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))
      )
      const g = goalEmpty(target)

      const result = intros(['x', 'y'])(g, emptyEnv, metas)
      expect(result.success).toBe(true)
      expect(result.goals).toHaveLength(1)

      const newGoal = result.goals[0]
      expect(newGoal.context.length).toBe(2)
    })
  })

  describe('exact', () => {
    it('should solve goal with exact term', () => {
      // Goal: Type with X : Type in context
      const ctx = [{ name: 'X', type: eSort(lvlSucc(lvlZero)) }]
      const g = goal(ctx, eSort(lvlSucc(lvlZero)))

      const result = exact(eVar(0))(g, emptyEnv, metas)
      expect(result.success).toBe(true)
      expect(result.goals).toHaveLength(0)
    })

    it('should fail with wrong type', () => {
      // Goal: Type with X : Prop in context
      const ctx = [{ name: 'X', type: eSort(lvlZero) }]
      const g = goal(ctx, eSort(lvlSucc(lvlZero)))

      // X : Prop doesn't match goal Type
      const result = exact(eVar(0))(g, emptyEnv, metas)
      expect(result.success).toBe(false)
    })
  })

  describe('GoalState', () => {
    it('should track goals', () => {
      const state = new GoalState()
      const g1 = goalEmpty(eSort(lvlSucc(lvlZero)))
      const g2 = goalEmpty(eSort(lvlZero))

      state.add(g1)
      state.add(g2)

      expect(state.unsolved()).toHaveLength(2)
      expect(state.focused()?.id).toBe(g1.id)

      state.solve(g1.id)
      expect(state.unsolved()).toHaveLength(1)
      expect(state.focused()?.id).toBe(g2.id)
    })

    it('should detect completion', () => {
      const state = new GoalState()
      const g = goalEmpty(eSort(lvlSucc(lvlZero)))

      state.add(g)
      expect(state.isComplete()).toBe(false)

      state.solve(g.id)
      expect(state.isComplete()).toBe(true)
    })
  })
})
