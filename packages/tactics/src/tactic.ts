/**
 * Tactic definitions.
 *
 * A tactic is a function that transforms a goal into a list of subgoals.
 * Tactics are the building blocks of interactive proofs.
 */

import { type Expr, type Context, type Environment, whnf } from '@dozo/core'
import { Goal, goal, GoalState, extendGoal } from './goal.js'
import { MetavarContext } from '@dozo/elaborator'

/**
 * Tactic error.
 */
export class TacticError extends Error {
  constructor(message: string, public goal?: Goal) {
    super(message)
    this.name = 'TacticError'
  }
}

/**
 * Result of applying a tactic.
 */
export interface TacticResult {
  /** Whether the tactic succeeded */
  success: boolean
  /** New subgoals (if any) */
  goals: Goal[]
  /** Error message (if failed) */
  error?: string
}

/**
 * A tactic is a function that transforms a goal.
 */
export type Tactic = (
  goal: Goal,
  env: Environment,
  metas: MetavarContext
) => TacticResult

/**
 * Create a successful tactic result.
 */
export function tacticSuccess(goals: Goal[] = []): TacticResult {
  return { success: true, goals }
}

/**
 * Create a failed tactic result.
 */
export function tacticFailure(error: string): TacticResult {
  return { success: false, goals: [], error }
}

/**
 * Sequence two tactics (apply t1, then t2 to all resulting goals).
 */
export function seq(t1: Tactic, t2: Tactic): Tactic {
  return (goal: Goal, env: Environment, metas: MetavarContext) => {
    const result1 = t1(goal, env, metas)
    if (!result1.success) return result1

    const newGoals: Goal[] = []
    for (const g of result1.goals) {
      const result2 = t2(g, env, metas)
      if (!result2.success) return result2
      newGoals.push(...result2.goals)
    }

    return tacticSuccess(newGoals)
  }
}

/**
 * Try a tactic, falling back to another on failure.
 */
export function orElse(t1: Tactic, t2: Tactic): Tactic {
  return (goal: Goal, env: Environment, metas: MetavarContext) => {
    const result1 = t1(goal, env, metas)
    if (result1.success) return result1
    return t2(goal, env, metas)
  }
}

/**
 * Apply a tactic to all goals in a state.
 */
export function applyAll(
  state: GoalState,
  tactic: Tactic,
  env: Environment,
  metas: MetavarContext
): { state: GoalState; errors: string[] } {
  const newState = state.clone()
  const errors: string[] = []

  for (const goal of state.unsolved()) {
    const result = tactic(goal, env, metas)
    if (result.success) {
      newState.replace(goal.id, result.goals)
    } else {
      errors.push(result.error ?? 'Unknown error')
    }
  }

  return { state: newState, errors }
}
