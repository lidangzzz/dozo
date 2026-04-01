/**
 * intro tactic - introduce a hypothesis.
 *
 * If the goal target is a Pi type (x : A) -> B, intro introduces
 * a hypothesis x : A and changes the target to B.
 */

import { type Expr, isPi, whnf, extend } from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, TacticError } from '../tactic.js'
import { goal } from '../goal.js'
import type { Environment } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'

/**
 * intro tactic: introduce a hypothesis from a Pi type.
 *
 * Works when the target is of the form (x : A) -> B.
 * Adds x : A to context, target becomes B.
 */
export const intro: Tactic = (g, env: Environment, _metas: MetavarContext) => {
  const target = whnf(g.target, env)

  if (!isPi(target)) {
    return tacticFailure(`Target is not a Pi type: ${exprToString(g.target)}`)
  }

  // Create new goal with extended context
  const newGoal = goal(
    extend(g.context, '_', target.dom),
    target.body,
    g.name
  )

  return tacticSuccess([newGoal])
}

/**
 * intro with explicit name.
 */
export function introNamed(name: string): Tactic {
  return (g, env: Environment, _metas: MetavarContext) => {
    const target = whnf(g.target, env)

    if (!isPi(target)) {
      return tacticFailure(`Target is not a Pi type: ${exprToString(g.target)}`)
    }

    // Create new goal with named hypothesis
    const newGoal = goal(
      extend(g.context, name, target.dom),
      target.body,
      g.name
    )

    return tacticSuccess([newGoal])
  }
}

/**
 * intro multiple hypotheses.
 */
export function intros(names: string[] = []): Tactic {
  return (g, env: Environment, metas: MetavarContext) => {
    let currentGoal = g
    let i = 0

    while (true) {
      const target = whnf(currentGoal.target, env)

      if (!isPi(target)) {
        // No more Pis to introduce
        return tacticSuccess([currentGoal])
      }

      const name = names[i] ?? '_'
      const result = introNamed(name)(currentGoal, env, metas)

      if (!result.success) {
        return result
      }

      currentGoal = result.goals[0]
      i++
    }
  }
}

function exprToString(e: Expr): string {
  switch (e.tag) {
    case 'var':
      return `#${e.idx}`
    case 'sort':
      return 'Sort'
    case 'pi':
      return '(Pi ...)'
    case 'lam':
      return '(lam ...)'
    case 'app':
      return '(app ...)'
    case 'const':
      return e.name
    case 'let':
      return '(let ...)'
  }
}
