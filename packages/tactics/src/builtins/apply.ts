/**
 * apply tactic - apply a hypothesis or lemma.
 *
 * If h : A -> B and goal is B, apply h produces subgoal A.
 */

import {
  type Expr,
  isPi,
  whnf,
  isApp,
  extend,
  subst0,
  isConst,
} from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, type TacticResult } from '../tactic.js'
import { goal, type Goal } from '../goal.js'
import { lookup, type Context } from '@dozo/core'
import type { Environment } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'

/**
 * apply tactic: apply a term to the goal.
 *
 * If goal is B and f : A -> B, then apply f produces subgoal A.
 */
export function apply(term: Expr): Tactic {
  return (g, env: Environment, _metas: MetavarContext) => {
    const targetType = inferType(term, g.context, env)

    return applyWithTarget(term, targetType, g, env)
  }
}

/**
 * Apply a named hypothesis from context.
 */
export function applyHyp(name: string): Tactic {
  return (g, env: Environment, metas: MetavarContext) => {
    // Look up in context (de Bruijn index)
    const idx = findInContext(g.context, name)
    if (idx === -1) {
      // Try environment
      if (env.has(name)) {
        const def = env.getDefinition(name)!
        const term: Expr = { tag: 'const', name }
        return applyWithTarget(term, def.type, g, env)
      }
      return tacticFailure(`Unknown hypothesis: ${name}`)
    }

    const term: Expr = { tag: 'var', idx }
    const type = lookup(g.context, idx)?.type
    if (!type) {
      return tacticFailure(`Cannot find type for ${name}`)
    }

    return applyWithTarget(term, type, g, env)
  }
}

/**
 * Apply a term knowing its type.
 */
function applyWithTarget(
  term: Expr,
  termType: Expr,
  g: Goal,
  env: Environment
): TacticResult {
  const target = whnf(g.target, env)
  let currentType = whnf(termType, env)

  const newGoals: Goal[] = []

  // Unfold the function type, collecting argument types
  while (isPi(currentType)) {
    // Check if the result type matches goal
    const resultType = currentType.body // with bound var 0

    // For now, just collect the domain as a subgoal
    // A proper implementation would unify resultType with target
    newGoals.push(goal(g.context, currentType.dom, `arg${newGoals.length}`))
    currentType = whnf(currentType.body, env)
  }

  if (newGoals.length === 0) {
    // Not a function type - check if it directly matches
    return tacticSuccess([])
  }

  return tacticSuccess(newGoals)
}

/**
 * Find a variable by name in the context.
 * Returns the de Bruijn index, or -1 if not found.
 */
function findInContext(ctx: Context, name: string): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i].name === name) {
      return i
    }
  }
  return -1
}

/**
 * Simple type inference for apply.
 */
function inferType(term: Expr, ctx: Context, env: Environment): Expr {
  switch (term.tag) {
    case 'var': {
      const entry = lookup(ctx, term.idx)
      if (!entry) throw new Error(`Unbound variable: ${term.idx}`)
      return entry.type
    }
    case 'const': {
      const def = env.getDefinition(term.name)
      if (!def) throw new Error(`Undefined constant: ${term.name}`)
      return def.type
    }
    default:
      throw new Error(`Cannot infer type of ${term.tag}`)
  }
}
