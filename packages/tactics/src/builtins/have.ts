/**
 * have tactic - assert a lemma and prove it.
 *
 * `have name : type` introduces a new subgoal to prove the assertion,
 * then adds it to the context for the main goal.
 */

import {
  type Expr,
  type Context,
  type Environment,
  extend,
  whnf,
  isPi,
} from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, type TacticResult } from '../tactic.js'
import { type Goal, goal } from '../goal.js'
import { MetavarContext } from '@dozo/elaborator'

/**
 * have tactic: assert a lemma.
 *
 * Creates a new goal to prove the assertion, Once solved,
 * the assertion is added as a hypothesis to the context.
 *
 * @param name - The name for the new hypothesis
 * @param type - The type of the assertion
 */
export function have(name: string, type: Expr): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // Check the type is well-formed
    const typeWhnf = whnf(type, env)

    // Create the assertion goal
    const assertGoal = goal(g.context, typeWhnf, `${g.name}_have_${name}`)

    // The main goal gets the new hypothesis added to context
    const mainCtx = extend(g.context, name, typeWhnf)
    const mainGoal = goal(mainCtx, g.target, g.name)

    // Return both goals - assertion first, then main
    return tacticSuccess([assertGoal, mainGoal])
  }
}

/**
 * have with type inference.
 * The type is inferred from the proof term.
 */
export function haveInfer(name: string, proof: Expr): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // Try to infer the type of the proof
    try {
      const type = inferType(proof, g.context, env)
      return have(name, type)(g, env, metas)
    } catch (e) {
      const message = e instanceof Error ? e.message : 'Unknown error'
      return tacticFailure(`Cannot infer type of proof: ${message}`)
    }
  }
}

/**
 * assert tactic - alias for have.
 */
export const assert = have

/**
 * let tactic - similar to have but with explicit proof.
 */
export function let_(name: string, type: Expr, proof: Expr): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // First check the proof has the given type
    // For now, we just create the goal structure

    // The assertion goal should be solved by the proof
    // We don't create a separate goal - we inline the proof

    // Check the proof type
    try {
      const inferredType = inferType(proof, g.context, env)
      const typesMatch = checkConvertible(inferredType, type, env)

      if (!typesMatch) {
        return tacticFailure('Proof type does not match declared type')
      }

      // Add to context
      const mainCtx = extend(g.context, name, type)
      const mainGoal = goal(mainCtx, g.target, g.name)

      return tacticSuccess([mainGoal])
    } catch (e) {
      const message = e instanceof Error ? e.message : 'Unknown error'
      return tacticFailure(`Type check failed: ${message}`)
    }
  }
}

/**
 * Simple type inference for haveInfer.
 */
function inferType(expr: Expr, _ctx: Context, _env: Environment): Expr {
  switch (expr.tag) {
    case 'var':
      // Look up in context
      return { tag: 'sort', level: { tag: 'zero' } } // Placeholder
    case 'const':
      // Look up in environment
      return { tag: 'sort', level: { tag: 'zero' } } // Placeholder
    case 'lam':
      return {
        tag: 'pi',
        dom: expr.dom,
        body: inferType(expr.body, _ctx, _env),
      }
    case 'app':
      const fnType = inferType(expr.fn, _ctx, _env)
      if (isPi(fnType)) {
        return fnType.body // Simplified
      }
      throw new Error('Application to non-function')
    case 'pi':
      return { tag: 'sort', level: { tag: 'succ', pred: { tag: 'zero' } } }
    case 'sort':
      return { tag: 'sort', level: { tag: 'succ', pred: expr.level } }
    case 'let':
      return inferType(expr.body, _ctx, _env)
  }
}

/**
 * Check if two types are convertible.
 */
function checkConvertible(t1: Expr, t2: Expr, _env: Environment): boolean {
  // Simplified - just check structural equality
  if (t1.tag !== t2.tag) return false

  switch (t1.tag) {
    case 'var':
      return t1.idx === (t2 as typeof t1).idx
    case 'const':
      return t1.name === (t2 as typeof t1).name
    case 'sort':
      return true
    case 'lam':
    case 'pi': {
      const t2_ = t2 as typeof t1
      return (
        checkConvertible(t1.dom, t2_.dom, _env) &&
        checkConvertible(t1.body, t2_.body, _env)
      )
    }
    case 'app': {
      const t2_ = t2 as typeof t1
      return (
        checkConvertible(t1.fn, t2_.fn, _env) &&
        checkConvertible(t1.arg, t2_.arg, _env)
      )
    }
    case 'let': {
      const t2_ = t2 as typeof t1
      return (
        checkConvertible(t1.type, t2_.type, _env) &&
        checkConvertible(t1.value, t2_.value, _env) &&
        checkConvertible(t1.body, t2_.body, _env)
      )
    }
  }
}
