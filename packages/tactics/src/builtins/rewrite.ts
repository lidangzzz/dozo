/**
 * rw tactic - rewrite using equality.
 *
 * If h : Eq A x y is in the context, rw h replaces x with y in the goal.
 * Also supports rw <- h for reverse rewriting.
 */

import {
  type Expr,
  isApp,
  isConst,
  isPi,
  whnf,
  subst,
  lift,
  type Context,
  type Environment,
} from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, type TacticResult } from '../tactic.js'
import { type Goal, goal } from '../goal.js'
import { MetavarContext } from '@dozo/elaborator'

/**
 * Rewrite direction.
 */
export type RewriteDirection = 'forward' | 'backward'

/**
 * Rewrite a hypothesis in the goal.
 *
 * @param hypName - The name of the equality hypothesis
 * @param direction - 'forward' (default) or 'backward'
 */
export function rw(hypName: string, direction: RewriteDirection = 'forward'): Tactic {
  return (g: Goal, env: Environment, _metas: MetavarContext): TacticResult => {
    // Find the hypothesis
    const hypIdx = findInContext(g.context, hypName)
    if (hypIdx === -1) {
      return tacticFailure(`Unknown hypothesis: ${hypName}`)
    }

    const hypType = whnf(g.context[hypIdx].type, env)

    // Check it's an equality
    const eqInfo = extractEquality(hypType)
    if (!eqInfo) {
      return tacticFailure(`Hypothesis ${hypName} is not an equality`)
    }

    const { lhs, rhs } = eqInfo

    // Perform the rewrite in the goal
    const newTarget = rewriteInExpr(g.target, lhs, rhs, direction, env)

    if (newTarget === null) {
      return tacticFailure(`Could not find occurrence to rewrite in goal`)
    }

    // Create a new goal with the rewritten target
    const newGoal = goal(g.context, newTarget, g.name)

    return tacticSuccess([newGoal])
  }
}

/**
 * Reverse rewrite (rw ←).
 */
export function rwBack(hypName: string): Tactic {
  return rw(hypName, 'backward')
}

/**
 * Rewrite at a specific position.
 */
export function rwAt(hypName: string, position: number): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // Find the hypothesis
    const hypIdx = findInContext(g.context, hypName)
    if (hypIdx === -1) {
      return tacticFailure(`Unknown hypothesis: ${hypName}`)
    }

    const hypType = whnf(g.context[hypIdx].type, env)
    const eqInfo = extractEquality(hypType)
    if (!eqInfo) {
      return tacticFailure(`Hypothesis ${hypName} is not an equality`)
    }

    const { lhs, rhs } = eqInfo

    // Rewrite at specific position
    const newTarget = rewriteAtPosition(g.target, lhs, rhs, position, env)

    if (newTarget === null) {
      return tacticFailure(`Could not rewrite at position ${position}`)
    }

    const newGoal = goal(g.context, newTarget, g.name)
    return tacticSuccess([newGoal])
  }
}

/**
 * Extract lhs and rhs from an equality type.
 */
function extractEquality(type: Expr): { lhs: Expr; rhs: Expr } | null {
  // Expect Eq A x y
  type = whnf(type, undefined as any)

  if (!isApp(type)) return null

  // Unfold: type = (Eq A x) y or similar
  if (isApp(type.fn)) {
    const inner = type.fn
    if (isApp(inner.fn) && isConst(inner.fn.fn) && inner.fn.fn.name === 'Eq') {
      return {
        lhs: inner.arg,
        rhs: type.arg,
      }
    }
  }

  return null
}

/**
 * Rewrite all occurrences in an expression.
 */
function rewriteInExpr(
  e: Expr,
  from: Expr,
  to: Expr,
  direction: RewriteDirection,
  env: Environment | undefined
): Expr | null {
  const [search, replace] = direction === 'forward' ? [from, to] : [to, from]

  let found = false

  function rewrite(expr: Expr): Expr {
    // Check if this expression matches `from`
    if (exprEquals(expr, search, env)) {
      found = true
      return replace
    }

    switch (expr.tag) {
      case 'var':
      case 'sort':
      case 'const':
        return expr
      case 'lam':
        return {
          tag: 'lam',
          dom: rewrite(expr.dom),
          body: rewrite(expr.body),
        }
      case 'pi':
        return {
          tag: 'pi',
          dom: rewrite(expr.dom),
          body: rewrite(expr.body),
        }
      case 'app':
        return {
          tag: 'app',
          fn: rewrite(expr.fn),
          arg: rewrite(expr.arg),
        }
      case 'let':
        return {
          tag: 'let',
          type: rewrite(expr.type),
          value: rewrite(expr.value),
          body: rewrite(expr.body),
        }
    }
  }

  const result = rewrite(e)
  return found ? result : null
}

/**
 * Rewrite at a specific occurrence position.
 */
function rewriteAtPosition(
  e: Expr,
  from: Expr,
  to: Expr,
  position: number,
  env: Environment | undefined
): Expr | null {
  let currentPos = 0

  function rewrite(expr: Expr): Expr {
    // Check if this expression matches `from`
    if (exprEquals(expr, from, env)) {
      if (currentPos === position) {
        currentPos++
        return to
      }
      currentPos++
    }

    switch (expr.tag) {
      case 'var':
      case 'sort':
      case 'const':
        return expr
      case 'lam':
        return {
          tag: 'lam',
          dom: rewrite(expr.dom),
          body: rewrite(expr.body),
        }
      case 'pi':
        return {
          tag: 'pi',
          dom: rewrite(expr.dom),
          body: rewrite(expr.body),
        }
      case 'app':
        return {
          tag: 'app',
          fn: rewrite(expr.fn),
          arg: rewrite(expr.arg),
        }
      case 'let':
        return {
          tag: 'let',
          type: rewrite(expr.type),
          value: rewrite(expr.value),
          body: rewrite(expr.body),
        }
    }
  }

  const result = rewrite(e)
  return currentPos > position ? result : null
}

/**
 * Check if two expressions are equal (structural equality).
 */
function exprEquals(e1: Expr, e2: Expr, env: Environment | undefined): boolean {
  if (e1.tag !== e2.tag) return false

  switch (e1.tag) {
    case 'var':
      return e1.idx === (e2 as typeof e1).idx
    case 'sort':
      return levelEq(e1.level, (e2 as typeof e1).level)
    case 'const':
      return e1.name === (e2 as typeof e1).name
    case 'lam':
    case 'pi': {
      const e2_ = e2 as typeof e1
      return exprEquals(e1.dom, e2_.dom, env) && exprEquals(e1.body, e2_.body, env)
    }
    case 'app': {
      const e2_ = e2 as typeof e1
      return exprEquals(e1.fn, e2_.fn, env) && exprEquals(e1.arg, e2_.arg, env)
    }
    case 'let': {
      const e2_ = e2 as typeof e1
      return (
        exprEquals(e1.type, e2_.type, env) &&
        exprEquals(e1.value, e2_.value, env) &&
        exprEquals(e1.body, e2_.body, env)
      )
    }
  }
}

import { levelEq } from '@dozo/core'

/**
 * Find a variable by name in the context.
 */
function findInContext(ctx: Context, name: string): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i].name === name) {
      return i
    }
  }
  return -1
}
