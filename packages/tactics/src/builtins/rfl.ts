/**
 * rfl tactic - reflexivity.
 *
 * Proves goals of the form x = x.
 */

import { type Expr, isConvertible, whnf, isApp, isConst } from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure } from '../tactic.js'
import type { Environment } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'

/**
 * rfl tactic: prove reflexivity.
 *
 * Works for goals of the form Eq A x x (equality with same lhs and rhs).
 */
export const rfl: Tactic = (g, env: Environment, _metas: MetavarContext) => {
  // Check if target is of the form Eq A lhs rhs
  const target = whnf(g.target, env)

  if (!isEquality(target)) {
    return tacticFailure('Target is not an equality')
  }

  const { lhs, rhs } = extractEquality(target)

  if (isConvertible(lhs, rhs, env)) {
    return tacticSuccess([])
  }

  return tacticFailure(
    `Reflexivity failed: ${exprToString(lhs)} is not equal to ${exprToString(rhs)}`
  )
}

/**
 * Check if an expression is an equality.
 */
function isEquality(e: Expr): boolean {
  if (!isApp(e)) return false

  // Check for Eq applied to arguments
  if (isConst(e.fn) && e.fn.name === 'Eq') {
    return true
  }

  // Could be Eq A x form
  if (isApp(e.fn)) {
    return isEquality(e.fn)
  }

  return false
}

/**
 * Extract lhs and rhs from an equality.
 */
function extractEquality(e: Expr): { lhs: Expr; rhs: Expr } {
  // Expecting Eq A lhs rhs or similar structure
  // This is a simplified version
  if (isApp(e) && isApp(e.fn)) {
    // e = (Eq A lhs) rhs
    return {
      lhs: e.fn.arg,
      rhs: e.arg,
    }
  }

  throw new Error('Invalid equality structure')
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
