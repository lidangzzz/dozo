/**
 * Type checking entry points.
 */

import { type Expr, eVar, isPi, isLam, isSort } from '../syntax/expr.js'
import { type Context, emptyContext, extend } from '../env/context.js'
import { type Environment, emptyEnv } from '../env/environment.js'
import { infer, check, TypeError } from './infer.js'
import { whnf } from '../reduction/whnf.js'
import { isConvertible } from '../reduction/conversion.js'

export { TypeError } from './infer.js'

/**
 * Result of type checking.
 */
export interface CheckResult {
  success: boolean
  error?: string
  type?: Expr
}

/**
 * Type check an expression in an empty context.
 */
export function typeCheck(expr: Expr, env: Environment = emptyEnv()): CheckResult {
  try {
    const type = infer(expr, emptyContext(), env)
    return { success: true, type }
  } catch (e) {
    if (e instanceof TypeError) {
      return { success: false, error: e.message }
    }
    throw e
  }
}

/**
 * Type check an expression has a given type.
 */
export function typeCheckAgainst(
  expr: Expr,
  expected: Expr,
  env: Environment = emptyEnv()
): CheckResult {
  try {
    check(expr, expected, emptyContext(), env)
    return { success: true }
  } catch (e) {
    if (e instanceof TypeError) {
      return { success: false, error: e.message }
    }
    throw e
  }
}

/**
 * Check if a type is well-formed (valid in the empty context).
 */
export function isWellFormedType(type: Expr, env: Environment = emptyEnv()): boolean {
  try {
    const typeOfType = infer(type, emptyContext(), env)
    const typeWhnf = whnf(typeOfType, env)
    return isSort(typeWhnf)
  } catch {
    return false
  }
}

/**
 * Check if two types are definitionally equal.
 */
export function typesEqual(t1: Expr, t2: Expr, env: Environment = emptyEnv()): boolean {
  return isConvertible(t1, t2, env)
}

export { infer as inferType, check as checkType } from './infer.js'
