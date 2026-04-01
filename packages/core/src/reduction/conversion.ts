/**
 * Conversion checking - deciding if two terms are definitionally equal.
 *
 * Two terms are definitionally equal (convertible) if they reduce
 * to the same normal form. This is the core of type checking for
 * dependent types.
 *
 * We use the WHNF approach: reduce both to WHNF, then compare heads
 * and recursively check subterms.
 */

import {
  type Expr,
  isVar,
  isSort,
  isPi,
  isLam,
  isApp,
  isConst,
  isLet,
} from '../syntax/expr.js'
import { whnf } from './whnf.js'
import { levelEq } from '../syntax/level.js'
import type { Environment } from '../env/environment.js'

/**
 * Check if two expressions are convertible (definitionally equal).
 */
export function isConvertible(e1: Expr, e2: Expr, env?: Environment): boolean {
  return checkConversion(whnf(e1, env), whnf(e2, env), env)
}

/**
 * Internal conversion check on WHNF expressions.
 */
function checkConversion(e1: Expr, e2: Expr, env?: Environment): boolean {
  // Same expression (shortcut)
  if (e1 === e2) return true

  // Different tags cannot be equal
  if (e1.tag !== e2.tag) {
    // Special case: eta-conversion for lambdas
    // λx. f x ≡ f (when x not free in f)
    if (isLam(e1) && !isLam(e2)) {
      return checkEta(e1, e2, env)
    }
    if (isLam(e2) && !isLam(e1)) {
      return checkEta(e2, e1, env)
    }
    return false
  }

  switch (e1.tag) {
    case 'var': {
      const v2 = e2 as typeof e1
      return e1.idx === v2.idx
    }

    case 'sort': {
      const s2 = e2 as typeof e1
      return levelEq(e1.level, s2.level)
    }

    case 'pi': {
      const p2 = e2 as typeof e1
      return (
        checkConversion(e1.dom, p2.dom, env) &&
        checkConversion(e1.body, p2.body, env)
      )
    }

    case 'lam': {
      const l2 = e2 as typeof e1
      return (
        checkConversion(e1.dom, l2.dom, env) &&
        checkConversion(e1.body, l2.body, env)
      )
    }

    case 'app': {
      const a2 = e2 as typeof e1
      return (
        checkConversion(e1.fn, a2.fn, env) &&
        checkConversion(e1.arg, a2.arg, env)
      )
    }

    case 'const': {
      const c2 = e2 as typeof e1
      return e1.name === c2.name
    }

    case 'let': {
      const l2 = e2 as typeof e1
      return (
        checkConversion(e1.type, l2.type, env) &&
        checkConversion(e1.value, l2.value, env) &&
        checkConversion(e1.body, l2.body, env)
      )
    }
  }
}

/**
 * Check eta-conversion: λx. f x ≡ f
 */
function checkEta(lam: Expr, other: Expr, env?: Environment): boolean {
  // λx. f x ≡ f if x not free in f
  // In de Bruijn: λ. (f lifted) 0 ≡ f
  if (!isLam(lam)) return false

  const body = lam.body
  if (!isApp(body)) return false

  // Check if body is f 0 (application to bound variable 0)
  if (!isVar(body.arg) || body.arg.idx !== 0) return false

  // The function f (lifted) should equal other
  // We need to lower body.fn (decrement all vars > 0)
  const lowered = decrementFree(body.fn)
  return checkConversion(lowered, other, env)
}

/**
 * Decrement all free variables (inverse of lift).
 */
function decrementFree(e: Expr): Expr {
  switch (e.tag) {
    case 'var':
      return e.idx > 0 ? { tag: 'var', idx: e.idx - 1 } : e

    case 'sort':
      return e

    case 'pi':
      return { tag: 'pi', dom: decrementFree(e.dom), body: decrementFree(e.body) }

    case 'lam':
      return { tag: 'lam', dom: decrementFree(e.dom), body: decrementFree(e.body) }

    case 'app':
      return { tag: 'app', fn: decrementFree(e.fn), arg: decrementFree(e.arg) }

    case 'const':
      return e

    case 'let':
      return {
        tag: 'let',
        type: decrementFree(e.type),
        value: decrementFree(e.value),
        body: decrementFree(e.body),
      }
  }
}

/**
 * Check if e1 is a reduction of e2 or vice versa.
 * Useful for debugging.
 */
export function reductionStep(e: Expr, env?: Environment): Expr | null {
  const reduced = whnf(e, env)
  if (reduced === e) return null
  return reduced
}
