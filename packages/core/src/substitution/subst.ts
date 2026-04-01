/**
 * Substitution operations for de Bruijn indexed expressions.
 *
 * Key operations:
 * - lift: increment free variables in an expression
 * - subst: substitute an expression for a variable
 * - substAll: substitute multiple variables at once
 */

import {
  type Expr,
  eVar,
  eSort,
  ePi,
  eLam,
  eApp,
  eConst,
  eLet,
  isVar,
  isSort,
  isPi,
  isLam,
  isApp,
  isConst,
  isLet,
} from '../syntax/expr.js'

/**
 * Lift (increment) free variables by a given amount.
 * This is used when passing under a binder.
 *
 * lift(n, e) increments all free variables >= n by 1.
 */
export function lift(e: Expr, n: number = 0): Expr {
  switch (e.tag) {
    case 'var':
      return e.idx >= n ? eVar(e.idx + 1) : e

    case 'sort':
      return e

    case 'pi':
      return ePi(lift(e.dom, n), lift(e.body, n + 1))

    case 'lam':
      return eLam(lift(e.dom, n), lift(e.body, n + 1))

    case 'app':
      return eApp(lift(e.fn, n), lift(e.arg, n))

    case 'const':
      return e

    case 'let':
      return eLet(lift(e.type, n), lift(e.value, n), lift(e.body, n + 1))
  }
}

/**
 * Substitute an expression for a variable.
 * subst(n, s, e) replaces all free occurrences of variable n with s.
 *
 * When going under a binder:
 * - We lift the substitution target s
 * - We look for variable n+1 (since we're one level deeper)
 */
export function subst(n: number, s: Expr, e: Expr): Expr {
  switch (e.tag) {
    case 'var':
      if (e.idx === n) {
        return s
      } else if (e.idx > n) {
        // Variables above n need to be decremented since we removed one
        return eVar(e.idx - 1)
      }
      return e

    case 'sort':
      return e

    case 'pi':
      return ePi(
        subst(n, s, e.dom),
        subst(n + 1, lift(s, 0), e.body)
      )

    case 'lam':
      return eLam(
        subst(n, s, e.dom),
        subst(n + 1, lift(s, 0), e.body)
      )

    case 'app':
      return eApp(subst(n, s, e.fn), subst(n, s, e.arg))

    case 'const':
      return e

    case 'let':
      return eLet(
        subst(n, s, e.type),
        subst(n, s, e.value),
        subst(n + 1, lift(s, 0), e.body)
      )
  }
}

/**
 * Substitute the innermost (0) variable.
 * subst0(s, e) = subst(0, s, e)
 */
export function subst0(s: Expr, e: Expr): Expr {
  return subst(0, s, e)
}

/**
 * Instantiation: apply a list of arguments to a term.
 * This is like iterated subst0.
 */
export function instantiate(e: Expr, args: Expr[]): Expr {
  return args.reduce((acc, arg) => subst0(arg, acc), e)
}

/**
 * Check syntactic equality of expressions.
 */
export function exprEq(e1: Expr, e2: Expr): boolean {
  if (e1.tag !== e2.tag) return false

  switch (e1.tag) {
    case 'var':
      return e1.idx === (e2 as typeof e1).idx

    case 'sort': {
      const s2 = e2 as typeof e1
      return levelEq(e1.level, s2.level)
    }

    case 'pi': {
      const p2 = e2 as typeof e1
      return exprEq(e1.dom, p2.dom) && exprEq(e1.body, p2.body)
    }

    case 'lam': {
      const l2 = e2 as typeof e1
      return exprEq(e1.dom, l2.dom) && exprEq(e1.body, l2.body)
    }

    case 'app': {
      const a2 = e2 as typeof e1
      return exprEq(e1.fn, a2.fn) && exprEq(e1.arg, a2.arg)
    }

    case 'const':
      return e1.name === (e2 as typeof e1).name

    case 'let': {
      const l2 = e2 as typeof e1
      return (
        exprEq(e1.type, l2.type) &&
        exprEq(e1.value, l2.value) &&
        exprEq(e1.body, l2.body)
      )
    }
  }
}

import { levelEq } from '../syntax/level.js'

/**
 * Clone an expression (deep copy).
 * Useful for ensuring expressions are independent.
 */
export function clone(e: Expr): Expr {
  switch (e.tag) {
    case 'var':
      return eVar(e.idx)
    case 'sort':
      return eSort(e.level)
    case 'pi':
      return ePi(clone(e.dom), clone(e.body))
    case 'lam':
      return eLam(clone(e.dom), clone(e.body))
    case 'app':
      return eApp(clone(e.fn), clone(e.arg))
    case 'const':
      return eConst(e.name)
    case 'let':
      return eLet(clone(e.type), clone(e.value), clone(e.body))
  }
}
