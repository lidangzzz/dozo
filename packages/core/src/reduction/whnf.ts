/**
 * Weak Head Normal Form (WHNF) reduction.
 *
 * WHNF reduces only the outermost redexes, not under binders.
 * This is the primary reduction used in conversion checking.
 *
 * Reduction rules:
 * - β-reduction: (λx. b) a → b[a/x]
 * - δ-reduction: unfold definitions (when provided)
 * - let-reduction: let x := v; b → b[v/x]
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
  isLam,
  isApp,
  isConst,
  isLet,
} from '../syntax/expr.js'
import { subst0 } from '../substitution/subst.js'
import type { Environment } from '../env/environment.js'

/**
 * Reduce an expression to weak head normal form.
 *
 * @param e - The expression to reduce
 * @param env - Optional environment for unfolding definitions
 * @returns The expression in WHNF
 */
export function whnf(e: Expr, env?: Environment): Expr {
  let current = e

  while (true) {
    // Application: try to reduce if function is a lambda
    if (isApp(current)) {
      const fn = whnf(current.fn, env)

      if (isLam(fn)) {
        // β-reduction: (λx. b) a → b[a/x]
        current = subst0(current.arg, fn.body)
        continue
      }

      // If function is not a lambda, we're done
      if (fn !== current.fn) {
        current = eApp(fn, current.arg)
      }
      return current
    }

    // Let: reduce to body with value substituted
    if (isLet(current)) {
      // let-reduction: let x := v; b → b[v/x]
      current = subst0(current.value, current.body)
      continue
    }

    // Constant: try to unfold definition
    if (isConst(current) && env) {
      const def = env.getDefinition(current.name)
      if (def && def.value) {
        // δ-reduction: unfold definition
        current = def.value
        continue
      }
    }

    // No more reduction possible
    return current
  }
}

/**
 * Check if an expression is in WHNF.
 */
export function isWhnf(e: Expr, env?: Environment): boolean {
  if (isLam(e)) return true
  if (isPi(e)) return true
  if (isSort(e)) return true
  if (isVar(e)) return true
  if (isConst(e)) return true

  if (isApp(e)) {
    const fn = whnf(e.fn, env)
    return !isLam(fn)
  }

  if (isLet(e)) {
    return false
  }

  return true
}

/**
 * Full normalization (reduce under binders).
 * This is more expensive but produces canonical forms.
 */
export function normalize(e: Expr, env?: Environment): Expr {
  const eWhnf = whnf(e, env)

  switch (eWhnf.tag) {
    case 'var':
    case 'sort':
    case 'const':
      return eWhnf

    case 'pi':
      return ePi(normalize(eWhnf.dom, env), normalizeBody(eWhnf.body, env))

    case 'lam':
      return eLam(normalize(eWhnf.dom, env), normalizeBody(eWhnf.body, env))

    case 'app':
      return eApp(normalize(eWhnf.fn, env), normalize(eWhnf.arg, env))

    case 'let':
      // Shouldn't reach here after whnf
      return eLet(
        normalize(eWhnf.type, env),
        normalize(eWhnf.value, env),
        normalizeBody(eWhnf.body, env)
      )
  }
}

/**
 * Normalize a body (expression under a binder).
 * We lift the body, normalize it, then lower it back.
 */
function normalizeBody(body: Expr, env?: Environment): Expr {
  // For simplicity, we just normalize directly.
  // In a proper implementation, we'd need to handle the bound variable.
  return normalize(body, env)
}

import { isPi, isSort } from '../syntax/expr.js'
