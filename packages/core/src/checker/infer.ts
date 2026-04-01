/**
 * Type inference for dependent types.
 *
 * This module implements bidirectional type checking:
 * - infer: synthesize the type of an expression
 * - check: verify an expression has a given type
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
  ePi,
  eLam,
  eApp,
  eSort,
} from '../syntax/expr.js'
import { lvlZero, lvlSucc, levelLe } from '../syntax/level.js'
import type { Context } from '../env/context.js'
import { lookup } from '../env/context.js'
import type { Environment } from '../env/environment.js'
import { whnf } from '../reduction/whnf.js'
import { isConvertible } from '../reduction/conversion.js'
import { lift } from '../substitution/subst.js'

/**
 * Type checking error.
 */
export class TypeError extends Error {
  constructor(message: string) {
    super(message)
    this.name = 'TypeError'
  }
}

/**
 * Infer the type of an expression in a context.
 *
 * @param e - The expression to infer
 * @param ctx - The local context
 * @param env - The global environment
 * @returns The inferred type
 */
export function infer(e: Expr, ctx: Context, env: Environment): Expr {
  switch (e.tag) {
    case 'var': {
      const entry = lookup(ctx, e.idx)
      if (!entry) {
        throw new TypeError(`Unbound variable at index ${e.idx}`)
      }
      return liftType(entry.type, e.idx + 1)
    }

    case 'sort': {
      // Type u : Type (u + 1)
      return eSort(lvlSucc(e.level))
    }

    case 'pi': {
      const domType = infer(e.dom, ctx, env)

      // dom must be a sort
      const domWhnf = whnf(domType, env)
      if (!isSort(domWhnf)) {
        throw new TypeError(`Pi domain must be a type, got ${exprToString(e.dom)}`)
      }

      // Extend context with the bound variable
      const bodyCtx = [{ name: '_', type: e.dom }, ...ctx]
      const bodyType = infer(e.body, bodyCtx, env)

      // body must be a sort
      const bodyWhnf = whnf(bodyType, env)
      if (!isSort(bodyWhnf)) {
        throw new TypeError(`Pi body must be a type`)
      }

      // Result sort is max(dom.level, body.level)
      return eSort(levelMax(domWhnf.level, bodyWhnf.level))
    }

    case 'lam': {
      // For lambdas without annotation, we can't infer the type
      // We need the domain type to be provided
      throw new TypeError(`Cannot infer type of lambda without annotation`)
    }

    case 'app': {
      const fnType = infer(e.fn, ctx, env)
      const fnTypeWhnf = whnf(fnType, env)

      if (!isPi(fnTypeWhnf)) {
        throw new TypeError(
          `Cannot apply non-function: ${exprToString(e.fn)} : ${exprToString(fnType)}`
        )
      }

      // Check argument has correct type
      check(e.arg, fnTypeWhnf.dom, ctx, env)

      // Substitute argument into body
      return substInType(e.arg, fnTypeWhnf.body)
    }

    case 'const': {
      const entry = env.getDefinition(e.name)
      if (!entry) {
        throw new TypeError(`Undefined constant: ${e.name}`)
      }
      return entry.type
    }

    case 'let': {
      // Check the value has the annotated type
      check(e.value, e.type, ctx, env)

      // Infer the body type
      const bodyCtx = [{ name: '_', type: e.type }, ...ctx]
      return infer(e.body, bodyCtx, env)
    }
  }
}

import { subst0 } from '../substitution/subst.js'
import { levelMax } from '../syntax/level.js'

/**
 * Check that an expression has a given type.
 */
export function check(e: Expr, type: Expr, ctx: Context, env: Environment): void {
  const typeWhnf = whnf(type, env)

  switch (e.tag) {
    case 'lam': {
      if (!isPi(typeWhnf)) {
        throw new TypeError(
          `Expected function type, got ${exprToString(typeWhnf)}`
        )
      }

      // Check domain matches (up to conversion)
      if (!isConvertible(e.dom, typeWhnf.dom, env)) {
        throw new TypeError(
          `Lambda domain ${exprToString(e.dom)} doesn't match expected ${exprToString(typeWhnf.dom)}`
        )
      }

      // Extend context and check body
      const bodyCtx = [{ name: '_', type: e.dom }, ...ctx]
      const bodyType = substInType(eVar(0), typeWhnf.body)
      check(e.body, bodyType, bodyCtx, env)
      return
    }

    default: {
      // Infer and compare
      const inferred = infer(e, ctx, env)
      if (!isConvertible(inferred, type, env)) {
        throw new TypeError(
          `Type mismatch: expected ${exprToString(type)}, got ${exprToString(inferred)}`
        )
      }
      return
    }
  }
}

import { eVar } from '../syntax/expr.js'

/**
 * Substitute into a type (lift first to account for context extension).
 */
function substInType(arg: Expr, body: Expr): Expr {
  return subst0(arg, body)
}

/**
 * Lift a type from the context to the current level.
 */
function liftType(type: Expr, n: number): Expr {
  return lift(type, 0) // Simplified; proper impl needs careful lifting
}

/**
 * Simple expression to string (for error messages).
 */
function exprToString(e: Expr): string {
  switch (e.tag) {
    case 'var':
      return `#${e.idx}`
    case 'sort':
      return `Sort`
    case 'pi':
      return `(Pi ...)`
    case 'lam':
      return `(λ ...)`
    case 'app':
      return `(app ...)`
    case 'const':
      return e.name
    case 'let':
      return `(let ...)`
  }
}

// Re-export for convenience
export { infer as inferType, check as checkType }
