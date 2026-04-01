/**
 * Main elaborator module.
 *
 * Elaboration converts surface syntax to kernel terms, inferring
 * implicit arguments and solving unification constraints.
 */

import {
  type Expr,
  type NamedExpr,
  type Context,
  Environment,
  emptyContext,
  toDeBruijn,
  infer,
  check,
  TypeError,
} from '@dozo/core'
import { MetavarContext } from './metavar.js'
import { unify } from './unification.js'

/**
 * Elaboration result.
 */
export interface ElaborationResult {
  success: boolean
  term?: Expr
  type?: Expr
  error?: string
}

/**
 * Elaborator state.
 */
export class Elaborator {
  readonly metas = new MetavarContext()

  constructor(readonly env: Environment = Environment.empty()) {}

  /**
   * Elaborate a named expression to a kernel term.
   */
  elaborate(expr: NamedExpr, ctx: Context = emptyContext()): ElaborationResult {
    try {
      // Convert to de Bruijn
      const term = toDeBruijn(expr)

      // Infer type
      const type = infer(term, ctx, this.env)

      // Substitute solved metavariables
      const solvedTerm = this.metas.substitute(term)
      const solvedType = this.metas.substitute(type)

      // Check for unsolved metavariables
      if (this.metas.hasUnassigned(solvedTerm)) {
        return {
          success: false,
          error: 'Unsolved metavariables remain',
        }
      }

      return {
        success: true,
        term: solvedTerm,
        type: solvedType,
      }
    } catch (err) {
      if (err instanceof TypeError) {
        return { success: false, error: err.message }
      }
      throw err
    }
  }

  /**
   * Elaborate an expression against an expected type.
   */
  elaborateAgainst(
    expr: NamedExpr,
    expected: Expr,
    ctx: Context = emptyContext()
  ): ElaborationResult {
    try {
      // Convert to de Bruijn
      const term = toDeBruijn(expr)

      // Check against expected type
      check(term, expected, ctx, this.env)

      // Substitute solved metavariables
      const solvedTerm = this.metas.substitute(term)

      return {
        success: true,
        term: solvedTerm,
        type: expected,
      }
    } catch (err) {
      if (err instanceof TypeError) {
        return { success: false, error: err.message }
      }
      throw err
    }
  }

  /**
   * Add a definition to the environment.
   */
  define(name: string, type: Expr, value: Expr): void {
    this.env.define(name, type, value)
  }

  /**
   * Add an axiom to the environment.
   */
  axiom(name: string, type: Expr): void {
    this.env.axiom(name, type)
  }
}

/**
 * Elaborate a named expression.
 */
export function elaborate(
  expr: NamedExpr,
  env?: Environment
): ElaborationResult {
  const elab = new Elaborator(env)
  return elab.elaborate(expr)
}
