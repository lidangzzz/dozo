/**
 * De Bruijn index conversion.
 *
 * Converts named expressions to de Bruijn indexed expressions.
 * De Bruijn indices eliminate the need for capture-avoiding substitution.
 *
 * In de Bruijn notation:
 * - λx. λy. x becomes λ. λ. 1 (the 1 refers to the second binder)
 * - λx. λy. y becomes λ. λ. 0 (the 0 refers to the innermost binder)
 */

import type { NamedExpr } from '../syntax/binder.js'
import {
  type Expr,
  eVar,
  eSort,
  ePi,
  eLam,
  eApp,
  eConst,
  eLet,
} from '../syntax/expr.js'
import type { Level } from '../syntax/level.js'

/**
 * Context for tracking bound variables during conversion.
 */
type NameContext = string[]

/**
 * Convert a named expression to de Bruijn indexed expression.
 */
export function toDeBruijn(expr: NamedExpr): Expr {
  return convert(expr, [])
}

function convert(expr: NamedExpr, ctx: NameContext): Expr {
  switch (expr.tag) {
    case 'var': {
      const idx = lookupVar(expr.name, ctx)
      if (idx === -1) {
        throw new Error(`Unbound variable: ${expr.name}`)
      }
      return eVar(idx)
    }

    case 'sort':
      return eSort(expr.level)

    case 'pi': {
      const dom = convert(expr.dom, ctx)
      const body = convert(expr.body, [expr.name, ...ctx])
      return ePi(dom, body)
    }

    case 'lam': {
      const dom = convert(expr.dom, ctx)
      const body = convert(expr.body, [expr.name, ...ctx])
      return eLam(dom, body)
    }

    case 'app': {
      const fn = convert(expr.fn, ctx)
      const arg = convert(expr.arg, ctx)
      return eApp(fn, arg)
    }

    case 'const':
      return eConst(expr.name)

    case 'let': {
      const type = convert(expr.type, ctx)
      const value = convert(expr.value, ctx)
      const body = convert(expr.body, [expr.name, ...ctx])
      return eLet(type, value, body)
    }
  }
}

/**
 * Look up a variable name in the context.
 * Returns the de Bruijn index, or -1 if not found.
 */
function lookupVar(name: string, ctx: NameContext): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i] === name) {
      return i
    }
  }
  return -1
}

/**
 * Generate fresh variable names for pretty printing.
 */
export function freshName(base: string, used: Set<string>): string {
  if (!used.has(base)) return base

  let i = 0
  while (used.has(`${base}${i}`)) {
    i++
  }
  return `${base}${i}`
}
