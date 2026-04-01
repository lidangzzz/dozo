/**
 * Pretty printer for expressions.
 *
 * Converts expressions back to human-readable syntax.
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
} from '@dozo/core'
import { levelToString } from '@dozo/core'

/**
 * Pretty print an expression.
 */
export function prettyPrint(e: Expr, prec: number = 0): string {
  switch (e.tag) {
    case 'var':
      return `#${e.idx}`

    case 'sort':
      return `Sort ${levelToString(e.level)}`

    case 'pi':
      return printPi(e, prec)

    case 'lam':
      return printLam(e, prec)

    case 'app':
      return printApp(e, prec)

    case 'const':
      return e.name

    case 'let':
      return printLet(e, prec)
  }
}

function printPi(e: Extract<Expr, { tag: 'pi' }>, prec: number): string {
  const body = prettyPrint(e.body, 0)

  // Check if it's a non-dependent arrow
  if (!hasVar(e.body, 0)) {
    const dom = prettyPrint(e.dom, 2)
    const result = `${dom} -> ${body}`
    return prec > 1 ? `(${result})` : result
  }

  const dom = prettyPrint(e.dom, 0)
  const result = `(x : ${dom}) -> ${body}`
  return prec > 0 ? `(${result})` : result
}

function printLam(e: Extract<Expr, { tag: 'lam' }>, prec: number): string {
  const body = prettyPrint(e.body, 0)
  const dom = prettyPrint(e.dom, 0)
  const result = `fun (x : ${dom}) => ${body}`
  return prec > 0 ? `(${result})` : result
}

function printApp(e: Extract<Expr, { tag: 'app' }>, prec: number): string {
  const fn = prettyPrint(e.fn, 1)
  const arg = prettyPrint(e.arg, 2)
  const result = `${fn} ${arg}`
  return prec > 1 ? `(${result})` : result
}

function printLet(e: Extract<Expr, { tag: 'let' }>, prec: number): string {
  const type = prettyPrint(e.type, 0)
  const value = prettyPrint(e.value, 0)
  const body = prettyPrint(e.body, 0)
  const result = `let x : ${type} := ${value}; ${body}`
  return prec > 0 ? `(${result})` : result
}

/**
 * Check if expression contains a free reference to the given variable.
 */
function hasVar(e: Expr, idx: number): boolean {
  switch (e.tag) {
    case 'var':
      return e.idx === idx
    case 'sort':
      return false
    case 'pi':
      return hasVar(e.dom, idx) || hasVar(e.body, idx + 1)
    case 'lam':
      return hasVar(e.dom, idx) || hasVar(e.body, idx + 1)
    case 'app':
      return hasVar(e.fn, idx) || hasVar(e.arg, idx)
    case 'const':
      return false
    case 'let':
      return (
        hasVar(e.type, idx) ||
        hasVar(e.value, idx) ||
        hasVar(e.body, idx + 1)
      )
  }
}

/**
 * Pretty print with names from a context.
 */
export function prettyPrintNamed(e: Expr, names: string[] = []): string {
  switch (e.tag) {
    case 'var': {
      if (e.idx < names.length) {
        return names[e.idx]
      }
      return `#${e.idx}`
    }

    case 'sort':
      return `Sort ${levelToString(e.level)}`

    case 'pi': {
      const dom = prettyPrintNamed(e.dom, names)
      const binderName = freshName('x', names)
      const body = prettyPrintNamed(e.body, [binderName, ...names])
      return `(${binderName} : ${dom}) -> ${body}`
    }

    case 'lam': {
      const dom = prettyPrintNamed(e.dom, names)
      const binderName = freshName('x', names)
      const body = prettyPrintNamed(e.body, [binderName, ...names])
      return `fun (${binderName} : ${dom}) => ${body}`
    }

    case 'app': {
      const fn = prettyPrintNamed(e.fn, names)
      const arg = prettyPrintNamed(e.arg, names)
      return `${fn} ${arg}`
    }

    case 'const':
      return e.name

    case 'let': {
      const type = prettyPrintNamed(e.type, names)
      const value = prettyPrintNamed(e.value, names)
      const binderName = freshName('x', names)
      const body = prettyPrintNamed(e.body, [binderName, ...names])
      return `let ${binderName} : ${type} := ${value}; ${body}`
    }
  }
}

function freshName(base: string, used: string[]): string {
  const usedSet = new Set(used)
  if (!usedSet.has(base)) return base

  let i = 0
  while (usedSet.has(`${base}${i}`)) {
    i++
  }
  return `${base}${i}`
}
