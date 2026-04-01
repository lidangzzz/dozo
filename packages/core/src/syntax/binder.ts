/**
 * Named expressions for surface syntax and pretty printing.
 *
 * While the kernel uses de Bruijn indices, we provide named
 * expressions for parsing and pretty printing.
 */

import type { Level } from './level.js'

export interface NamedExprVar {
  readonly tag: 'var'
  readonly name: string
}

export interface NamedExprSort {
  readonly tag: 'sort'
  readonly level: Level
}

export interface NamedExprPi {
  readonly tag: 'pi'
  readonly name: string
  readonly dom: NamedExpr
  readonly body: NamedExpr
}

export interface NamedExprLam {
  readonly tag: 'lam'
  readonly name: string
  readonly dom: NamedExpr
  readonly body: NamedExpr
}

export interface NamedExprApp {
  readonly tag: 'app'
  readonly fn: NamedExpr
  readonly arg: NamedExpr
}

export interface NamedExprConst {
  readonly tag: 'const'
  readonly name: string
}

export interface NamedExprLet {
  readonly tag: 'let'
  readonly name: string
  readonly type: NamedExpr
  readonly value: NamedExpr
  readonly body: NamedExpr
}

export type NamedExpr =
  | NamedExprVar
  | NamedExprSort
  | NamedExprPi
  | NamedExprLam
  | NamedExprApp
  | NamedExprConst
  | NamedExprLet

// Smart constructors
export function namedVar(name: string): NamedExprVar {
  return { tag: 'var', name }
}

export function namedSort(level: Level): NamedExprSort {
  return { tag: 'sort', level }
}

export function namedPi(
  name: string,
  dom: NamedExpr,
  body: NamedExpr
): NamedExprPi {
  return { tag: 'pi', name, dom, body }
}

export function namedLam(
  name: string,
  dom: NamedExpr,
  body: NamedExpr
): NamedExprLam {
  return { tag: 'lam', name, dom, body }
}

export function namedApp(fn: NamedExpr, arg: NamedExpr): NamedExprApp {
  return { tag: 'app', fn, arg }
}

export function namedConst(name: string): NamedExprConst {
  return { tag: 'const', name }
}

export function namedLet(
  name: string,
  type: NamedExpr,
  value: NamedExpr,
  body: NamedExpr
): NamedExprLet {
  return { tag: 'let', name, type, value, body }
}

/**
 * Binder information for contexts.
 */
export interface Binder {
  readonly name: string
  readonly type: NamedExpr
}

export function binder(name: string, type: NamedExpr): Binder {
  return { name, type }
}
