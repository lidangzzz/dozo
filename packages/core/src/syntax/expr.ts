/**
 * Core expression types for the theorem prover.
 *
 * Uses de Bruijn indices for variable binding to avoid
 * capture-avoiding substitution issues.
 *
 * Expression grammar:
 *   e ::= x           (variable, de Bruijn index)
 *       | Sort u      (universe at level u)
 *       | Pi A B      (dependent function type: (x : A) -> B)
 *       | Lam A b     (lambda abstraction: fun (x : A) => b)
 *       | App f a     (application: f a)
 *       | Const n     (global constant reference)
 *       | Let v b     (let binding: let x := v; b)
 */

import type { Level } from './level.js'

// Expression tags as const for type narrowing
export const ExprTag = {
  Var: 'var',
  Sort: 'sort',
  Pi: 'pi',
  Lam: 'lam',
  App: 'app',
  Const: 'const',
  Let: 'let',
} as const

export type ExprTag = (typeof ExprTag)[keyof typeof ExprTag]

/**
 * Variable - de Bruijn index.
 * Index 0 refers to the innermost bound variable.
 */
export interface ExprVar {
  readonly tag: typeof ExprTag.Var
  readonly idx: number
}

/**
 * Universe/Sort at a given level.
 * Sort 0 is Prop, Sort (succ 0) is Type, etc.
 */
export interface ExprSort {
  readonly tag: typeof ExprTag.Sort
  readonly level: Level
}

/**
 * Dependent function type (Pi type).
 * Pi A B represents (x : A) -> B where x is bound in B.
 * If B doesn't depend on x, this is just A -> B.
 */
export interface ExprPi {
  readonly tag: typeof ExprTag.Pi
  readonly dom: Expr
  readonly body: Expr
}

/**
 * Lambda abstraction.
 * Lam A b represents fun (x : A) => b where x is bound in b.
 */
export interface ExprLam {
  readonly tag: typeof ExprTag.Lam
  readonly dom: Expr
  readonly body: Expr
}

/**
 * Function application.
 * App f a represents f applied to a.
 */
export interface ExprApp {
  readonly tag: typeof ExprTag.App
  readonly fn: Expr
  readonly arg: Expr
}

/**
 * Global constant reference.
 * Refers to a definition or axiom in the environment.
 */
export interface ExprConst {
  readonly tag: typeof ExprTag.Const
  readonly name: string
}

/**
 * Let binding.
 * Let v b represents let x := v; b where x is bound in b.
 */
export interface ExprLet {
  readonly tag: typeof ExprTag.Let
  readonly type: Expr
  readonly value: Expr
  readonly body: Expr
}

export type Expr =
  | ExprVar
  | ExprSort
  | ExprPi
  | ExprLam
  | ExprApp
  | ExprConst
  | ExprLet

// Smart constructors
export function eVar(idx: number): ExprVar {
  return { tag: ExprTag.Var, idx }
}

export function eSort(level: Level): ExprSort {
  return { tag: ExprTag.Sort, level }
}

export function ePi(dom: Expr, body: Expr): ExprPi {
  return { tag: ExprTag.Pi, dom, body }
}

export function eLam(dom: Expr, body: Expr): ExprLam {
  return { tag: ExprTag.Lam, dom, body }
}

export function eApp(fn: Expr, arg: Expr): ExprApp {
  return { tag: ExprTag.App, fn, arg }
}

export function eConst(name: string): ExprConst {
  return { tag: ExprTag.Const, name }
}

export function eLet(type: Expr, value: Expr, body: Expr): ExprLet {
  return { tag: ExprTag.Let, type, value, body }
}

// Type guards
export function isVar(e: Expr): e is ExprVar {
  return e.tag === ExprTag.Var
}

export function isSort(e: Expr): e is ExprSort {
  return e.tag === ExprTag.Sort
}

export function isPi(e: Expr): e is ExprPi {
  return e.tag === ExprTag.Pi
}

export function isLam(e: Expr): e is ExprLam {
  return e.tag === ExprTag.Lam
}

export function isApp(e: Expr): e is ExprApp {
  return e.tag === ExprTag.App
}

export function isConst(e: Expr): e is ExprConst {
  return e.tag === ExprTag.Const
}

export function isLet(e: Expr): e is ExprLet {
  return e.tag === ExprTag.Let
}

/**
 * Count the number of free variables in an expression.
 */
export function freeVars(e: Expr): Set<number> {
  const fv = new Set<number>()

  function go(e: Expr, depth: number): void {
    switch (e.tag) {
      case 'var':
        if (e.idx >= depth) {
          fv.add(e.idx - depth)
        }
        break
      case 'sort':
        break
      case 'pi':
        go(e.dom, depth)
        go(e.body, depth + 1)
        break
      case 'lam':
        go(e.dom, depth)
        go(e.body, depth + 1)
        break
      case 'app':
        go(e.fn, depth)
        go(e.arg, depth)
        break
      case 'const':
        break
      case 'let':
        go(e.type, depth)
        go(e.value, depth)
        go(e.body, depth + 1)
        break
    }
  }

  go(e, 0)
  return fv
}

/**
 * Check if an expression is closed (no free variables).
 */
export function isClosed(e: Expr): boolean {
  return freeVars(e).size === 0
}
