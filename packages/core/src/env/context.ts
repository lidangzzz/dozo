/**
 * Local context for type checking.
 *
 * The context tracks bound variables and their types during type checking.
 * Contexts grow as we go under binders.
 */

import type { Expr } from '../syntax/expr.js'

/**
 * A context entry represents a bound variable with its type.
 */
export interface ContextEntry {
  readonly name: string
  readonly type: Expr
}

/**
 * A context is a list of entries, with innermost binder first.
 */
export type Context = ContextEntry[]

/**
 * Empty context constant.
 */
export const emptyContextValue: Context = []

/**
 * Create an empty context.
 */
export function emptyContext(): Context {
  return []
}

/**
 * Extend a context with a new entry.
 */
export function extend(ctx: Context, name: string, type: Expr): Context {
  return [{ name, type }, ...ctx]
}

/**
 * Extend a context with multiple entries.
 */
export function extendAll(ctx: Context, entries: ContextEntry[]): Context {
  return [...entries, ...ctx]
}

/**
 * Look up a variable by de Bruijn index.
 */
export function lookup(ctx: Context, idx: number): ContextEntry | null {
  if (idx < 0 || idx >= ctx.length) {
    return null
  }
  return ctx[idx]
}

/**
 * Get the size of the context.
 */
export function size(ctx: Context): number {
  return ctx.length
}

/**
 * Check if context is empty.
 */
export function isEmpty(ctx: Context): boolean {
  return ctx.length === 0
}

/**
 * Get all names in the context.
 */
export function names(ctx: Context): string[] {
  return ctx.map((e) => e.name)
}

/**
 * Get all types in the context.
 */
export function types(ctx: Context): Expr[] {
  return ctx.map((e) => e.type)
}
