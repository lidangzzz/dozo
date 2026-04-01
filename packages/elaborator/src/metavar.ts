/**
 * Metavariables for elaboration.
 *
 * Metavariables (often written ?m) are placeholders that get filled
 * during unification. They represent unknown terms that need to be solved.
 */

import { type Expr, eVar } from '@dozo/core'

/**
 * A metavariable identifier.
 */
export type MetavarId = number

/**
 * A metavariable state.
 */
export interface Metavar {
  readonly id: MetavarId
  readonly name: string
  solution?: Expr
}

/**
 * Metavariable context.
 */
export class MetavarContext {
  private metas: Map<MetavarId, Metavar> = new Map()
  private nextId: MetavarId = 0

  /**
   * Create a fresh metavariable.
   */
  fresh(name: string = 'm'): Metavar {
    const id = this.nextId++
    const meta: Metavar = { id, name: `${name}${id}` }
    this.metas.set(id, meta)
    return meta
  }

  /**
   * Get a metavariable by id.
   */
  get(id: MetavarId): Metavar | undefined {
    return this.metas.get(id)
  }

  /**
   * Assign a solution to a metavariable.
   */
  assign(id: MetavarId, solution: Expr): boolean {
    const meta = this.metas.get(id)
    if (!meta) return false

    if (meta.solution) {
      // Already assigned - check consistency
      return false
    }

    meta.solution = solution
    return true
  }

  /**
   * Check if a metavariable is assigned.
   */
  isAssigned(id: MetavarId): boolean {
    const meta = this.metas.get(id)
    return meta?.solution !== undefined
  }

  /**
   * Get the solution of a metavariable.
   */
  getSolution(id: MetavarId): Expr | undefined {
    return this.metas.get(id)?.solution
  }

  /**
   * Get all unassigned metavariables.
   */
  getUnassigned(): Metavar[] {
    return Array.from(this.metas.values()).filter((m) => !m.solution)
  }

  /**
   * Create an expression referencing a metavariable.
   */
  expr(meta: Metavar): Expr {
    // We use a special encoding for metavariables
    // A metavariable is represented as a var with a negative index
    return { tag: 'var', idx: -(meta.id + 1) }
  }

  /**
   * Check if an expression contains unassigned metavariables.
   */
  hasUnassigned(e: Expr): boolean {
    switch (e.tag) {
      case 'var':
        if (e.idx < 0) {
          const id = -(e.idx + 1)
          return !this.isAssigned(id)
        }
        return false
      case 'sort':
        return false
      case 'pi':
        return this.hasUnassigned(e.dom) || this.hasUnassigned(e.body)
      case 'lam':
        return this.hasUnassigned(e.dom) || this.hasUnassigned(e.body)
      case 'app':
        return this.hasUnassigned(e.fn) || this.hasUnassigned(e.arg)
      case 'const':
        return false
      case 'let':
        return (
          this.hasUnassigned(e.type) ||
          this.hasUnassigned(e.value) ||
          this.hasUnassigned(e.body)
        )
    }
  }

  /**
   * Substitute all assigned metavariables in an expression.
   */
  substitute(e: Expr): Expr {
    switch (e.tag) {
      case 'var': {
        if (e.idx < 0) {
          const id = -(e.idx + 1)
          const solution = this.getSolution(id)
          if (solution) {
            return this.substitute(solution)
          }
        }
        return e
      }
      case 'sort':
        return e
      case 'pi':
        return {
          tag: 'pi',
          dom: this.substitute(e.dom),
          body: this.substitute(e.body),
        }
      case 'lam':
        return {
          tag: 'lam',
          dom: this.substitute(e.dom),
          body: this.substitute(e.body),
        }
      case 'app':
        return {
          tag: 'app',
          fn: this.substitute(e.fn),
          arg: this.substitute(e.arg),
        }
      case 'const':
        return e
      case 'let':
        return {
          tag: 'let',
          type: this.substitute(e.type),
          value: this.substitute(e.value),
          body: this.substitute(e.body),
        }
    }
  }
}
