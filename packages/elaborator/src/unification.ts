/**
 * Unification algorithm for dependent types.
 *
 * Unification attempts to make two terms equal by solving for
 * metavariables. This is the core of type inference.
 */

import { type Expr, isVar, isLam, isPi, isApp, isSort, isConst, isLet } from '@dozo/core'
import { MetavarContext, type MetavarId } from './metavar.js'
import { whnf } from '@dozo/core'
import { levelEq } from '@dozo/core'
import type { Environment } from '@dozo/core'

/**
 * Unification error.
 */
export class UnificationError extends Error {
  constructor(message: string, public lhs: Expr, public rhs: Expr) {
    super(message)
    this.name = 'UnificationError'
  }
}

/**
 * Unification result.
 */
export interface UnifyResult {
  success: boolean
  error?: string
}

/**
 * Unify two expressions, solving metavariables.
 */
export function unify(
  e1: Expr,
  e2: Expr,
  metas: MetavarContext,
  env?: Environment
): UnifyResult {
  try {
    unifyCore(e1, e2, metas, env)
    return { success: true }
  } catch (err) {
    if (err instanceof UnificationError) {
      return { success: false, error: err.message }
    }
    throw err
  }
}

function unifyCore(
  e1: Expr,
  e2: Expr,
  metas: MetavarContext,
  env?: Environment
): void {
  // Reduce to WHNF first
  const t1 = whnf(e1, env)
  const t2 = whnf(e2, env)

  // Check if either is a metavariable
  if (isVar(t1) && t1.idx < 0) {
    const id = -(t1.idx + 1)
    solveMeta(id, t2, metas, env)
    return
  }

  if (isVar(t2) && t2.idx < 0) {
    const id = -(t2.idx + 1)
    solveMeta(id, t1, metas, env)
    return
  }

  // Same expression
  if (t1 === t2) return

  // Different tags
  if (t1.tag !== t2.tag) {
    throw new UnificationError('Cannot unify different expression forms', t1, t2)
  }

  switch (t1.tag) {
    case 'var': {
      const v2 = t2 as typeof t1
      if (t1.idx !== v2.idx) {
        throw new UnificationError(`Variable mismatch: ${t1.idx} vs ${v2.idx}`, t1, t2)
      }
      return
    }

    case 'sort': {
      const s2 = t2 as typeof t1
      if (!levelEq(t1.level, s2.level)) {
        throw new UnificationError('Universe level mismatch', t1, t2)
      }
      return
    }

    case 'pi': {
      const p2 = t2 as typeof t1
      unifyCore(t1.dom, p2.dom, metas, env)
      unifyCore(t1.body, p2.body, metas, env)
      return
    }

    case 'lam': {
      const l2 = t2 as typeof t1
      unifyCore(t1.dom, l2.dom, metas, env)
      unifyCore(t1.body, l2.body, metas, env)
      return
    }

    case 'app': {
      const a2 = t2 as typeof t1
      unifyCore(t1.fn, a2.fn, metas, env)
      unifyCore(t1.arg, a2.arg, metas, env)
      return
    }

    case 'const': {
      const c2 = t2 as typeof t1
      if (t1.name !== c2.name) {
        throw new UnificationError(`Constant mismatch: ${t1.name} vs ${c2.name}`, t1, t2)
      }
      return
    }

    case 'let': {
      const l2 = t2 as typeof t1
      unifyCore(t1.type, l2.type, metas, env)
      unifyCore(t1.value, l2.value, metas, env)
      unifyCore(t1.body, l2.body, metas, env)
      return
    }
  }
}

/**
 * Solve a metavariable with a solution.
 */
function solveMeta(
  id: MetavarId,
  solution: Expr,
  metas: MetavarContext,
  env?: Environment
): void {
  // Check if solution contains the metavariable (occurs check)
  if (occursIn(id, solution, metas)) {
    throw new UnificationError('Occurs check failed', solution, solution)
  }

  // Assign the solution
  if (!metas.assign(id, solution)) {
    // Check if existing solution is compatible
    const existing = metas.getSolution(id)
    if (existing) {
      unifyCore(existing, solution, metas, env)
    }
  }
}

/**
 * Check if a metavariable occurs in an expression.
 */
function occursIn(id: MetavarId, e: Expr, metas: MetavarContext): boolean {
  switch (e.tag) {
    case 'var':
      if (e.idx < 0) {
        const vid = -(e.idx + 1)
        if (vid === id) return true
        // Check transitive occurrence through solved metas
        const solution = metas.getSolution(vid)
        if (solution && occursIn(id, solution, metas)) return true
      }
      return false
    case 'sort':
      return false
    case 'pi':
      return occursIn(id, e.dom, metas) || occursIn(id, e.body, metas)
    case 'lam':
      return occursIn(id, e.dom, metas) || occursIn(id, e.body, metas)
    case 'app':
      return occursIn(id, e.fn, metas) || occursIn(id, e.arg, metas)
    case 'const':
      return false
    case 'let':
      return (
        occursIn(id, e.type, metas) ||
        occursIn(id, e.value, metas) ||
        occursIn(id, e.body, metas)
      )
  }
}
