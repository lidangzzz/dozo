/**
 * exact tactic - provide an exact proof term.
 *
 * exact t checks that t has the expected type and solves the goal.
 */

import { type Expr, isConvertible, whnf } from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure } from '../tactic.js'
import type { Environment } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { infer } from '@dozo/core'

/**
 * exact tactic: provide an exact proof term.
 *
 * Checks that the term has the goal's target type.
 */
export function exact(term: Expr): Tactic {
  return (g, env: Environment, _metas: MetavarContext) => {
    try {
      // Infer the type of the term
      const termType = infer(term, g.context, env)

      // Check it's convertible to the goal target
      if (isConvertible(termType, g.target, env)) {
        return tacticSuccess([]) // Goal solved!
      }

      return tacticFailure(
        `Type mismatch: expected ${exprToString(g.target)}, got ${exprToString(termType)}`
      )
    } catch (err) {
      const message = err instanceof Error ? err.message : 'Unknown error'
      return tacticFailure(message)
    }
  }
}

/**
 * exact with a named hypothesis.
 */
export function exactHyp(name: string): Tactic {
  return (g, env: Environment, metas: MetavarContext) => {
    // Look up in context
    const idx = findInContext(g.context, name)
    if (idx !== -1) {
      const term: Expr = { tag: 'var', idx }
      return exact(term)(g, env, metas)
    }

    // Try environment
    if (env.has(name)) {
      const term: Expr = { tag: 'const', name }
      return exact(term)(g, env, metas)
    }

    return tacticFailure(`Unknown hypothesis: ${name}`)
  }
}

/**
 * Find a variable by name in the context.
 */
function findInContext(ctx: import('@dozo/core').Context, name: string): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i].name === name) {
      return i
    }
  }
  return -1
}

function exprToString(e: Expr): string {
  switch (e.tag) {
    case 'var':
      return `#${e.idx}`
    case 'sort':
      return 'Sort'
    case 'pi':
      return '(Pi ...)'
    case 'lam':
      return '(lam ...)'
    case 'app':
      return '(app ...)'
    case 'const':
      return e.name
    case 'let':
      return '(let ...)'
  }
}
