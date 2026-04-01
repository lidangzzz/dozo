/**
 * simp tactic - simplification using rewriting rules.
 *
 * Simplifies the goal using a set of rewrite rules. Rules can be:
 * - Global lemmas in the environment
 * - Local hypotheses in the context
 * - Built-in computation rules (arithmetic, boolean, etc.)
 */

import {
  type Expr,
  isApp,
  isConst,
  whnf,
  isPi,
  type Context,
  type Environment,
} from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, type TacticResult } from '../tactic.js'
import { type Goal, goal } from '../goal.js'
import { MetavarContext } from '@dozo/elaborator'

/**
 * A simplification rule.
 */
export interface SimpRule {
  /** The left-hand side to match */
  lhs: Expr
  /** The right-hand side to replace with */
  rhs: Expr
  /** Optional name for the rule */
  name?: string
}

/**
 * simp tactic: simplify the goal using rewrite rules.
 *
 * @param rules - Optional list of specific rules to use. If not provided, uses all available rules.
 */
export function simp(rules?: SimpRule[]): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // Collect all available rules
    const allRules = rules ?? collectRules(g.context, env)

    if (allRules.length === 0) {
      return tacticFailure('No simplification rules available')
    }

    // Try to apply each rule
    for (const rule of allRules) {
      const result = trySimpRule(g, rule, env, metas)
      if (result.success) {
        return result
      }
    }

    // If no rule worked, try built-in simplification
    const builtinResult = tryBuiltinSimp(g, env, metas)
    if (builtinResult.success) {
      return builtinResult
    }

    return tacticFailure('No applicable simplification found')
  }
}

/**
 * simp only with specific hypotheses.
 */
export function simpOnly(hypNames: string[]): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    const rules: SimpRule[] = []

    for (const name of hypNames) {
      const idx = findInContext(g.context, name)
      if (idx !== -1) {
        const hyp = g.context[idx]
        const eqInfo = extractEquality(whnf(hyp.type, env))
        if (eqInfo) {
          rules.push({ lhs: eqInfo.lhs, rhs: eqInfo.rhs, name })
        }
      }
    }

    if (rules.length === 0) {
      return tacticFailure('No valid equality hypotheses found')
    }

    return simp(rules)(g, env, metas)
  }
}

/**
 * Collect all simplification rules from context and environment.
 */
function collectRules(ctx: Context, env: Environment): SimpRule[] {
  const rules: SimpRule[] = []

  // Collect from context
  for (const entry of ctx) {
    const eqInfo = extractEquality(whnf(entry.type, env))
    if (eqInfo) {
      rules.push({
        lhs: eqInfo.lhs,
        rhs: eqInfo.rhs,
        name: entry.name,
      })
    }
  }

  // Collect from environment (definitions that are equalities)
  for (const name of env.names()) {
    const def = env.getDefinition(name)
    if (def?.value) {
      const eqInfo = extractEquality(whnf(def.type, env))
      if (eqInfo) {
        rules.push({
          lhs: eqInfo.lhs,
          rhs: eqInfo.rhs,
          name,
        })
      }
    }
  }

  return rules
}

/**
 * Try to apply a simplification rule.
 */
function trySimpRule(
  g: Goal,
  rule: SimpRule,
  env: Environment,
  _metas: MetavarContext
): TacticResult {
  // Try to find and replace occurrences of lhs with rhs
  const newTarget = tryRewrite(g.target, rule.lhs, rule.rhs, env)

  if (newTarget === null) {
    return tacticFailure('Rule not applicable')
  }

  // If nothing changed, rule didn't apply
  if (exprEquals(newTarget, g.target, env)) {
    return tacticFailure('Rule did not change goal')
  }

  const newGoal = goal(g.context, newTarget, g.name)
  return tacticSuccess([newGoal])
}

/**
 * Try built-in simplifications.
 */
function tryBuiltinSimp(
  g: Goal,
  env: Environment,
  _metas: MetavarContext
): TacticResult {
  const target = whnf(g.target, env)

  // Try arithmetic simplifications
  const arithResult = tryArithSimp(target, env)
  if (arithResult !== null) {
    const newGoal = goal(g.context, arithResult, g.name)
    return tacticSuccess([newGoal])
  }

  // Try logical simplifications
  const logicResult = tryLogicSimp(target, env)
  if (logicResult !== null) {
    const newGoal = goal(g.context, logicResult, g.name)
    return tacticSuccess([newGoal])
  }

  return tacticFailure('No built-in simplification applicable')
}

/**
 * Try arithmetic simplifications.
 */
function tryArithSimp(target: Expr, env: Environment): Expr | null {
  target // unused
  env // unused
  // TODO: Implement arithmetic simplification
  // - n + 0 = n
  // - 0 + n = n
  // - n * 0 = 0
  // - n * 1 = n
  // etc.
  return null
}

/**
 * Try logical simplifications.
 */
function tryLogicSimp(target: Expr, env: Environment): Expr | null {
  target // unused
  env // unused
  // TODO: Implement logical simplification
  // - True /\ b = b
  // - False /\ b = False
  // - True \/ b = True
  // - False \/ b = b
  // - ~ True = False
  // - ~ False = True
  // etc.
  return null
}

/**
 * Try to rewrite once in an expression.
 */
function tryRewrite(e: Expr, from: Expr, to: Expr, env: Environment): Expr | null {
  // Check if this expression matches
  if (exprEquals(e, from, env)) {
    return to
  }

  // Recurse into subexpressions
  switch (e.tag) {
    case 'var':
    case 'sort':
    case 'const':
      return null
    case 'lam':
      const domResult = tryRewrite(e.dom, from, to, env)
      if (domResult) {
        return { tag: 'lam', dom: domResult, body: e.body }
      }
      const bodyResult = tryRewrite(e.body, from, to, env)
      if (bodyResult) {
        return { tag: 'lam', dom: e.dom, body: bodyResult }
      }
      return null
    case 'pi':
      const piDomResult = tryRewrite(e.dom, from, to, env)
      if (piDomResult) {
        return { tag: 'pi', dom: piDomResult, body: e.body }
      }
      const piBodyResult = tryRewrite(e.body, from, to, env)
      if (piBodyResult) {
        return { tag: 'pi', dom: e.dom, body: piBodyResult }
      }
      return null
    case 'app':
      const fnResult = tryRewrite(e.fn, from, to, env)
      if (fnResult) {
        return { tag: 'app', fn: fnResult, arg: e.arg }
      }
      const argResult = tryRewrite(e.arg, from, to, env)
      if (argResult) {
        return { tag: 'app', fn: e.fn, arg: argResult }
      }
      return null
    case 'let':
      const typeResult = tryRewrite(e.type, from, to, env)
      if (typeResult) {
        return { tag: 'let', type: typeResult, value: e.value, body: e.body }
      }
      const valueResult = tryRewrite(e.value, from, to, env)
      if (valueResult) {
        return { tag: 'let', type: e.type, value: valueResult, body: e.body }
      }
      const letBodyResult = tryRewrite(e.body, from, to, env)
      if (letBodyResult) {
        return { tag: 'let', type: e.type, value: e.value, body: letBodyResult }
      }
      return null
  }
}

/**
 * Check if two expressions are structurally equal.
 */
function exprEquals(e1: Expr, e2: Expr, _env: Environment): boolean {
  if (e1.tag !== e2.tag) return false

  switch (e1.tag) {
    case 'var':
      return e1.idx === (e2 as typeof e1).idx
    case 'sort':
      return true // Simplified
    case 'const':
      return e1.name === (e2 as typeof e1).name
    case 'lam':
    case 'pi': {
      const e2_ = e2 as typeof e1
      return exprEquals(e1.dom, e2_.dom, _env) && exprEquals(e1.body, e2_.body, _env)
    }
    case 'app': {
      const e2_ = e2 as typeof e1
      return exprEquals(e1.fn, e2_.fn, _env) && exprEquals(e1.arg, e2_.arg, _env)
    }
    case 'let': {
      const e2_ = e2 as typeof e1
      return (
        exprEquals(e1.type, e2_.type, _env) &&
        exprEquals(e1.value, e2_.value, _env) &&
        exprEquals(e1.body, e2_.body, _env)
      )
    }
  }
}

/**
 * Extract equality info from a type.
 */
function extractEquality(type: Expr): { lhs: Expr; rhs: Expr } | null {
  type = whnf(type, undefined as any)

  if (!isApp(type)) return null

  if (isApp(type.fn)) {
    const inner = type.fn
    if (isApp(inner.fn) && isConst(inner.fn.fn) && inner.fn.fn.name === 'Eq') {
      return {
        lhs: inner.arg,
        rhs: type.arg,
      }
    }
  }

  return null
}

/**
 * Find a variable by name in the context.
 */
function findInContext(ctx: Context, name: string): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i].name === name) {
      return i
    }
  }
  return -1
}
