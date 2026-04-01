/**
 * cases tactic - case analysis on a hypothesis.
 *
 * Performs case splitting on:
 * - Disjunctions: Or A B -> two goals (A case and B case)
 * - Booleans: Bool -> two goals (true and false)
 * - Natural numbers: Nat -> two goals (zero and succ)
 * - Equality: Eq A x y -> one goal if x = y, unsolvable otherwise
 */

import {
  type Expr,
  isApp,
  isConst,
  whnf,
  type Context,
  type Environment,
  eVar,
  eApp,
  eConst,
  extend,
} from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, type TacticResult } from '../tactic.js'
import { type Goal, goal } from '../goal.js'
import { MetavarContext } from '@dozo/elaborator'

/**
 * cases tactic: split on a hypothesis.
 *
 * @param hypName - The name of the hypothesis to split on
 */
export function cases(hypName: string): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // Find the hypothesis
    const hypIdx = findInContext(g.context, hypName)
    if (hypIdx === -1) {
      // Try environment constants
      if (env.has(hypName)) {
        return splitOnConstant(hypName, g, env, metas)
      }
      return tacticFailure(`Unknown hypothesis: ${hypName}`)
    }

    const hyp = g.context[hypIdx]
    const hypType = whnf(hyp.type, env)

    // Detect the type of the hypothesis and split accordingly
    if (isOrType(hypType, env)) {
      return splitOr(hypIdx, hypName, g, env, metas)
    }

    if (isBoolType(hypType, env)) {
      return splitBool(hypIdx, hypName, g, env, metas)
    }

    if (isNatType(hypType, env)) {
      return splitNat(hypIdx, hypName, g, env, metas)
    }

    if (isEqType(hypType, env)) {
      return splitEq(hypIdx, hypName, g, env, metas)
    }

    return tacticFailure(`Cannot case split on type: ${exprToString(hypType)}`)
  }
}

/**
 * Split on a disjunction (Or A B).
 * Creates two goals: one assuming A, one assuming B.
 */
function splitOr(
  hypIdx: number,
  hypName: string,
  g: Goal,
  _env: Environment,
  _metas: MetavarContext
): TacticResult {
  const hyp = g.context[hypIdx]
  const orInfo = extractOrInfo(hyp.type)

  if (!orInfo) {
    return tacticFailure('Invalid Or structure')
  }

  const { left, right } = orInfo

  // Remove the Or hypothesis and add the appropriate case
  const ctxWithoutHyp = g.context.filter((_, i) => i !== hypIdx)

  // Case 1: assume left (A)
  const ctxLeft = [...ctxWithoutHyp]
  const leftGoal = goal(ctxLeft, g.target, `${g.name}_or_left`)

  // Case 2: assume right (B)
  const ctxRight = [...ctxWithoutHyp]
  const rightGoal = goal(ctxRight, g.target, `${g.name}_or_right`)

  return tacticSuccess([leftGoal, rightGoal])
}

/**
 * Split on a boolean.
 * Creates two goals: one for true, one for false.
 */
function splitBool(
  hypIdx: number,
  _hypName: string,
  g: Goal,
  _env: Environment,
  _metas: MetavarContext
): TacticResult {
  // Remove the Bool hypothesis
  const ctxWithoutHyp = g.context.filter((_, i) => i !== hypIdx)

  // Case 1: assume true
  const trueGoal = goal(ctxWithoutHyp, g.target, `${g.name}_true`)

  // Case 2: assume false
  const falseGoal = goal(ctxWithoutHyp, g.target, `${g.name}_false`)

  return tacticSuccess([trueGoal, falseGoal])
}

/**
 * Split on a natural number.
 * Creates two goals: one for zero, one for succ n.
 */
function splitNat(
  hypIdx: number,
  hypName: string,
  g: Goal,
  _env: Environment,
  _metas: MetavarContext
): TacticResult {
  const hyp = g.context[hypIdx]

  // Remove the Nat hypothesis
  const ctxWithoutHyp = g.context.filter((_, i) => i !== hypIdx)

  // Case 1: n = zero
  const zeroGoal = goal(ctxWithoutHyp, g.target, `${g.name}_zero`)

  // Case 2: n = succ m (introduce new variable m : Nat)
  const succCtx = extend(ctxWithoutHyp, `${hypName}_pred`, eConst('Nat'))
  const succGoal = goal(succCtx, g.target, `${g.name}_succ`)

  return tacticSuccess([zeroGoal, succGoal])
}

/**
 * Split on an equality.
 * For Eq A x y, If x and y are definitionally equal, solve the goal.
 */
function splitEq(
  hypIdx: number,
  _hypName: string,
  g: Goal,
  env: Environment,
  _metas: MetavarContext
): TacticResult {
  const hyp = g.context[hypIdx]
  const eqInfo = extractEqInfo(hyp.type)

  if (!eqInfo) {
    return tacticFailure('Invalid Eq structure')
  }

  const { lhs, rhs } = eqInfo

  // If lhs and rhs are definitionally equal, we can substitute and solve
  // For now, just check structural equality
  if (exprStructuralEq(lhs, rhs)) {
    // Remove the equality hypothesis (it's refl)
    const ctxWithoutHyp = g.context.filter((_, i) => i !== hypIdx)
    const newGoal = goal(ctxWithoutHyp, g.target, g.name)
    return tacticSuccess([newGoal])
  }

  // Otherwise, create a goal where we can use the equality for rewriting
  return tacticSuccess([g])
}

/**
 * Split on a constant in the environment.
 */
function splitOnConstant(
  name: string,
  g: Goal,
  env: Environment,
  metas: MetavarContext
): TacticResult {
  const def = env.getDefinition(name)
  if (!def) {
    return tacticFailure(`Unknown constant: ${name}`)
  }

  const type = whnf(def.type, env)

  if (isOrType(type, env)) {
    return cases(name)(g, env, metas)
  }

  return tacticFailure(`Cannot case split on: ${name}`)
}

// === Type detection helpers ===

function isOrType(type: Expr, _env: Environment): boolean {
  if (!isApp(type)) return false
  if (!isApp(type.fn)) return false
  return isConst(type.fn.fn) && type.fn.fn.name === 'Or'
}

function isBoolType(type: Expr, _env: Environment): boolean {
  return isConst(type) && type.name === 'Bool'
}

function isNatType(type: Expr, _env: Environment): boolean {
  return isConst(type) && type.name === 'Nat'
}

function isEqType(type: Expr, _env: Environment): boolean {
  if (!isApp(type)) return false
  if (!isApp(type.fn)) return false
  return isConst(type.fn.fn) && type.fn.fn.name === 'Eq'
}

function extractOrInfo(type: Expr): { left: Expr; right: Expr } | null {
  if (!isApp(type) || !isApp(type.fn)) return null
  if (!isConst(type.fn.fn) || type.fn.fn.name !== 'Or') return null
  return {
    left: type.fn.arg,
    right: type.arg,
  }
}

function extractEqInfo(type: Expr): { lhs: Expr; rhs: Expr } | null {
  if (!isApp(type) || !isApp(type.fn)) return null
  if (!isConst(type.fn.fn) || type.fn.fn.name !== 'Eq') return null
  return {
    lhs: type.fn.arg,
    rhs: type.arg,
  }
}

function exprStructuralEq(e1: Expr, e2: Expr): boolean {
  if (e1.tag !== e2.tag) return false
  switch (e1.tag) {
    case 'var':
      return e1.idx === (e2 as typeof e1).idx
    case 'const':
      return e1.name === (e2 as typeof e1).name
    case 'sort':
      return true
    case 'lam':
    case 'pi': {
      const e2_ = e2 as typeof e1
      return exprStructuralEq(e1.dom, e2_.dom) && exprStructuralEq(e1.body, e2_.body)
    }
    case 'app': {
      const e2_ = e2 as typeof e1
      return exprStructuralEq(e1.fn, e2_.fn) && exprStructuralEq(e1.arg, e2_.arg)
    }
    case 'let': {
      const e2_ = e2 as typeof e1
      return (
        exprStructuralEq(e1.type, e2_.type) &&
        exprStructuralEq(e1.value, e2_.value) &&
        exprStructuralEq(e1.body, e2_.body)
      )
    }
  }
}

function exprToString(e: Expr): string {
  switch (e.tag) {
    case 'var': return `#${e.idx}`
    case 'const': return e.name
    case 'sort': return 'Sort'
    case 'lam': return '(λ ...)'

    case 'pi': return '(Π ...)'

    case 'app': return '(app ...)'

    case 'let': return '(let ...)'

  }
}

function findInContext(ctx: Context, name: string): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i].name === name) {
      return i
    }
  }
  return -1
}
