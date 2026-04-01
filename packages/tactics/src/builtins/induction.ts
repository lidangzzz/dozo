/**
 * induction tactic - proof by induction on a natural number.
 *
 * For a goal P n where n : Nat, induction produces:
 * - Base case: P zero
 * - Inductive case: forall m : Nat, P m -> P (succ m)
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
  ePi,
  eLam,
  extend,
} from '@dozo/core'
import { type Tactic, tacticSuccess, tacticFailure, type TacticResult } from '../tactic.js'
import { type Goal, goal } from '../goal.js'
import { MetavarContext } from '@dozo/elaborator'

/**
 * induction tactic: perform induction on a variable.
 *
 * @param varName - The name of the variable to induct on
 * @param motive - Optional custom motive (P : Nat -> Prop)
 */
export function induction(varName: string, motive?: Expr): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    // Find the variable
    const varIdx = findInContext(g.context, varName)
    if (varIdx === -1) {
      return tacticFailure(`Unknown variable: ${varName}`)
    }

    const varType = whnf(g.context[varIdx].type, env)

    // Check it's a Nat
    if (!isNatType(varType, env)) {
      return tacticFailure(`Variable ${varName} is not a Nat`)
    }

    // Use custom motive or infer from goal
    const p = motive ?? inferMotive(g, varIdx, env)

    return performInduction(g, varIdx, varName, p, env, metas)
  }
}

/**
 * induction' variant that automatically uses the goal target as the motive.
 */
export function inductionAuto(varName: string): Tactic {
  return (g: Goal, env: Environment, metas: MetavarContext): TacticResult => {
    const varIdx = findInContext(g.context, varName)
    if (varIdx === -1) {
      return tacticFailure(`Unknown variable: ${varName}`)
    }

    const varType = whnf(g.context[varIdx].type, env)
    if (!isNatType(varType, env)) {
      return tacticFailure(`Variable ${varName} is not a Nat`)
    }

    // Infer motive: P n = target (with n abstracted)
    const p = inferMotive(g, varIdx, env)

    return performInduction(g, varIdx, varName, p, env, metas)
  }
}

/**
 * Perform the induction, creating base and inductive goals.
 */
function performInduction(
  g: Goal,
  varIdx: number,
  varName: string,
  motive: Expr,
  _env: Environment,
  _metas: MetavarContext
): TacticResult {
  // Remove the induction variable from context
  const ctxWithoutVar = g.context.filter((_, i) => i !== varIdx)

  // Base case: P zero
  // Substitute zero for the variable in the motive
  const baseTarget = substVar(motive, varIdx, eConst('zero'))
  const baseGoal = goal(ctxWithoutVar, baseTarget, `${g.name}_base`)

  // Inductive case: forall m : Nat, P m -> P (succ m)
  // Create new variable m : Nat
  const mType = eConst('Nat')
  const mCtx = extend(ctxWithoutVar, `${varName}_ih`, mType)

  // IH: P m (with m at position 0)
  const ihTarget = substVar(motive, varIdx + 1, eVar(0))

  // Goal: P (succ m)
  const succTarget = substVar(motive, varIdx + 1, eApp(eConst('succ'), eVar(0)))

  // The inductive goal is: given P m, prove P (succ m)
  const indCtx = extend(mCtx, 'ih', ihTarget)
  const indGoal = goal(indCtx, succTarget, `${g.name}_ind`)

  return tacticSuccess([baseGoal, indGoal])
}

/**
 * Infer the motive from the goal.
 * If target is P n, returns P.
 */
function inferMotive(g: Goal, varIdx: number, _env: Environment): Expr {
  // The motive is the target with the variable abstract
  // P = fun n : Nat => target
  return eLam(eConst('Nat'), g.target)
}

/**
 * Substitute a variable with an expression in a term.
 * Simplified version - just handles the case we need.
 */
function substVar(e: Expr, varIdx: number, replacement: Expr): Expr {
  switch (e.tag) {
    case 'var':
      if (e.idx === varIdx) {
        return replacement
      } else if (e.idx > varIdx) {
        return eVar(e.idx - 1)
      }
      return e
    case 'sort':
    case 'const':
      return e
    case 'lam':
      return {
        tag: 'lam',
        dom: substVar(e.dom, varIdx, replacement),
        body: substVar(e.body, varIdx + 1, liftExpr(replacement)),
      }
    case 'pi':
      return {
        tag: 'pi',
        dom: substVar(e.dom, varIdx, replacement),
        body: substVar(e.body, varIdx + 1, liftExpr(replacement)),
      }
    case 'app':
      return {
        tag: 'app',
        fn: substVar(e.fn, varIdx, replacement),
        arg: substVar(e.arg, varIdx, replacement),
      }
    case 'let':
      return {
        tag: 'let',
        type: substVar(e.type, varIdx, replacement),
        value: substVar(e.value, varIdx, replacement),
        body: substVar(e.body, varIdx + 1, liftExpr(replacement)),
      }
  }
}

/**
 * Lift an expression (increment free variables).
 */
function liftExpr(e: Expr): Expr {
  switch (e.tag) {
    case 'var':
      return eVar(e.idx + 1)
    case 'sort':
    case 'const':
      return e
    case 'lam':
      return {
        tag: 'lam',
        dom: liftExpr(e.dom),
        body: e.body, // Bound variable, don't lift
      }
    case 'pi':
      return {
        tag: 'pi',
        dom: liftExpr(e.dom),
        body: e.body,
      }
    case 'app':
      return {
        tag: 'app',
        fn: liftExpr(e.fn),
        arg: liftExpr(e.arg),
      }
    case 'let':
      return {
        tag: 'let',
        type: liftExpr(e.type),
        value: liftExpr(e.value),
        body: e.body,
      }
  }
}

function isNatType(type: Expr, _env: Environment): boolean {
  return isConst(type) && type.name === 'Nat'
}

function findInContext(ctx: Context, name: string): number {
  for (let i = 0; i < ctx.length; i++) {
    if (ctx[i].name === name) {
      return i
    }
  }
  return -1
}
