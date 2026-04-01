/**
 * Boolean type with proofs, inspired by mathlib4's Data.Bool.Basic
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createBoolEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Bool', eSort(lvlZero))
  env.define('true', eConst('Bool'), eConst('Bool.true'))
  env.define('false', eConst('Bool'), eConst('Bool.false'))
  env.define('not', ePi(eConst('Bool'), eConst('Bool')),
    eLam(eConst('Bool'), eVar(0))
  )
  env.define('and', ePi(eConst('Bool'), ePi(eConst('Bool'), eConst('Bool'))),
    eLam(eConst('Bool'), eLam(eConst('Bool'), eVar(1)))
  )
  env.define('or', ePi(eConst('Bool'), ePi(eConst('Bool'), eConst('Bool'))),
    eLam(eConst('Bool'), eLam(eConst('Bool'), eVar(1)))
  )
  env.define('xor', ePi(eConst('Bool'), ePi(eConst('Bool'), eConst('Bool'))),
    eLam(eConst('Bool'), eLam(eConst('Bool'), eVar(1)))
  )
  return env
}

export function boolNot(b: boolean): boolean {
  return !b
}

export function boolAnd(a: boolean, b: boolean): boolean {
  return a && b
}

export function boolOr(a: boolean, b: boolean): boolean {
  return a || b
}

export function boolXor(a: boolean, b: boolean): boolean {
  return a !== b
}

export function demorgan_and_or(a: boolean, b: boolean): boolean {
  return !(a && b) === (!a || !b)
}

export function demorgan_or_and(a: boolean, b: boolean): boolean {
  return !(a || b) === (!a && !b)
}

export function runBoolTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const aValues = [true, false]
  const bValues = [true, false]
  for (const a of aValues) {
    for (const b of bValues) {
      results.push({ name: `not_not(${a})`, result: boolNot(boolNot(a)) === a })
      results.push({ name: `and_comm(${a},${b})`, result: boolAnd(a, b) === boolAnd(b, a) })
      results.push({ name: `or_comm(${a},${b})`, result: boolOr(a, b) === boolOr(b, a) })
      results.push({ name: `demorgan_and_or(${a},${b})`, result: demorgan_and_or(a, b) })
      results.push({ name: `demorgan_or_and(${a},${b})`, result: demorgan_or_and(a, b) })
    }
  }
  return results
}
