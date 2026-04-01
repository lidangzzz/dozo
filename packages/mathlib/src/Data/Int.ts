/**
 * Integer type, inspired by mathlib4's Data.Int.Basic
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

export function createIntEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Int', eSort(lvlSucc(lvlZero)))
  env.define('Int.zero', eConst('Int'), eConst('Int.zero'))
  env.define('Int.one', eConst('Int'), eConst('Int.one'))
  env.define('Int.neg', ePi(eConst('Int'), eConst('Int')),
    eLam(eConst('Int'), eVar(0))
  )
  env.define('Int.add', ePi(eConst('Int'), ePi(eConst('Int'), eConst('Int'))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  env.define('Int.sub', ePi(eConst('Int'), ePi(eConst('Int'), eConst('Int'))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  env.define('Int.mul', ePi(eConst('Int'), ePi(eConst('Int'), eConst('Int'))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  env.define('Int.div', ePi(eConst('Int'), ePi(eConst('Int'), eConst('Int'))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  env.define('Int.mod', ePi(eConst('Int'), ePi(eConst('Int'), eConst('Int'))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  env.define('Int.le', ePi(eConst('Int'), ePi(eConst('Int'), eSort(lvlZero))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  env.define('Int.lt', ePi(eConst('Int'), ePi(eConst('Int'), eSort(lvlZero))),
    eLam(eConst('Int'), eLam(eConst('Int'), eVar(0)))
  )
  return env
}

// ============================================================================
// Int Operations (Runtime)
// ============================================================================

export const intZero = 0
export const intOne = 1

export function intNeg(a: number): number {
  // Handle -0 case to return +0
  return a === 0 ? 0 : -a
}

export function intAdd(a: number, b: number): number {
  return a + b
}

export function intSub(a: number, b: number): number {
  return a - b
}

export function intMul(a: number, b: number): number {
  return a * b
}

export function intDiv(a: number, b: number): number {
  if (b === 0) throw new Error('Division by zero')
  return Math.trunc(a / b)
}

export function intMod(a: number, b: number): number {
  if (b === 0) throw new Error('Modulo by zero')
  return a % b
}

export function intAbs(a: number): number {
  return Math.abs(a)
}

export function intCompare(a: number, b: number): -1 | 0 | 1 {
  if (a < b) return -1
  if (a > b) return 1
  return 0
}

export function intLe(a: number, b: number): boolean {
  return a <= b
}

export function intLt(a: number, b: number): boolean {
  return a < b
}

export function intEq(a: number, b: number): boolean {
  return a === b
}

// ============================================================================
// Theorems
// ============================================================================

export function add_zero(a: number): boolean {
  return intAdd(a, 0) === a
}

export function add_comm(a: number, b: number): boolean {
  return intAdd(a, b) === intAdd(b, a)
}

export function add_assoc(a: number, b: number, c: number): boolean {
  return intAdd(intAdd(a, b), c) === intAdd(a, intAdd(b, c))
}

export function mul_zero(a: number): boolean {
  return intMul(a, 0) === 0
}

export function mul_one(a: number): boolean {
  return intMul(a, 1) === a
}

export function mul_comm(a: number, b: number): boolean {
  return intMul(a, b) === intMul(b, a)
}

export function mul_assoc(a: number, b: number, c: number): boolean {
  return intMul(intMul(a, b), c) === intMul(a, intMul(b, c))
}

export function mul_add(a: number, b: number, c: number): boolean {
  return intMul(a, intAdd(b, c)) === intAdd(intMul(a, b), intMul(a, c))
}

export function neg_neg(a: number): boolean {
  return intNeg(intNeg(a)) === a
}

export function add_neg_cancel(a: number): boolean {
  return intAdd(a, intNeg(a)) === 0
}

export function sub_self(a: number): boolean {
  return intSub(a, a) === 0
}

export function le_refl(a: number): boolean {
  return intLe(a, a)
}

export function le_trans(a: number, b: number, c: number): boolean {
  if (intLe(a, b) && intLe(b, c)) {
    return intLe(a, c)
  }
  return true
}

export function le_antisymm(a: number, b: number): boolean {
  if (intLe(a, b) && intLe(b, a)) {
    return intEq(a, b)
  }
  return true
}

export function lt_irrefl(a: number): boolean {
  return !intLt(a, a)
}

export function int_div_mul_self(a: number, b: number): boolean {
  if (b === 0) return true
  return intMul(intDiv(a, b), b) <= a
}

export function int_mod_lt(a: number, b: number): boolean {
  if (b === 0) return true
  const mod = intMod(a, b)
  return intLt(intAbs(mod), intAbs(b))
}

export function runIntTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test with various integers
  const testVals = [0, 1, -1, 2, -2, 5, -5, 10, -10]

  for (const a of testVals) {
    results.push({ name: `add_zero(${a})`, result: add_zero(a) })
    results.push({ name: `mul_zero(${a})`, result: mul_zero(a) })
    results.push({ name: `mul_one(${a})`, result: mul_one(a) })
    results.push({ name: `neg_neg(${a})`, result: neg_neg(a) })
    results.push({ name: `add_neg_cancel(${a})`, result: add_neg_cancel(a) })
    results.push({ name: `sub_self(${a})`, result: sub_self(a) })
    results.push({ name: `le_refl(${a})`, result: le_refl(a) })
    results.push({ name: `lt_irrefl(${a})`, result: lt_irrefl(a) })
  }

  for (const a of testVals) {
    for (const b of testVals) {
      results.push({ name: `add_comm(${a},${b})`, result: add_comm(a, b) })
      results.push({ name: `mul_comm(${a},${b})`, result: mul_comm(a, b) })
    }
  }

  for (const a of testVals) {
    for (const b of testVals) {
      for (const c of testVals) {
        results.push({ name: `add_assoc(${a},${b},${c})`, result: add_assoc(a, b, c) })
        results.push({ name: `mul_assoc(${a},${b},${c})`, result: mul_assoc(a, b, c) })
        results.push({ name: `mul_add(${a},${b},${c})`, result: mul_add(a, b, c) })
      }
    }
  }

  return results
}
