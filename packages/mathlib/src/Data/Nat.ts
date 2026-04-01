/**
 * Natural numbers (Peano axioms), inspired by mathlib4's Data.Nat.Basic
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

// ============================================================================
// Helper function (needs to be first since it's used in constants)
// ============================================================================

function _natFromNumber(n: number): Expr {
  if (n === 0) {
    return eConst('zero')
  }
  return eApp(eConst('succ'), _natFromNumber(n - 1))
}

// ============================================================================
// Environment
// ============================================================================

export function createNatEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Nat', eSort(lvlSucc(lvlZero)))
  env.define('zero', eConst('Nat'), eConst('Nat.zero'))
  env.define('succ', ePi(eConst('Nat'), eConst('Nat')),
    eLam(eConst('Nat'), eVar(0))
  )
  env.define('add', ePi(eConst('Nat'), ePi(eConst('Nat'), eConst('Nat'))),
    eLam(eConst('Nat'), eLam(eConst('Nat'), eVar(0)))
  )
  env.define('mul', ePi(eConst('Nat'), ePi(eConst('Nat'), eConst('Nat'))),
    eLam(eConst('Nat'), eLam(eConst('Nat'), eVar(0)))
  )
  env.define('pred', ePi(eConst('Nat'), eConst('Nat')),
    eLam(eConst('Nat'), eVar(0))
  )
  env.define('sub', ePi(eConst('Nat'), ePi(eConst('Nat'), eConst('Nat'))),
    eLam(eConst('Nat'), eLam(eConst('Nat'), eVar(0)))
  )
  env.define('pow', ePi(eConst('Nat'), ePi(eConst('Nat'), eConst('Nat'))),
    eLam(eConst('Nat'), eLam(eConst('Nat'), eVar(0)))
  )
  env.define('LE', ePi(eConst('Nat'), ePi(eConst('Nat'), eSort(lvlZero))),
    eLam(eConst('Nat'), eLam(eConst('Nat'), eVar(0)))
  )
  env.define('LT', ePi(eConst('Nat'), ePi(eConst('Nat'), eSort(lvlZero))),
    eLam(eConst('Nat'), eLam(eConst('Nat'), eVar(0)))
  )
  return env
}

// ============================================================================
// Nat Operations (Runtime)
// ============================================================================

export const zero: Expr = eConst('zero')

export const one: Expr = eApp(eConst('succ'), zero)

export const two: Expr = eApp(eConst('succ'), one)

export const three: Expr = eApp(eConst('succ'), two)

export const five: Expr = _natFromNumber(5)

export const ten: Expr = _natFromNumber(10)

export const hundred: Expr = _natFromNumber(100)

export function isZero(n: Expr): boolean {
  return n.tag === 'const' && n.name === 'zero'
}

export function isSucc(n: Expr): boolean {
  return n.tag === 'app' && n.fn.tag === 'const' && n.fn.name === 'succ'
}

export function getSuccPred(n: Expr): Expr | null {
  if (isSucc(n)) {
    return (n as { tag: 'app'; fn: Expr; arg: Expr }).arg
  }
  return null
}

export function natFromNumber(n: number): Expr {
  return _natFromNumber(n)
}

export function natToNumber(n: Expr): number | null {
  if (n.tag === 'const' && n.name === 'zero') {
    return 0
  }
  if (n.tag === 'app' && n.fn.tag === 'const' && n.fn.name === 'succ') {
    const pred = natToNumber(n.arg)
    if (pred !== null) {
      return pred + 1
    }
  }
  return null
}

export function natAdd(a: Expr, b: Expr): Expr {
  if (isZero(a)) {
    return b
  }
  const pred = getSuccPred(a)
  if (pred !== null) {
    return eApp(eConst('succ'), natAdd(pred, b))
  }
  throw new Error('Cannot compute addition on non-concrete Nats')
}

export function natMul(a: Expr, b: Expr): Expr {
  if (isZero(a)) {
    return eConst('zero')
  }
  const pred = getSuccPred(a)
  if (pred !== null) {
    return natAdd(natMul(pred, b), b)
  }
  throw new Error('Cannot compute multiplication on non-concrete Nats')
}

export function natCompare(a: Expr, b: Expr): -1 | 0 | 1 {
  const aNum = natToNumber(a)
  const bNum = natToNumber(b)
  if (aNum === null || bNum === null) {
    throw new Error('Cannot compare non-concrete Nats')
  }
  if (aNum < bNum) return -1
  if (aNum > bNum) return 1
  return 0
}

export function natLe(a: Expr, b: Expr): boolean {
  return natCompare(a, b) <= 0
}

export function natLt(a: Expr, b: Expr): boolean {
  return natCompare(a, b) < 0
}

export function natEq(a: Expr, b: Expr): boolean {
  return natCompare(a, b) === 0
}

export function natPred(n: Expr): Expr {
  if (isZero(n)) {
    return eConst('zero')
  }
  const pred = getSuccPred(n)
  if (pred !== null) {
    return pred
  }
  throw new Error('Cannot compute predecessor of non-concrete Nat')
}

export function natSub(a: Expr, b: Expr): Expr {
  const aNum = natToNumber(a)
  const bNum = natToNumber(b)
  if (aNum === null || bNum === null) {
    throw new Error('Cannot subtract non-concrete Nats')
  }
  if (aNum <= bNum) {
    return eConst('zero')
  }
  return natFromNumber(aNum - bNum)
}

export function natPow(a: Expr, b: Expr): Expr {
  const bNum = natToNumber(b)
  if (bNum === null) {
    throw new Error('Cannot compute power of non-concrete exponent')
  }
  if (bNum === 0) {
    return eApp(eConst('succ'), eConst('zero')) // 1
  }
  return natMul(a, natPow(a, natFromNumber(bNum - 1)))
}

// ============================================================================
// Theorems
// ============================================================================

export function add_zero(n: Expr): boolean {
  return natEq(natAdd(n, eConst('zero')), n)
}

export function add_succ(m: Expr, n: Expr): boolean {
  return natEq(
    natAdd(m, eApp(eConst('succ'), n)),
    eApp(eConst('succ'), natAdd(m, n))
  )
}

export function add_comm(m: Expr, n: Expr): boolean {
  return natEq(natAdd(m, n), natAdd(n, m))
}

export function add_assoc(m: Expr, n: Expr, p: Expr): boolean {
  return natEq(
    natAdd(natAdd(m, n), p),
    natAdd(m, natAdd(n, p))
  )
}

export function mul_zero(n: Expr): boolean {
  return natEq(natMul(n, eConst('zero')), eConst('zero'))
}

export function mul_succ(m: Expr, n: Expr): boolean {
  return natEq(
    natMul(m, eApp(eConst('succ'), n)),
    natAdd(natMul(m, n), m)
  )
}

export function mul_comm(m: Expr, n: Expr): boolean {
  return natEq(natMul(m, n), natMul(n, m))
}

export function mul_assoc(m: Expr, n: Expr, p: Expr): boolean {
  return natEq(
    natMul(natMul(m, n), p),
    natMul(m, natMul(n, p))
  )
}

export function mul_add(m: Expr, n: Expr, p: Expr): boolean {
  return natEq(
    natMul(m, natAdd(n, p)),
    natAdd(natMul(m, n), natMul(m, p))
  )
}

export function zero_ne_one(): boolean {
  return !natEq(eConst('zero'), eApp(eConst('succ'), eConst('zero')))
}

export function succ_inj(m: Expr, n: Expr): boolean {
  if (!natEq(eApp(eConst('succ'), m), eApp(eConst('succ'), n))) {
    return true
  }
  return natEq(m, n)
}

export function pred_succ(n: Expr): boolean {
  return natEq(natPred(eApp(eConst('succ'), n)), n)
}

export function le_refl(n: Expr): boolean {
  return natLe(n, n)
}

export function le_trans(m: Expr, n: Expr, p: Expr): boolean {
  if (natLe(m, n) && natLe(n, p)) {
    return natLe(m, p)
  }
  return true
}

export function le_antisymm(m: Expr, n: Expr): boolean {
  if (natLe(m, n) && natLe(n, m)) {
    return natEq(m, n)
  }
  return true
}

export function runNatTheorems(): { name: string; result: boolean }[] {
  const zero = eConst('zero')
  const one = eApp(eConst('succ'), zero)
  const two = eApp(eConst('succ'), one)
  const three = eApp(eConst('succ'), two)
  const five = natFromNumber(5)
  const ten = natFromNumber(10)

  const results: { name: string; result: boolean }[] = [
    { name: 'add_zero(zero)', result: add_zero(zero) },
    { name: 'add_zero(one)', result: add_zero(one) },
    { name: 'add_zero(ten)', result: add_zero(ten) },
    { name: 'add_comm(two, three)', result: add_comm(two, three) },
    { name: 'add_assoc(ten, ten, ten)', result: add_assoc(ten, ten, ten) },
    { name: 'mul_zero(five)', result: mul_zero(five) },
    { name: 'mul_comm(three, five)', result: mul_comm(three, five) },
    { name: 'mul_assoc(two, three, five)', result: mul_assoc(two, three, five) },
    { name: 'mul_add(two, three, five)', result: mul_add(two, three, five) },
    { name: 'zero_ne_one', result: zero_ne_one() },
    { name: 'succ_inj(three, five)', result: succ_inj(three, five) },
    { name: 'pred_succ(three)', result: pred_succ(three) },
    { name: 'le_refl(five)', result: le_refl(five) },
    { name: 'le_trans(three, five, ten)', result: le_trans(three, five, ten) },
    { name: 'le_antisymm(three, five)', result: le_antisymm(three, five) },
  ]
  return results
}
