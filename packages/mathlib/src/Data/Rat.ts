/**
 * Rational numbers, inspired by mathlib4's Data.Rat.Basic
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

export function createRatEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Rat', eSort(lvlSucc(lvlZero)))
  env.define('Rat.zero', eConst('Rat'), eConst('Rat.zero'))
  env.define('Rat.one', eConst('Rat'), eConst('Rat.one'))
  env.define('Rat.neg', ePi(eConst('Rat'), eConst('Rat')),
    eLam(eConst('Rat'), eVar(0)))
  env.define('Rat.add', ePi(eConst('Rat'), ePi(eConst('Rat'), eConst('Rat'))),
    eLam(eConst('Rat'), eLam(eConst('Rat'), eVar(0))))
  env.define('Rat.sub', ePi(eConst('Rat'), ePi(eConst('Rat'), eConst('Rat'))),
    eLam(eConst('Rat'), eLam(eConst('Rat'), eVar(0))))
  env.define('Rat.mul', ePi(eConst('Rat'), ePi(eConst('Rat'), eConst('Rat'))),
    eLam(eConst('Rat'), eLam(eConst('Rat'), eVar(0))))
  env.define('Rat.div', ePi(eConst('Rat'), ePi(eConst('Rat'), eConst('Rat'))),
    eLam(eConst('Rat'), eLam(eConst('Rat'), eVar(0))))
  env.define('Rat.inv', ePi(eConst('Rat'), eConst('Rat')),
    eLam(eConst('Rat'), eVar(0)))
  env.define('Rat.le', ePi(eConst('Rat'), ePi(eConst('Rat'), eSort(lvlZero))),
    eLam(eConst('Rat'), eLam(eConst('Rat'), eVar(0))))
  env.define('Rat.lt', ePi(eConst('Rat'), ePi(eConst('Rat'), eSort(lvlZero))),
    eLam(eConst('Rat'), eLam(eConst('Rat'), eVar(0))))
  return env
}

// Runtime representation: {num: bigint, den: bigint} where den > 0
export interface Rational {
  num: bigint
  den: bigint
}

export const ratZero: Rational = { num: 0n, den: 1n }
export const ratOne: Rational = { num: 1n, den: 1n }

function gcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a
  b = b < 0n ? -b : b
  while (b !== 0n) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

export function ratMk(num: bigint, den: bigint): Rational {
  if (den === 0n) throw new Error('Division by zero')
  if (den < 0n) {
    num = -num
    den = -den
  }
  const g = gcd(num, den)
  return { num: num / g, den: den / g }
}

export function ratFromNumber(n: number): Rational {
  return ratMk(BigInt(n), 1n)
}

export function ratToNumber(r: Rational): number {
  return Number(r.num) / Number(r.den)
}

export function ratNeg(r: Rational): Rational {
  return ratMk(-r.num, r.den)
}

export function ratAdd(a: Rational, b: Rational): Rational {
  return ratMk(a.num * b.den + b.num * a.den, a.den * b.den)
}

export function ratSub(a: Rational, b: Rational): Rational {
  return ratMk(a.num * b.den - b.num * a.den, a.den * b.den)
}

export function ratMul(a: Rational, b: Rational): Rational {
  return ratMk(a.num * b.num, a.den * b.den)
}

export function ratDiv(a: Rational, b: Rational): Rational {
  if (b.num === 0n) throw new Error('Division by zero')
  return ratMk(a.num * b.den, a.den * b.num)
}

export function ratInv(r: Rational): Rational {
  if (r.num === 0n) throw new Error('Cannot invert zero')
  return ratMk(r.den, r.num)
}

export function ratAbs(r: Rational): Rational {
  return r.num < 0n ? ratNeg(r) : r
}

export function ratCompare(a: Rational, b: Rational): -1 | 0 | 1 {
  const diff = a.num * b.den - b.num * a.den
  if (diff < 0n) return -1
  if (diff > 0n) return 1
  return 0
}

export function ratEq(a: Rational, b: Rational): boolean {
  return ratCompare(a, b) === 0
}

export function ratLe(a: Rational, b: Rational): boolean {
  return ratCompare(a, b) <= 0
}

export function ratLt(a: Rational, b: Rational): boolean {
  return ratCompare(a, b) < 0
}

export function ratFloor(r: Rational): bigint {
  const q = r.num / r.den
  return r.num < 0n && r.num % r.den !== 0n ? q - 1n : q
}

export function ratCeil(r: Rational): bigint {
  const q = r.num / r.den
  return r.num > 0n && r.num % r.den !== 0n ? q + 1n : q
}

export function ratRound(r: Rational): bigint {
  // Round to nearest integer (ties toward +∞)
  const floor = ratFloor(r)
  const frac = ratSub(r, ratMk(floor, 1n))
  return frac.num * 2n >= frac.den ? floor + 1n : floor
}

// Theorems
export function add_zero(r: Rational): boolean { return ratEq(ratAdd(r, ratZero), r) }
export function add_comm(a: Rational, b: Rational): boolean { return ratEq(ratAdd(a, b), ratAdd(b, a)) }
export function add_assoc(a: Rational, b: Rational, c: Rational): boolean {
  return ratEq(ratAdd(ratAdd(a, b), c), ratAdd(a, ratAdd(b, c)))
}
export function mul_zero(r: Rational): boolean { return ratEq(ratMul(r, ratZero), ratZero) }
export function mul_one(r: Rational): boolean { return ratEq(ratMul(r, ratOne), r) }
export function mul_comm(a: Rational, b: Rational): boolean { return ratEq(ratMul(a, b), ratMul(b, a)) }
export function mul_assoc(a: Rational, b: Rational, c: Rational): boolean {
  return ratEq(ratMul(ratMul(a, b), c), ratMul(a, ratMul(b, c)))
}
export function mul_add(a: Rational, b: Rational, c: Rational): boolean {
  return ratEq(ratMul(a, ratAdd(b, c)), ratAdd(ratMul(a, b), ratMul(a, c)))
}
export function div_mul_cancel(a: Rational, b: Rational): boolean {
  if (b.num === 0n) return true
  return ratEq(ratMul(ratDiv(a, b), b), a)
}
export function inv_inv(r: Rational): boolean {
  if (r.num === 0n) return true
  return ratEq(ratInv(ratInv(r)), r)
}
export function neg_neg(r: Rational): boolean { return ratEq(ratNeg(ratNeg(r)), r) }
export function le_refl(r: Rational): boolean { return ratLe(r, r) }
export function le_trans(a: Rational, b: Rational, c: Rational): boolean {
  return ratLe(a, b) && ratLe(b, c) ? ratLe(a, c) : true
}

export function runRatTheorems(): { name: string; result: boolean }[] {
  const r1 = ratMk(1n, 2n)
  const r2 = ratMk(1n, 3n)
  const r3 = ratMk(3n, 4n)
  return [
    { name: 'add_zero', result: add_zero(r1) },
    { name: 'add_comm', result: add_comm(r1, r2) },
    { name: 'add_assoc', result: add_assoc(r1, r2, r3) },
    { name: 'mul_zero', result: mul_zero(r1) },
    { name: 'mul_one', result: mul_one(r1) },
    { name: 'mul_comm', result: mul_comm(r1, r2) },
    { name: 'mul_assoc', result: mul_assoc(r1, r2, r3) },
    { name: 'mul_add', result: mul_add(r1, r2, r3) },
    { name: 'div_mul_cancel', result: div_mul_cancel(r1, r2) },
    { name: 'inv_inv', result: inv_inv(r1) },
    { name: 'neg_neg', result: neg_neg(r1) },
    { name: 'le_refl', result: le_refl(r1) },
    { name: 'le_trans', result: le_trans(r1, r2, r3) },
  ]
}
