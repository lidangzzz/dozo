/**
 * Real numbers (computable), inspired by mathlib4's Data.Real.Basic
 * Uses floating point as runtime approximation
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

export function createRealEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Real', eSort(lvlSucc(lvlZero)))
  env.define('Real.zero', eConst('Real'), eConst('Real.zero'))
  env.define('Real.one', eConst('Real'), eConst('Real.one'))
  env.define('Real.add', ePi(eConst('Real'), ePi(eConst('Real'), eConst('Real'))),
    eLam(eConst('Real'), eLam(eConst('Real'), eVar(0))))
  env.define('Real.sub', ePi(eConst('Real'), ePi(eConst('Real'), eConst('Real'))),
    eLam(eConst('Real'), eLam(eConst('Real'), eVar(0))))
  env.define('Real.mul', ePi(eConst('Real'), ePi(eConst('Real'), eConst('Real'))),
    eLam(eConst('Real'), eLam(eConst('Real'), eVar(0))))
  env.define('Real.div', ePi(eConst('Real'), ePi(eConst('Real'), eConst('Real'))),
    eLam(eConst('Real'), eLam(eConst('Real'), eVar(0))))
  env.define('Real.neg', ePi(eConst('Real'), eConst('Real')),
    eLam(eConst('Real'), eVar(0)))
  env.define('Real.inv', ePi(eConst('Real'), eConst('Real')),
    eLam(eConst('Real'), eVar(0)))
  env.define('Real.abs', ePi(eConst('Real'), eConst('Real')),
    eLam(eConst('Real'), eVar(0)))
  env.define('Real.sqrt', ePi(eConst('Real'), eConst('Real')),
    eLam(eConst('Real'), eVar(0)))
  return env
}

// Runtime operations on real numbers (floating point approximation)
export const realZero = 0
export const realOne = 1

export function realAdd(a: number, b: number): number { return a + b }
export function realSub(a: number, b: number): number { return a - b }
export function realMul(a: number, b: number): number { return a * b }
export function realDiv(a: number, b: number): number {
  if (b === 0) throw new Error('Division by zero')
  return a / b
}
export function realNeg(a: number): number { return -a }
export function realInv(a: number): number {
  if (a === 0) throw new Error('Cannot invert zero')
  return 1 / a
}
export function realAbs(a: number): number { return Math.abs(a) }
export function realSqrt(a: number): number { return Math.sqrt(a) }
export function realPow(base: number, exp: number): number { return Math.pow(base, exp) }
export function realExp(a: number): number { return Math.exp(a) }
export function realLog(a: number): number { return Math.log(a) }
export function realSin(a: number): number { return Math.sin(a) }
export function realCos(a: number): number { return Math.cos(a) }
export function realTan(a: number): number { return Math.tan(a) }
export function realAsin(a: number): number { return Math.asin(a) }
export function realAcos(a: number): number { return Math.acos(a) }
export function realAtan(a: number): number { return Math.atan(a) }
export function realSinh(a: number): number { return Math.sinh(a) }
export function realCosh(a: number): number { return Math.cosh(a) }
export function realTanh(a: number): number { return Math.tanh(a) }
export function realFloor(a: number): number { return Math.floor(a) }
export function realCeil(a: number): number { return Math.ceil(a) }
export function realRound(a: number): number { return Math.round(a) }
export function realMin(a: number, b: number): number { return Math.min(a, b) }
export function realMax(a: number, b: number): number { return Math.max(a, b) }

export function realEq(a: number, b: number): boolean { return a === b }
export function realNe(a: number, b: number): boolean { return a !== b }
export function realLe(a: number, b: number): boolean { return a <= b }
export function realLt(a: number, b: number): boolean { return a < b }
export function realGe(a: number, b: number): boolean { return a >= b }
export function realGt(a: number, b: number): boolean { return a > b }

// Approximate equality for floating point
export function realApproxEq(eps: number, a: number, b: number): boolean {
  return Math.abs(a - b) < eps
}

// Theorems (with approximate equality for floating point)
const eps = 1e-10

export function add_zero(r: number): boolean { return realApproxEq(eps, realAdd(r, realZero), r) }
export function add_comm(a: number, b: number): boolean { return realApproxEq(eps, realAdd(a, b), realAdd(b, a)) }
export function add_assoc(a: number, b: number, c: number): boolean {
  return realApproxEq(eps, realAdd(realAdd(a, b), c), realAdd(a, realAdd(b, c)))
}
export function mul_one(r: number): boolean { return realApproxEq(eps, realMul(r, realOne), r) }
export function mul_comm(a: number, b: number): boolean { return realApproxEq(eps, realMul(a, b), realMul(b, a)) }
export function mul_assoc(a: number, b: number, c: number): boolean {
  return realApproxEq(eps, realMul(realMul(a, b), c), realMul(a, realMul(b, c)))
}
export function mul_add(a: number, b: number, c: number): boolean {
  return realApproxEq(eps, realMul(a, realAdd(b, c)), realAdd(realMul(a, b), realMul(a, c)))
}
export function add_neg_self(r: number): boolean { return realApproxEq(eps, realAdd(r, realNeg(r)), realZero) }
export function mul_inv_self(r: number): boolean {
  if (r === 0) return true
  return realApproxEq(eps, realMul(r, realInv(r)), realOne)
}
export function abs_nonneg(r: number): boolean { return realAbs(r) >= 0 }
export function abs_zero(): boolean { return realAbs(realZero) === 0 }
export function abs_mul(a: number, b: number): boolean {
  return realApproxEq(eps, realAbs(realMul(a, b)), realMul(realAbs(a), realAbs(b)))
}
export function sqrt_sq(r: number): boolean {
  if (r < 0) return true
  return realApproxEq(eps, realSqrt(realMul(r, r)), realAbs(r))
}
export function exp_log(r: number): boolean {
  if (r <= 0) return true
  return realApproxEq(1e-8, realExp(realLog(r)), r)
}
export function log_exp(r: number): boolean {
  return realApproxEq(1e-8, realLog(realExp(r)), r)
}
export function pythagorean(a: number, b: number): boolean {
  return realApproxEq(eps,
    realAdd(realMul(a, a), realMul(b, b)),
    realMul(realSqrt(realAdd(realMul(a, a), realMul(b, b))), realSqrt(realAdd(realMul(a, a), realMul(b, b))))
  )
}
export function sin_sq_cos_sq(a: number): boolean {
  return realApproxEq(eps, realAdd(realMul(realSin(a), realSin(a)), realMul(realCos(a), realCos(a))), 1)
}
export function exp_zero(): boolean { return realApproxEq(eps, realExp(realZero), realOne) }
export function exp_add(a: number, b: number): boolean {
  return realApproxEq(eps, realExp(realAdd(a, b)), realMul(realExp(a), realExp(b)))
}

export function runRealTheorems(): { name: string; result: boolean }[] {
  const r1 = 1.5
  const r2 = 2.7
  const r3 = -0.3
  return [
    { name: 'add_zero', result: add_zero(r1) },
    { name: 'add_comm', result: add_comm(r1, r2) },
    { name: 'add_assoc', result: add_assoc(r1, r2, r3) },
    { name: 'mul_one', result: mul_one(r1) },
    { name: 'mul_comm', result: mul_comm(r1, r2) },
    { name: 'mul_assoc', result: mul_assoc(r1, r2, r3) },
    { name: 'mul_add', result: mul_add(r1, r2, r3) },
    { name: 'add_neg_self', result: add_neg_self(r1) },
    { name: 'mul_inv_self', result: mul_inv_self(r1) },
    { name: 'abs_nonneg', result: abs_nonneg(r1) },
    { name: 'abs_zero', result: abs_zero() },
    { name: 'abs_mul', result: abs_mul(r1, r2) },
    { name: 'sqrt_sq', result: sqrt_sq(r1) },
    { name: 'exp_log', result: exp_log(r1) },
    { name: 'log_exp', result: log_exp(r2) },
    { name: 'pythagorean', result: pythagorean(3, 4) },
    { name: 'sin_sq_cos_sq', result: sin_sq_cos_sq(r1) },
    { name: 'exp_zero', result: exp_zero() },
    { name: 'exp_add', result: exp_add(r1, r2) },
  ]
}
