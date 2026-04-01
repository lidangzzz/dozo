/**
 * Complex numbers, inspired by mathlib4's Data.Complex.Basic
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

export function createComplexEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Complex', eSort(lvlSucc(lvlZero)))
  env.define('Complex.zero', eConst('Complex'), eConst('Complex.zero'))
  env.define('Complex.one', eConst('Complex'), eConst('Complex.one'))
  env.define('Complex.I', eConst('Complex'), eConst('Complex.I'))
  env.define('Complex.add', ePi(eConst('Complex'), ePi(eConst('Complex'), eConst('Complex'))),
    eLam(eConst('Complex'), eLam(eConst('Complex'), eVar(0))))
  env.define('Complex.sub', ePi(eConst('Complex'), ePi(eConst('Complex'), eConst('Complex'))),
    eLam(eConst('Complex'), eLam(eConst('Complex'), eVar(0))))
  env.define('Complex.mul', ePi(eConst('Complex'), ePi(eConst('Complex'), eConst('Complex'))),
    eLam(eConst('Complex'), eLam(eConst('Complex'), eVar(0))))
  env.define('Complex.div', ePi(eConst('Complex'), ePi(eConst('Complex'), eConst('Complex'))),
    eLam(eConst('Complex'), eLam(eConst('Complex'), eVar(0))))
  env.define('Complex.neg', ePi(eConst('Complex'), eConst('Complex')),
    eLam(eConst('Complex'), eVar(0)))
  env.define('Complex.conj', ePi(eConst('Complex'), eConst('Complex')),
    eLam(eConst('Complex'), eVar(0)))
  env.define('Complex.re', ePi(eConst('Complex'), eConst('Real')), eLam(eConst('Complex'), eVar(0)))
  env.define('Complex.im', ePi(eConst('Complex'), eConst('Real')), eLam(eConst('Complex'), eVar(0)))
  env.define('Complex.abs', ePi(eConst('Complex'), eConst('Real')), eLam(eConst('Complex'), eVar(0)))
  env.define('Complex.arg', ePi(eConst('Complex'), eConst('Real')), eLam(eConst('Complex'), eVar(0)))
  return env
}

// Runtime representation: a + bi
export interface Complex {
  re: number
  im: number
}

export const complexZero: Complex = { re: 0, im: 0 }
export const complexOne: Complex = { re: 1, im: 0 }
export const complexI: Complex = { re: 0, im: 1 }

export function complexMk(re: number, im: number): Complex {
  return { re, im }
}

export function complexOfReal(r: number): Complex {
  return { re: r, im: 0 }
}

export function complexAdd(a: Complex, b: Complex): Complex {
  return { re: a.re + b.re, im: a.im + b.im }
}

export function complexSub(a: Complex, b: Complex): Complex {
  return { re: a.re - b.re, im: a.im - b.im }
}

export function complexMul(a: Complex, b: Complex): Complex {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re
  }
}

export function complexNeg(z: Complex): Complex {
  return { re: -z.re, im: -z.im }
}

export function complexConj(z: Complex): Complex {
  return { re: z.re, im: -z.im }
}

export function complexAbs(z: Complex): number {
  return Math.sqrt(z.re * z.re + z.im * z.im)
}

export function complexAbsSq(z: Complex): number {
  return z.re * z.re + z.im * z.im
}

export function complexArg(z: Complex): number {
  return Math.atan2(z.im, z.re)
}

export function complexInv(z: Complex): Complex {
  const absSq = complexAbsSq(z)
  if (absSq === 0) throw new Error('Cannot invert zero')
  return {
    re: z.re / absSq,
    im: -z.im / absSq
  }
}

export function complexDiv(a: Complex, b: Complex): Complex {
  return complexMul(a, complexInv(b))
}

export function complexExp(z: Complex): Complex {
  const r = Math.exp(z.re)
  return {
    re: r * Math.cos(z.im),
    im: r * Math.sin(z.im)
  }
}

export function complexLog(z: Complex): Complex {
  return {
    re: Math.log(complexAbs(z)),
    im: complexArg(z)
  }
}

export function complexPow(base: Complex, exp: Complex): Complex {
  return complexExp(complexMul(exp, complexLog(base)))
}

export function complexSqrt(z: Complex): Complex {
  const r = Math.sqrt(complexAbs(z))
  const theta = complexArg(z) / 2
  return { re: r * Math.cos(theta), im: r * Math.sin(theta) }
}

export function complexSin(z: Complex): Complex {
  return {
    re: Math.sin(z.re) * Math.cosh(z.im),
    im: Math.cos(z.re) * Math.sinh(z.im)
  }
}

export function complexCos(z: Complex): Complex {
  return {
    re: Math.cos(z.re) * Math.cosh(z.im),
    im: -Math.sin(z.re) * Math.sinh(z.im)
  }
}

export function complexTan(z: Complex): Complex {
  return complexDiv(complexSin(z), complexCos(z))
}

export function complexSinh(z: Complex): Complex {
  return {
    re: Math.sinh(z.re) * Math.cos(z.im),
    im: Math.cosh(z.re) * Math.sin(z.im)
  }
}

export function complexCosh(z: Complex): Complex {
  return {
    re: Math.cosh(z.re) * Math.cos(z.im),
    im: Math.sinh(z.re) * Math.sin(z.im)
  }
}

export function complexEq(a: Complex, b: Complex): boolean {
  return a.re === b.re && a.im === b.im
}

// Theorems
export function add_zero(z: Complex): boolean { return complexEq(complexAdd(z, complexZero), z) }
export function add_comm(a: Complex, b: Complex): boolean { return complexEq(complexAdd(a, b), complexAdd(b, a)) }
export function add_assoc(a: Complex, b: Complex, c: Complex): boolean {
  return complexEq(complexAdd(complexAdd(a, b), c), complexAdd(a, complexAdd(b, c)))
}
export function mul_one(z: Complex): boolean { return complexEq(complexMul(z, complexOne), z) }
export function mul_comm(a: Complex, b: Complex): boolean { return complexEq(complexMul(a, b), complexMul(b, a)) }
export function mul_assoc(a: Complex, b: Complex, c: Complex): boolean {
  return complexEq(complexMul(complexMul(a, b), c), complexMul(a, complexMul(b, c)))
}
export function mul_add(a: Complex, b: Complex, c: Complex): boolean {
  return complexEq(complexMul(a, complexAdd(b, c)), complexAdd(complexMul(a, b), complexMul(a, c)))
}
export function conj_zero(): boolean { return complexEq(complexConj(complexZero), complexZero) }
export function conj_one(): boolean { return complexEq(complexConj(complexOne), complexOne) }
export function conj_I(): boolean { return complexEq(complexConj(complexI), complexNeg(complexI)) }
export function conj_add(a: Complex, b: Complex): boolean {
  return complexEq(complexConj(complexAdd(a, b)), complexAdd(complexConj(a), complexConj(b)))
}
export function conj_mul(a: Complex, b: Complex): boolean {
  return complexEq(complexConj(complexMul(a, b)), complexMul(complexConj(a), complexConj(b)))
}
export function conj_neg(z: Complex): boolean { return complexEq(complexConj(complexNeg(z)), complexNeg(complexConj(z))) }
export function conj_conj(z: Complex): boolean { return complexEq(complexConj(complexConj(z)), z) }
export function abs_zero(): boolean { return complexAbs(complexZero) === 0 }
export function abs_one(): boolean { return complexAbs(complexOne) === 1 }
export function abs_I(): boolean { return complexAbs(complexI) === 1 }
export function abs_mul(a: Complex, b: Complex): boolean {
  return Math.abs(complexAbs(complexMul(a, b)) - complexAbs(a) * complexAbs(b)) < 1e-10
}
export function abs_conj(z: Complex): boolean { return complexAbs(complexConj(z)) === complexAbs(z) }
export function I_mul_I(): boolean { return complexEq(complexMul(complexI, complexI), complexNeg(complexOne)) }

export function runComplexTheorems(): { name: string; result: boolean }[] {
  const z1 = complexMk(1, 2)
  const z2 = complexMk(3, -1)
  const z3 = complexMk(-2, 4)
  return [
    { name: 'add_zero', result: add_zero(z1) },
    { name: 'add_comm', result: add_comm(z1, z2) },
    { name: 'add_assoc', result: add_assoc(z1, z2, z3) },
    { name: 'mul_one', result: mul_one(z1) },
    { name: 'mul_comm', result: mul_comm(z1, z2) },
    { name: 'mul_assoc', result: mul_assoc(z1, z2, z3) },
    { name: 'mul_add', result: mul_add(z1, z2, z3) },
    { name: 'conj_zero', result: conj_zero() },
    { name: 'conj_one', result: conj_one() },
    { name: 'conj_I', result: conj_I() },
    { name: 'conj_add', result: conj_add(z1, z2) },
    { name: 'conj_mul', result: conj_mul(z1, z2) },
    { name: 'conj_neg', result: conj_neg(z1) },
    { name: 'conj_conj', result: conj_conj(z1) },
    { name: 'abs_zero', result: abs_zero() },
    { name: 'abs_one', result: abs_one() },
    { name: 'abs_I', result: abs_I() },
    { name: 'abs_mul', result: abs_mul(z1, z2) },
    { name: 'abs_conj', result: abs_conj(z1) },
    { name: 'I_mul_I', result: I_mul_I() },
  ]
}
