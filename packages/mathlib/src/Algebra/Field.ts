/**
 * Field Theory: fields, field extensions, Galois theory basics
 * Inspired by mathlib4's Algebra.Field.*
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

export function createFieldEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Field', eSort(lvlSucc(lvlZero)))
  env.axiom('FieldExtension', eSort(lvlSucc(lvlZero)))
  return env
}

// Field structure (extends ring with multiplicative inverse)
export interface Field<T> {
  zero: T
  one: T
  add: (a: T, b: T) => T
  mul: (a: T, b: T) => T
  neg: (a: T) => T
  inv: (a: T) => T | null
  eq: (a: T, b: T) => boolean
}

// Rational field (Q)
export const rationalField: Field<{ num: bigint; den: bigint }> = {
  zero: { num: 0n, den: 1n },
  one: { num: 1n, den: 1n },
  add: (a, b) => {
    const num = a.num * b.den + b.num * a.den
    const den = a.den * b.den
    const g = gcd(num < 0n ? -num : num, den)
    return { num: num / g, den: den / g }
  },
  mul: (a, b) => {
    const num = a.num * b.num
    const den = a.den * b.den
    const g = gcd(num < 0n ? -num : num, den)
    return { num: num / g, den: den / g }
  },
  neg: (a) => ({ num: -a.num, den: a.den }),
  inv: (a) => {
    if (a.num === 0n) return null
    return a.num < 0n
      ? { num: -a.den, den: -a.num }
      : { num: a.den, den: a.num }
  },
  eq: (a, b) => a.num * b.den === b.num * a.den,
}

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

// Real field (R) - floating point approximation
export const realField: Field<number> = {
  zero: 0,
  one: 1,
  add: (a, b) => a + b,
  mul: (a, b) => a * b,
  neg: (a) => -a,
  inv: (a) => a === 0 ? null : 1 / a,
  eq: (a, b) => a === b,
}

// Complex field (C)
export const complexField: Field<{ re: number; im: number }> = {
  zero: { re: 0, im: 0 },
  one: { re: 1, im: 0 },
  add: (a, b) => ({ re: a.re + b.re, im: a.im + b.im }),
  mul: (a, b) => ({
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re,
  }),
  neg: (a) => ({ re: -a.re, im: -a.im }),
  inv: (a) => {
    const absSq = a.re * a.re + a.im * a.im
    if (absSq === 0) return null
    return { re: a.re / absSq, im: -a.im / absSq }
  },
  eq: (a, b) => a.re === b.re && a.im === b.im,
}

// Finite field Z/pZ for prime p
export function finiteField(p: number): Field<number> {
  return {
    zero: 0,
    one: 1,
    add: (a, b) => ((a % p) + (b % p)) % p,
    mul: (a, b) => ((a % p) * (b % p)) % p,
    neg: (a) => ((-a) % p + p) % p,
    inv: (a) => {
      if (a % p === 0) return null
      // Extended Euclidean algorithm
      let oldR = a % p, r = p
      let oldS = 1, s = 0
      while (r !== 0) {
        const q = Math.floor(oldR / r)
        const tempR = r
        r = oldR - q * r
        oldR = tempR
        const tempS = s
        s = oldS - q * s
        oldS = tempS
      }
      return ((oldS % p) + p) % p
    },
    eq: (a, b) => ((a % p) + p) % p === ((b % p) + p) % p,
  }
}

// Field properties
export function fieldMulInv<T>(f: Field<T>, a: T): boolean {
  if (f.eq(a, f.zero)) return true
  const inv = f.inv(a)
  return inv !== null && f.eq(f.mul(a, inv), f.one)
}

export function fieldNoZeroDivisors<T>(f: Field<T>, a: T, b: T): boolean {
  if (f.eq(a, f.zero) || f.eq(b, f.zero)) return true
  return !f.eq(f.mul(a, b), f.zero)
}

export function fieldMulComm<T>(f: Field<T>, a: T, b: T): boolean {
  return f.eq(f.mul(a, b), f.mul(b, a))
}

export function fieldDistrib<T>(f: Field<T>, a: T, b: T, c: T): boolean {
  const lhs = f.mul(a, f.add(b, c))
  const rhs = f.add(f.mul(a, b), f.mul(a, c))
  return f.eq(lhs, rhs)
}

// Polynomial root finding (for small degree)
export function quadraticRoots(a: number, b: number, c: number): { re: number; im: number }[] {
  const disc = b * b - 4 * a * c
  if (disc >= 0) {
    const sqrtDisc = Math.sqrt(disc)
    return [
      { re: (-b + sqrtDisc) / (2 * a), im: 0 },
      { re: (-b - sqrtDisc) / (2 * a), im: 0 },
    ]
  } else {
    const sqrtDisc = Math.sqrt(-disc)
    return [
      { re: -b / (2 * a), im: sqrtDisc / (2 * a) },
      { re: -b / (2 * a), im: -sqrtDisc / (2 * a) },
    ]
  }
}

// Field extension degree (simplified)
export function extensionDegree(baseSize: number, extSize: number): number {
  return Math.log(extSize) / Math.log(baseSize)
}

// Theorems
export function runFieldTheorems(): { name: string; result: boolean }[] {
  const rf = realField
  const cf = complexField
  const f7 = finiteField(7)

  return [
    { name: 'fieldMulInv_real', result: fieldMulInv(rf, 2) },
    { name: 'fieldNoZeroDivisors_real', result: fieldNoZeroDivisors(rf, 2, 3) },
    { name: 'fieldMulComm_real', result: fieldMulComm(rf, 2, 3) },
    { name: 'fieldDistrib_real', result: fieldDistrib(rf, 2, 3, 4) },
    { name: 'fieldMulInv_complex', result: fieldMulInv(cf, { re: 1, im: 1 }) },
    { name: 'fieldMulComm_complex', result: fieldMulComm(cf, { re: 1, im: 2 }, { re: 3, im: 4 }) },
    { name: 'fieldMulInv_f7', result: fieldMulInv(f7, 3) },
    { name: 'fieldNoZeroDivisors_f7', result: fieldNoZeroDivisors(f7, 2, 3) },
    { name: 'fieldDistrib_f7', result: fieldDistrib(f7, 2, 3, 4) },
    { name: 'quadraticRoots_real', result: quadraticRoots(1, -3, 2).every(r => r.im === 0 && Math.abs(r.re - 2) < 0.01 || Math.abs(r.re - 1) < 0.01) },
    { name: 'quadraticRoots_complex', result: quadraticRoots(1, 0, 1).every(r => r.im !== 0) },
  ]
}
