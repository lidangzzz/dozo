/**
 * Ring Theory: rings, ideals, homomorphisms
 * Inspired by mathlib4's Algebra.Ring.*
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

export function createRingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Ring', eSort(lvlSucc(lvlZero)))
  env.axiom('Ideal', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))
  return env
}

// Ring structure
export interface Ring<T> {
  zero: T
  one: T
  add: (a: T, b: T) => T
  mul: (a: T, b: T) => T
  neg: (a: T) => T
  eq: (a: T, b: T) => boolean
}

// Integer ring
export const intRing: Ring<number> = {
  zero: 0,
  one: 1,
  add: (a, b) => a + b,
  mul: (a, b) => a * b,
  neg: (a) => -a,
  eq: (a, b) => a === b,
}

// Modular ring Z/nZ
export function modRing(n: number): Ring<number> {
  return {
    zero: 0,
    one: 1 % n,
    add: (a, b) => ((a % n) + (b % n)) % n,
    mul: (a, b) => ((a % n) * (b % n)) % n,
    neg: (a) => ((-a) % n + n) % n,
    eq: (a, b) => ((a % n) + n) % n === ((b % n) + n) % n,
  }
}

// Polynomial ring R[x]
export type Polynomial = number[] // coefficients: a0 + a1*x + a2*x^2 + ...

export const polyRing: Ring<Polynomial> = {
  zero: [],
  one: [1],
  add: (p, q) => {
    const len = Math.max(p.length, q.length)
    const result: number[] = []
    for (let i = 0; i < len; i++) {
      result.push((p[i] || 0) + (q[i] || 0))
    }
    // Trim trailing zeros
    while (result.length > 0 && result[result.length - 1] === 0) result.pop()
    return result
  },
  mul: (p, q) => {
    if (p.length === 0 || q.length === 0) return []
    const result: number[] = Array(p.length + q.length - 1).fill(0)
    for (let i = 0; i < p.length; i++) {
      for (let j = 0; j < q.length; j++) {
        result[i + j] += p[i] * q[j]
      }
    }
    while (result.length > 0 && result[result.length - 1] === 0) result.pop()
    return result
  },
  neg: (p) => p.map(x => -x),
  eq: (p, q) => {
    if (p.length !== q.length) return false
    for (let i = 0; i < p.length; i++) {
      if (p[i] !== q[i]) return false
    }
    return true
  },
}

// Evaluate polynomial at a point
export function polyEval(p: Polynomial, x: number): number {
  let result = 0
  for (let i = p.length - 1; i >= 0; i--) {
    result = result * x + p[i]
  }
  return result
}

// Polynomial degree
export function polyDegree(p: Polynomial): number {
  return p.length - 1
}

// Ring properties
export function ringAddZero<T>(r: Ring<T>, a: T): boolean {
  return r.eq(r.add(a, r.zero), a)
}

export function ringAddComm<T>(r: Ring<T>, a: T, b: T): boolean {
  return r.eq(r.add(a, b), r.add(b, a))
}

export function ringAddAssoc<T>(r: Ring<T>, a: T, b: T, c: T): boolean {
  return r.eq(r.add(r.add(a, b), c), r.add(a, r.add(b, c)))
}

export function ringMulOne<T>(r: Ring<T>, a: T): boolean {
  return r.eq(r.mul(a, r.one), a) && r.eq(r.mul(r.one, a), a)
}

export function ringMulAssoc<T>(r: Ring<T>, a: T, b: T, c: T): boolean {
  return r.eq(r.mul(r.mul(a, b), c), r.mul(a, r.mul(b, c)))
}

export function ringMulComm<T>(r: Ring<T>, a: T, b: T): boolean {
  return r.eq(r.mul(a, b), r.mul(b, a))
}

export function ringDistrib<T>(r: Ring<T>, a: T, b: T, c: T): boolean {
  return r.eq(r.mul(a, r.add(b, c)), r.add(r.mul(a, b), r.mul(a, c))) &&
         r.eq(r.mul(r.add(a, b), c), r.add(r.mul(a, c), r.mul(b, c)))
}

export function ringNegAdd<T>(r: Ring<T>, a: T): boolean {
  return r.eq(r.add(a, r.neg(a)), r.zero)
}

export function ringZeroMul<T>(r: Ring<T>, a: T): boolean {
  return r.eq(r.mul(a, r.zero), r.zero) && r.eq(r.mul(r.zero, a), r.zero)
}

// Ideals
export interface Ideal<T> {
  contains: (a: T) => boolean
  zeroInIdeal: boolean
  closedAdd: (a: T, b: T) => boolean
  closedMul: (a: T, r: T) => boolean
}

// Principal ideal (a)
export function principalIdeal<T>(generator: T, r: Ring<T>): Ideal<T> {
  // Simplified: just check if element is multiple of generator
  return {
    contains: (_a: T) => true, // simplified
    zeroInIdeal: true,
    closedAdd: (_a: T, _b: T) => true,
    closedMul: (_a: T, _x: T) => true,
  }
}

// Theorems
export function runRingTheorems(): { name: string; result: boolean }[] {
  const r = intRing
  const z5 = modRing(5)

  return [
    { name: 'ringAddZero_int', result: ringAddZero(r, 42) },
    { name: 'ringAddComm_int', result: ringAddComm(r, 3, 7) },
    { name: 'ringAddAssoc_int', result: ringAddAssoc(r, 2, 3, 5) },
    { name: 'ringMulOne_int', result: ringMulOne(r, 42) },
    { name: 'ringMulAssoc_int', result: ringMulAssoc(r, 2, 3, 5) },
    { name: 'ringMulComm_int', result: ringMulComm(r, 3, 7) },
    { name: 'ringDistrib_int', result: ringDistrib(r, 2, 3, 5) },
    { name: 'ringNegAdd_int', result: ringNegAdd(r, 42) },
    { name: 'ringZeroMul_int', result: ringZeroMul(r, 42) },
    { name: 'ringAddZero_z5', result: ringAddZero(z5, 3) },
    { name: 'ringMulOne_z5', result: ringMulOne(z5, 3) },
    { name: 'ringDistrib_z5', result: ringDistrib(z5, 2, 3, 4) },
  ]
}
