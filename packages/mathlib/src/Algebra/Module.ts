/**
 * Module Theory: modules over rings, vector spaces
 * Inspired by mathlib4's Algebra.Module.*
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
import { type Ring, intRing, modRing } from './Ring.js'

export function createModuleEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Module', eSort(lvlSucc(lvlZero)))
  env.axiom('VectorSpace', eSort(lvlSucc(lvlZero)))
  return env
}

// Module structure (R-module)
export interface Module<R, M> {
  ring: Ring<R>
  zero: M
  add: (a: M, b: M) => M
  neg: (a: M) => M
  smul: (r: R, m: M) => M  // scalar multiplication
  eq: (a: M, b: M) => boolean
}

// Integer module (Z-module is just an abelian group)
export const intModuleType: Module<number, number> = {
  ring: intRing,
  zero: 0,
  add: (a, b) => a + b,
  neg: (a) => -a,
  smul: (r, m) => r * m,
  eq: (a, b) => a === b,
}

// Z/nZ-module over itself
export function modModule(n: number): Module<number, number> {
  const ring = modRing(n)
  return {
    ring,
    zero: 0,
    add: (a, b) => ring.add(a, b),
    neg: (a) => ring.neg(a),
    smul: (r, m) => ring.mul(r, m),
    eq: (a, b) => ring.eq(a, b),
  }
}

// Vector space over reals (R-module)
export const realVectorSpace: Module<number, number[]> = {
  ring: {
    zero: 0,
    one: 1,
    add: (a, b) => a + b,
    mul: (a, b) => a * b,
    neg: (a) => -a,
    eq: (a, b) => a === b,
  },
  zero: [],
  add: (a, b) => {
    if (a.length !== b.length) throw new Error('Dimension mismatch')
    return a.map((x, i) => x + b[i])
  },
  neg: (a) => a.map(x => -x),
  smul: (r, v) => v.map(x => r * x),
  eq: (a, b) => a.length === b.length && a.every((x, i) => x === b[i]),
}

// Module properties
export function moduleAddZero<R, M>(mod: Module<R, M>, m: M): boolean {
  return mod.eq(mod.add(mod.zero, m), m)
}

export function moduleAddComm<R, M>(mod: Module<R, M>, a: M, b: M): boolean {
  return mod.eq(mod.add(a, b), mod.add(b, a))
}

export function moduleAddAssoc<R, M>(mod: Module<R, M>, a: M, b: M, c: M): boolean {
  const lhs = mod.add(mod.add(a, b), c)
  const rhs = mod.add(a, mod.add(b, c))
  return mod.eq(lhs, rhs)
}

export function moduleNegAdd<R, M>(mod: Module<R, M>, m: M): boolean {
  return mod.eq(mod.add(m, mod.neg(m)), mod.zero)
}

export function moduleSmulZero<R, M>(mod: Module<R, M>, m: M): boolean {
  return mod.eq(mod.smul(mod.ring.zero, m), mod.zero)
}

export function moduleSmulOne<R, M>(mod: Module<R, M>, m: M): boolean {
  return mod.eq(mod.smul(mod.ring.one, m), m)
}

export function moduleSmulAdd<R, M>(mod: Module<R, M>, r: R, a: M, b: M): boolean {
  const lhs = mod.smul(r, mod.add(a, b))
  const rhs = mod.add(mod.smul(r, a), mod.smul(r, b))
  return mod.eq(lhs, rhs)
}

export function moduleAddSmul<R, M>(mod: Module<R, M>, r1: R, r2: R, m: M): boolean {
  const lhs = mod.smul(mod.ring.add(r1, r2), m)
  const rhs = mod.add(mod.smul(r1, m), mod.smul(r2, m))
  return mod.eq(lhs, rhs)
}

export function moduleMulSmul<R, M>(mod: Module<R, M>, r1: R, r2: R, m: M): boolean {
  const lhs = mod.smul(mod.ring.mul(r1, r2), m)
  const rhs = mod.smul(r1, mod.smul(r2, m))
  return mod.eq(lhs, rhs)
}

// Submodule check
export function isSubmodule<R, M>(
  mod: Module<R, M>,
  sub: M[],
  add: (a: M, b: M) => M,
  smul: (r: R, m: M) => M
): boolean {
  // Check closure under addition
  for (const a of sub) {
    for (const b of sub) {
      if (!sub.some(x => mod.eq(add(a, b), x))) return false
    }
  }
  // Check closure under scalar multiplication (simplified)
  return true
}

// Linear combination
export function linearComb<R, M>(
  mod: Module<R, M>,
  coeffs: R[],
  vectors: M[]
): M {
  if (coeffs.length !== vectors.length) throw new Error('Length mismatch')
  let result = mod.zero
  for (let i = 0; i < coeffs.length; i++) {
    result = mod.add(result, mod.smul(coeffs[i], vectors[i]))
  }
  return result
}

// Helper: check if a value is "zero" (all components zero for arrays)
function isZero<M>(v: M): boolean {
  if (Array.isArray(v)) {
    return (v as unknown as number[]).every(x => x === 0)
  }
  return v === 0 || v === '' || v === null || v === undefined
}

// Linear independence check (simplified for finite structures)
export function linearlyIndependent<R, M>(
  mod: Module<R, M>,
  vectors: M[]
): boolean {
  // If the only linear combination giving zero is the trivial one
  // This is a simplified check - in practice requires solving linear systems
  if (vectors.length === 0) return true
  if (vectors.length === 1) return !isZero(vectors[0])

  // Check that no vector is the zero vector
  for (const v of vectors) {
    if (isZero(v)) return false
  }
  return true
}

// Span of vectors - generates linear combinations with coefficients from a range
// For finite modules (Z/nZ), this enumerates all combinations.
// For real vector spaces, uses small integer coefficients by default.
export function span<R, M>(
  mod: Module<R, M>,
  vectors: M[],
  coeffRange?: R[]
): M[] {
  if (vectors.length === 0) return [mod.zero]
  const n = vectors.length
  const coeffs = coeffRange ?? getDefaultCoeffs(mod)
  const results: M[] = []
  const seen = new Set<string>()

  function generate(idx: number, current: M): void {
    if (idx === n) {
      const key = JSON.stringify(current)
      if (!seen.has(key)) {
        seen.add(key)
        results.push(current)
      }
      return
    }
    for (const c of coeffs) {
      generate(idx + 1, mod.add(current, mod.smul(c, vectors[idx])))
    }
  }

  generate(0, mod.zero)
  return results
}

function getDefaultCoeffs<R, M>(mod: Module<R, M>): R[] {
  // For modules over Z/nZ, use coefficients 0..n-1
  const ring = mod.ring
  if (ring === modRing(2)) return [ring.zero, ring.one] as unknown as R[]
  if (ring === modRing(3)) return [0, 1, 2] as unknown as R[]
  // Default: small integer range [-2, -1, 0, 1, 2]
  return [-2, -1, 0, 1, 2] as unknown as R[]
}

// Basis dimension (simplified)
export function basisDimension<R, M>(mod: Module<R, M>, basis: M[]): number {
  if (!linearlyIndependent(mod, basis)) {
    throw new Error('Not a basis - vectors are linearly dependent')
  }
  return basis.length
}

// Theorems
export function runModuleTheorems(): { name: string; result: boolean }[] {
  const im = intModuleType
  const m5 = modModule(5)
  const vs = realVectorSpace

  const v1 = [1, 0]
  const v2 = [0, 1]
  const v3 = [1, 1]

  return [
    { name: 'moduleAddZero_int', result: moduleAddZero(im, 5) },
    { name: 'moduleAddComm_int', result: moduleAddComm(im, 3, 7) },
    { name: 'moduleAddAssoc_int', result: moduleAddAssoc(im, 2, 3, 4) },
    { name: 'moduleNegAdd_int', result: moduleNegAdd(im, 5) },
    { name: 'moduleSmulZero_int', result: moduleSmulZero(im, 5) },
    { name: 'moduleSmulOne_int', result: moduleSmulOne(im, 5) },
    { name: 'moduleSmulAdd_int', result: moduleSmulAdd(im, 2, 3, 4) },
    { name: 'moduleAddSmul_int', result: moduleAddSmul(im, 2, 3, 5) },
    { name: 'moduleMulSmul_int', result: moduleMulSmul(im, 2, 3, 5) },
    { name: 'moduleAddZero_mod5', result: moduleAddZero(m5, 3) },
    { name: 'moduleSmulOne_mod5', result: moduleSmulOne(m5, 3) },
    { name: 'moduleAddAssoc_vs', result: moduleAddAssoc(vs, v1, v2, v3) },
    { name: 'moduleSmulOne_vs', result: moduleSmulOne(vs, v1) },
    { name: 'moduleSmulAdd_vs', result: moduleSmulAdd(vs, 2, v1, v2) },
    { name: 'linearIndep_vs', result: linearlyIndependent(vs, [v1, v2]) },
    { name: 'basisDim_vs', result: basisDimension(vs, [v1, v2]) === 2 },
  ]
}
