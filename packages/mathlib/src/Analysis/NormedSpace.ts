/**
 * Normed Spaces: Banach spaces, norms, inner products
 * Inspired by mathlib4's Analysis.Normed.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createNormedSpaceEnv(): Environment {
  const env = Environment.empty()
  env.axiom('NormedSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('BanachSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('InnerProductSpace', eSort(lvlSucc(lvlZero)))
  return env
}

// Normed space structure
export interface NormedSpace<T> {
  zero: T
  add: (x: T, y: T) => T
  scale: (a: number, x: T) => T
  norm: (x: T) => number
  eq: (x: T, y: T) => boolean
}

// L1 norm space
export const l1Space: NormedSpace<number[]> = {
  zero: [],
  add: (u, v) => {
    const len = Math.max(u.length, v.length)
    return Array.from({ length: len }, (_, i) => (u[i] || 0) + (v[i] || 0))
  },
  scale: (a, v) => v.map(x => a * x),
  norm: (v) => v.reduce((sum, x) => sum + Math.abs(x), 0),
  eq: (u, v) => u.length === v.length && u.every((x, i) => x === v[i]),
}

// L2 norm space (Euclidean)
export const l2Space: NormedSpace<number[]> = {
  zero: [],
  add: (u, v) => {
    const len = Math.max(u.length, v.length)
    return Array.from({ length: len }, (_, i) => (u[i] || 0) + (v[i] || 0))
  },
  scale: (a, v) => v.map(x => a * x),
  norm: (v) => Math.sqrt(v.reduce((sum, x) => sum + x * x, 0)),
  eq: (u, v) => u.length === v.length && u.every((x, i) => x === v[i]),
}

// Infinity norm space
export const linfSpace: NormedSpace<number[]> = {
  zero: [],
  add: (u, v) => {
    const len = Math.max(u.length, v.length)
    return Array.from({ length: len }, (_, i) => (u[i] || 0) + (v[i] || 0))
  },
  scale: (a, v) => v.map(x => a * x),
  norm: (v) => v.length === 0 ? 0 : Math.max(...v.map(Math.abs)),
  eq: (u, v) => u.length === v.length && u.every((x, i) => x === v[i]),
}

// Lp norm (general)
export function lpNorm(p: number, v: number[]): number {
  if (p === Infinity) return linfSpace.norm(v)
  return Math.pow(v.reduce((sum, x) => sum + Math.pow(Math.abs(x), p), 0), 1 / p)
}

// Inner product
export function innerProduct(u: number[], v: number[]): number {
  const len = Math.max(u.length, v.length)
  let sum = 0
  for (let i = 0; i < len; i++) {
    sum += (u[i] || 0) * (v[i] || 0)
  }
  return sum
}

// Norm axioms

// Non-negativity: ||x|| >= 0
export function normNonNeg<T>(space: NormedSpace<T>, x: T): boolean {
  return space.norm(x) >= -1e-10
}

// Definiteness: ||x|| = 0 iff x = 0
export function normDefiniteness<T>(space: NormedSpace<T>, x: T): boolean {
  if (space.eq(x, space.zero)) {
    return Math.abs(space.norm(x)) < 1e-10
  }
  return space.norm(x) > 1e-10
}

// Homogeneity: ||ax|| = |a| * ||x||
export function normHomogeneity<T>(space: NormedSpace<T>, a: number, x: T): boolean {
  const expected = Math.abs(a) * space.norm(x)
  return Math.abs(space.norm(space.scale(a, x)) - expected) < 1e-10 * Math.max(expected, 1)
}

// Triangle inequality: ||x + y|| <= ||x|| + ||y||
export function triangleInequality<T>(space: NormedSpace<T>, x: T, y: T): boolean {
  return space.norm(space.add(x, y)) <= space.norm(x) + space.norm(y) + 1e-10
}

// Cauchy-Schwarz inequality: |<u,v>| <= ||u|| * ||v||
export function cauchySchwarz(u: number[], v: number[]): boolean {
  return Math.abs(innerProduct(u, v)) <= l2Space.norm(u) * l2Space.norm(v) + 1e-10
}

// Theorems
export function runNormedSpaceTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const v1 = [3, 4]
  const v2 = [1, 2, 3]
  const v3 = [1, 0]

  // L1 norm
  results.push({ name: 'l1_nonneg', result: normNonNeg(l1Space, v2) })
  results.push({ name: 'l1_triangle', result: triangleInequality(l1Space, [1, 2], [3, 4]) })
  results.push({ name: 'l1_homogeneity', result: normHomogeneity(l1Space, 2, v2) })

  // L2 norm
  results.push({ name: 'l2_correct', result: Math.abs(l2Space.norm(v1) - 5) < 1e-10 })
  results.push({ name: 'l2_nonneg', result: normNonNeg(l2Space, v2) })
  results.push({ name: 'l2_triangle', result: triangleInequality(l2Space, v3, [0, 1]) })
  results.push({ name: 'l2_homogeneity', result: normHomogeneity(l2Space, 3, v3) })

  // Infinity norm
  results.push({ name: 'inf_correct', result: Math.abs(linfSpace.norm([1, -3, 2]) - 3) < 1e-10 })
  results.push({ name: 'inf_triangle', result: triangleInequality(linfSpace, [1, 2], [3, 1]) })

  // Cauchy-Schwarz
  results.push({ name: 'cauchy_schwarz', result: cauchySchwarz([1, 2, 3], [4, 5, 6]) })

  // Norm equivalence (for R^n): ||x||_inf <= ||x||_2 <= ||x||_1
  results.push({
    name: 'norm_equivalence',
    result: linfSpace.norm(v2) <= l2Space.norm(v2) + 1e-10 &&
            l2Space.norm(v2) <= l1Space.norm(v2) + 1e-10
  })

  return results
}
