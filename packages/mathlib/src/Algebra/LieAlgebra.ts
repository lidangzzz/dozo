/**
 * Lie Algebras: Lie brackets, Lie groups, exponential maps
 * Inspired by mathlib4's Algebra.LieAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createLieAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LieAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('LieBracket', eSort(lvlSucc(lvlZero)))
  env.axiom('LieGroup', eSort(lvlSucc(lvlZero)))
  return env
}

// Lie algebra structure
export interface LieAlgebra<T> {
  zero: T
  add: (x: T, y: T) => T
  neg: (x: T) => T
  bracket: (x: T, y: T) => T
  scale: (a: number, x: T) => T
  eq: (a: T, b: T) => boolean
}

// Matrix multiplication helper
function matMul(A: number[][], B: number[][]): number[][] {
  const n = A.length
  const result: number[][] = Array(n).fill(null).map(() => Array(n).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        result[i][j] += A[i][k] * B[k][j]
      }
    }
  }
  return result
}

// Matrix subtraction helper
function matSub(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((x, j) => x - B[i][j]))
}

// Matrix Lie algebra (n x n matrices with commutator bracket)
export function matrixLieAlgebra(n: number): LieAlgebra<number[][]> {
  const zero = Array(n).fill(null).map(() => Array(n).fill(0))
  return {
    zero,
    add: (A, B) => A.map((row, i) => row.map((x, j) => x + B[i][j])),
    neg: (A) => A.map(row => row.map(x => -x)),
    bracket: (A, B) => matSub(matMul(A, B), matMul(B, A)), // [A, B] = AB - BA
    scale: (c, A) => A.map(row => row.map(x => c * x)),
    eq: (A, B) => A.every((row, i) => row.every((x, j) => Math.abs(x - B[i][j]) < 1e-10)),
  }
}

// R^3 cross product as Lie bracket (so(3) Lie algebra)
export const r3CrossProduct: LieAlgebra<number[]> = {
  zero: [0, 0, 0],
  add: (u, v) => [u[0]+v[0], u[1]+v[1], u[2]+v[2]],
  neg: (v) => [-v[0], -v[1], -v[2]],
  bracket: (u, v) => [
    u[1]*v[2] - u[2]*v[1],
    u[2]*v[0] - u[0]*v[2],
    u[0]*v[1] - u[1]*v[0],
  ],
  scale: (c, v) => [c*v[0], c*v[1], c*v[2]],
  eq: (u, v) => Math.abs(u[0]-v[0]) < 1e-10 && Math.abs(u[1]-v[1]) < 1e-10 && Math.abs(u[2]-v[2]) < 1e-10,
}

// Lie algebra axioms

// Anticommutativity: [x, x] = 0
export function lieAnticommutativity<T>(alg: LieAlgebra<T>, x: T): boolean {
  return alg.eq(alg.bracket(x, x), alg.zero)
}

// Alternating: [x, y] = -[y, x]
export function lieAlternating<T>(alg: LieAlgebra<T>, x: T, y: T): boolean {
  return alg.eq(alg.bracket(x, y), alg.neg(alg.bracket(y, x)))
}

// Jacobi identity: [x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0
export function lieJacobi<T>(alg: LieAlgebra<T>, x: T, y: T, z: T): boolean {
  const t1 = alg.bracket(x, alg.bracket(y, z))
  const t2 = alg.bracket(y, alg.bracket(z, x))
  const t3 = alg.bracket(z, alg.bracket(x, y))
  const sum = alg.add(alg.add(t1, t2), t3)
  return alg.eq(sum, alg.zero)
}

// Bilinearity: [ax, y] = a[x, y]
export function lieBilinearity<T>(alg: LieAlgebra<T>, a: number, x: T, y: T): boolean {
  const lhs = alg.bracket(alg.scale(a, x), y)
  const rhs = alg.scale(a, alg.bracket(x, y))
  return alg.eq(lhs, rhs)
}

// Theorems
export function runLieAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Matrix Lie algebra tests
  const gl2 = matrixLieAlgebra(2)
  const A = [[1, 2], [3, 4]]
  const B = [[0, 1], [1, 0]]
  const C = [[1, 0], [0, -1]]

  // [A, A] = 0 (anticommutativity)
  results.push({ name: 'mat_anticomm', result: lieAnticommutativity(gl2, A) })

  // [A, B] = -[B, A] (alternating)
  results.push({ name: 'mat_alternating', result: lieAlternating(gl2, A, B) })

  // Jacobi identity
  results.push({ name: 'mat_jacobi', result: lieJacobi(gl2, A, B, C) })

  // Bilinearity
  results.push({ name: 'mat_bilinear', result: lieBilinearity(gl2, 2, A, B) })

  // R^3 cross product tests
  const r3 = r3CrossProduct
  const u = [1, 0, 0]
  const v = [0, 1, 0]
  const w = [0, 0, 1]

  // i × j = k
  results.push({ name: 'r3_cross_ij', result: r3.eq(r3.bracket(u, v), w) })

  // j × k = i
  results.push({ name: 'r3_cross_jk', result: r3.eq(r3.bracket(v, w), u) })

  // k × i = j
  results.push({ name: 'r3_cross_ki', result: r3.eq(r3.bracket(w, u), v) })

  // Anticommutativity
  results.push({ name: 'r3_anticomm', result: lieAnticommutativity(r3, u) })

  // Jacobi identity
  results.push({ name: 'r3_jacobi', result: lieJacobi(r3, u, v, w) })

  return results
}
