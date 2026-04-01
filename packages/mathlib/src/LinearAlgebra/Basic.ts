/**
 * Linear Algebra: vectors, matrices, vector spaces
 * Inspired by mathlib4's LinearAlgebra.*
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

export function createLinearAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Module', ePi(eSort(lvlSucc(lvlZero)), ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))))
  env.axiom('LinearMap', eSort(lvlSucc(lvlZero)))
  return env
}

// Vector operations (as arrays)
export type Vec = number[]

export function vecZero(n: number): Vec {
  return Array(n).fill(0)
}

export function vecOne(n: number): Vec {
  return Array(n).fill(1)
}

export function vecAdd(a: Vec, b: Vec): Vec {
  return a.map((x, i) => x + b[i])
}

export function vecSub(a: Vec, b: Vec): Vec {
  return a.map((x, i) => x - b[i])
}

export function vecScale(s: number, v: Vec): Vec {
  return v.map(x => s * x)
}

export function vecNeg(v: Vec): Vec {
  return v.map(x => -x)
}

export function vecDot(a: Vec, b: Vec): number {
  return a.reduce((sum, x, i) => sum + x * b[i], 0)
}

export function vecMagnitude(v: Vec): number {
  return Math.sqrt(vecDot(v, v))
}

export function vecNormalize(v: Vec): Vec {
  const mag = vecMagnitude(v)
  if (mag === 0) return vecZero(v.length)
  return vecScale(1 / mag, v)
}

export function vecCross(a: Vec, b: Vec): Vec {
  // Only for 3D vectors
  return [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ]
}

export function vecEq(a: Vec, b: Vec): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    if (Math.abs(a[i] - b[i]) > 1e-10) return false
  }
  return true
}

// Matrix operations (as 2D arrays)
export type Matrix = number[][]

export function matrixZero(m: number, n: number): Matrix {
  return Array(m).fill(null).map(() => Array(n).fill(0))
}

export function matrixIdentity(n: number): Matrix {
  const mat = matrixZero(n, n)
  for (let i = 0; i < n; i++) mat[i][i] = 1
  return mat
}

export function matrixGet(m: Matrix, i: number, j: number): number {
  return m[i][j]
}

export function matrixSet(m: Matrix, i: number, j: number, v: number): Matrix {
  const result = m.map(row => [...row])
  result[i][j] = v
  return result
}

export function matrixAdd(a: Matrix, b: Matrix): Matrix {
  return a.map((row, i) => row.map((x, j) => x + b[i][j]))
}

export function matrixSub(a: Matrix, b: Matrix): Matrix {
  return a.map((row, i) => row.map((x, j) => x - b[i][j]))
}

export function matrixScale(s: number, m: Matrix): Matrix {
  return m.map(row => row.map(x => s * x))
}

export function matrixMul(a: Matrix, b: Matrix): Matrix {
  const m = a.length
  const n = b[0].length
  const p = b.length
  const result = matrixZero(m, n)
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let k = 0; k < p; k++) {
        sum += a[i][k] * b[k][j]
      }
      result[i][j] = sum
    }
  }
  return result
}

export function matrixTranspose(m: Matrix): Matrix {
  const rows = m.length
  const cols = m[0].length
  const result = matrixZero(cols, rows)
  for (let i = 0; i < rows; i++) {
    for (let j = 0; j < cols; j++) {
      result[j][i] = m[i][j]
    }
  }
  return result
}

export function matrixVecMul(m: Matrix, v: Vec): Vec {
  return m.map(row => row.reduce((sum, x, j) => sum + x * v[j], 0))
}

export function matrixEq(a: Matrix, b: Matrix): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < a[i].length; j++) {
      if (Math.abs(a[i][j] - b[i][j]) > 1e-10) return false
    }
  }
  return true
}

// Determinant (recursive)
export function matrixDet(m: Matrix): number {
  const n = m.length
  if (n === 1) return m[0][0]
  if (n === 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const minor = m.slice(1).map(row => [...row.slice(0, j), ...row.slice(j + 1)])
    det += (j % 2 === 0 ? 1 : -1) * m[0][j] * matrixDet(minor)
  }
  return det
}

// Trace
export function matrixTrace(m: Matrix): number {
  let trace = 0
  for (let i = 0; i < m.length; i++) trace += m[i][i]
  return trace
}

// Gaussian elimination to find rank
export function matrixRank(m: Matrix): number {
  const rows = m.length
  const cols = m[0].length
  const mat = m.map(row => [...row])

  let rank = 0
  for (let col = 0; col < cols && rank < rows; col++) {
    // Find pivot
    let pivotRow = -1
    for (let row = rank; row < rows; row++) {
      if (Math.abs(mat[row][col]) > 1e-10) {
        pivotRow = row
        break
      }
    }
    if (pivotRow === -1) continue

    // Swap rows
    if (pivotRow !== rank) {
      [mat[rank], mat[pivotRow]] = [mat[pivotRow], mat[rank]]
    }

    // Eliminate
    for (let row = 0; row < rows; row++) {
      if (row === rank) continue
      const factor = mat[row][col] / mat[rank][col]
      for (let j = 0; j < cols; j++) {
        mat[row][j] -= factor * mat[rank][j]
      }
    }
    rank++
  }
  return rank
}

// Theorems
export function vec_add_zero(v: Vec): boolean {
  return vecEq(vecAdd(v, vecZero(v.length)), v)
}

export function vec_add_comm(a: Vec, b: Vec): boolean {
  return vecEq(vecAdd(a, b), vecAdd(b, a))
}

export function vec_add_assoc(a: Vec, b: Vec, c: Vec): boolean {
  return vecEq(vecAdd(vecAdd(a, b), c), vecAdd(a, vecAdd(b, c)))
}

export function vec_scale_distrib(s: number, a: Vec, b: Vec): boolean {
  return vecEq(vecScale(s, vecAdd(a, b)), vecAdd(vecScale(s, a), vecScale(s, b)))
}

export function vec_scale_add_distrib(s: number, t: number, v: Vec): boolean {
  return vecEq(vecScale(s + t, v), vecAdd(vecScale(s, v), vecScale(t, v)))
}

export function vec_dot_comm(a: Vec, b: Vec): boolean {
  return Math.abs(vecDot(a, b) - vecDot(b, a)) < 1e-10
}

export function vec_dot_linearity(s: number, a: Vec, b: Vec, c: Vec): boolean {
  return Math.abs(vecDot(a, vecAdd(vecScale(s, b), c)) - (s * vecDot(a, b) + vecDot(a, c))) < 1e-8
}

export function vec_cross_anticomm(a: Vec, b: Vec): boolean {
  return vecEq(vecCross(a, b), vecNeg(vecCross(b, a)))
}

export function vec_cross_self(v: Vec): boolean {
  return vecEq(vecCross(v, v), vecZero(3))
}

export function vec_dot_cross(a: Vec, b: Vec): boolean {
  const cross = vecCross(a, b)
  return Math.abs(vecDot(a, cross)) < 1e-8 && Math.abs(vecDot(b, cross)) < 1e-8
}

export function mat_add_zero(m: Matrix): boolean {
  return matrixEq(matrixAdd(m, matrixZero(m.length, m[0].length)), m)
}

export function mat_mul_identity(m: Matrix): boolean {
  const n = m.length
  return matrixEq(matrixMul(m, matrixIdentity(n)), m) && matrixEq(matrixMul(matrixIdentity(n), m), m)
}

export function mat_mul_assoc(a: Matrix, b: Matrix, c: Matrix): boolean {
  return matrixEq(matrixMul(matrixMul(a, b), c), matrixMul(a, matrixMul(b, c)))
}

export function mat_add_comm(a: Matrix, b: Matrix): boolean {
  return matrixEq(matrixAdd(a, b), matrixAdd(b, a))
}

export function mat_transpose_twice(m: Matrix): boolean {
  return matrixEq(matrixTranspose(matrixTranspose(m)), m)
}

export function mat_trace_add(a: Matrix, b: Matrix): boolean {
  return Math.abs(matrixTrace(matrixAdd(a, b)) - (matrixTrace(a) + matrixTrace(b))) < 1e-10
}

export function mat_trace_scale(s: number, m: Matrix): boolean {
  return Math.abs(matrixTrace(matrixScale(s, m)) - s * matrixTrace(m)) < 1e-10
}

export function mat_det_identity(n: number): boolean {
  return matrixDet(matrixIdentity(n)) === 1
}

export function mat_det_transpose(m: Matrix): boolean {
  return Math.abs(matrixDet(m) - matrixDet(matrixTranspose(m))) < 1e-8
}

export function mat_det_mul(a: Matrix, b: Matrix): boolean {
  return Math.abs(matrixDet(matrixMul(a, b)) - matrixDet(a) * matrixDet(b)) < 1e-6
}

export function mat_vec_associativity(m1: Matrix, m2: Matrix, v: Vec): boolean {
  const left = matrixVecMul(matrixMul(m1, m2), v)
  const right = matrixVecMul(m1, matrixVecMul(m2, v))
  return vecEq(left, right)
}

export function runLinearAlgebraTheorems(): { name: string; result: boolean }[] {
  const v1 = [1, 2, 3]
  const v2 = [4, 5, 6]
  const v3 = [7, 8, 9]
  const m1 = [[1, 2], [3, 4]]
  const m2 = [[5, 6], [7, 8]]
  const m3 = [[2, 0], [0, 3]]

  return [
    { name: 'vec_add_zero', result: vec_add_zero(v1) },
    { name: 'vec_add_comm', result: vec_add_comm(v1, v2) },
    { name: 'vec_add_assoc', result: vec_add_assoc(v1, v2, v3) },
    { name: 'vec_scale_distrib', result: vec_scale_distrib(3, v1, v2) },
    { name: 'vec_scale_add_distrib', result: vec_scale_add_distrib(2, 3, v1) },
    { name: 'vec_dot_comm', result: vec_dot_comm(v1, v2) },
    { name: 'vec_dot_linearity', result: vec_dot_linearity(2, v1, v2, v3) },
    { name: 'vec_cross_anticomm', result: vec_cross_anticomm(v1, v2) },
    { name: 'vec_cross_self', result: vec_cross_self(v1) },
    { name: 'vec_dot_cross', result: vec_dot_cross(v1, v2) },
    { name: 'mat_add_zero', result: mat_add_zero(m1) },
    { name: 'mat_mul_identity', result: mat_mul_identity(m3) },
    { name: 'mat_mul_assoc', result: mat_mul_assoc(m1, m2, m3) },
    { name: 'mat_add_comm', result: mat_add_comm(m1, m2) },
    { name: 'mat_transpose_twice', result: mat_transpose_twice(m1) },
    { name: 'mat_trace_add', result: mat_trace_add(m1, m2) },
    { name: 'mat_trace_scale', result: mat_trace_scale(3, m1) },
    { name: 'mat_det_identity', result: mat_det_identity(3) },
    { name: 'mat_det_transpose', result: mat_det_transpose(m1) },
    { name: 'mat_det_mul', result: mat_det_mul(m1, m2) },
    { name: 'mat_vec_associativity', result: mat_vec_associativity(m1, m2, v1.slice(0, 2)) },
  ]
}
