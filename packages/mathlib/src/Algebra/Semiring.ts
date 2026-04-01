/**
 * Semiring and near-ring theory
 * Includes: Semiring, CommutativeSemiring, Ring, tropical semiring, boolean semiring,
 * probability semiring, semiring matrices, semiring closure
 * Inspired by mathlib4's Algebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createSemiringEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Semiring', eSort(lvlSucc(lvlZero)))
  env.axiom('Carrier', eSort(lvlSucc(lvlZero)))
  env.axiom('Add', eSort(lvlSucc(lvlZero)))
  env.axiom('Mul', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Semiring Interface
// ============================================================================

export interface Semiring<A> {
  add: (a: A, b: A) => A
  mul: (a: A, b: A) => A
  zero: A
  one: A
  eq: (a: A, b: A) => boolean
}

// ============================================================================
// Basic Operations
// ============================================================================

export function semiringAdd<A>(sr: Semiring<A>, a: A, b: A): A {
  return sr.add(a, b)
}

export function semiringMul<A>(sr: Semiring<A>, a: A, b: A): A {
  return sr.mul(a, b)
}

export function semiringZero<A>(sr: Semiring<A>): A {
  return sr.zero
}

export function semiringOne<A>(sr: Semiring<A>): A {
  return sr.one
}

// ============================================================================
// Semiring Property Checks
// ============================================================================

export function isSemiring<A>(
  sr: Semiring<A>,
  elements: A[]
): boolean {
  // Check additive associativity
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        if (!sr.eq(sr.add(sr.add(a, b), c), sr.add(a, sr.add(b, c)))) return false
      }
    }
  }

  // Check additive commutativity
  for (const a of elements) {
    for (const b of elements) {
      if (!sr.eq(sr.add(a, b), sr.add(b, a))) return false
    }
  }

  // Check additive identity
  for (const a of elements) {
    if (!sr.eq(sr.add(sr.zero, a), a)) return false
    if (!sr.eq(sr.add(a, sr.zero), a)) return false
  }

  // Check multiplicative associativity
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        if (!sr.eq(sr.mul(sr.mul(a, b), c), sr.mul(a, sr.mul(b, c)))) return false
      }
    }
  }

  // Check multiplicative identity
  for (const a of elements) {
    if (!sr.eq(sr.mul(sr.one, a), a)) return false
    if (!sr.eq(sr.mul(a, sr.one), a)) return false
  }

  // Check left distributivity: a * (b + c) = a * b + a * c
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        if (!sr.eq(sr.mul(a, sr.add(b, c)), sr.add(sr.mul(a, b), sr.mul(a, c)))) return false
      }
    }
  }

  // Check right distributivity: (a + b) * c = a * c + b * c
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        if (!sr.eq(sr.mul(sr.add(a, b), c), sr.add(sr.mul(a, c), sr.mul(b, c)))) return false
      }
    }
  }

  // Check zero annihilation: a * 0 = 0 and 0 * a = 0
  for (const a of elements) {
    if (!sr.eq(sr.mul(a, sr.zero), sr.zero)) return false
    if (!sr.eq(sr.mul(sr.zero, a), sr.zero)) return false
  }

  return true
}

export function isCommutativeSemiring<A>(
  sr: Semiring<A>,
  elements: A[]
): boolean {
  if (!isSemiring(sr, elements)) return false

  // Check multiplicative commutativity
  for (const a of elements) {
    for (const b of elements) {
      if (!sr.eq(sr.mul(a, b), sr.mul(b, a))) return false
    }
  }

  return true
}

export function isRing<A>(
  sr: Semiring<A> & { neg: (a: A) => A },
  elements: A[]
): boolean {
  if (!isSemiring(sr, elements)) return false

  // Check additive inverses
  for (const a of elements) {
    if (!sr.eq(sr.add(a, sr.neg(a)), sr.zero)) return false
    if (!sr.eq(sr.add(sr.neg(a), a), sr.zero)) return false
  }

  return true
}

// ============================================================================
// Concrete Semiring Instances
// ============================================================================

/** Tropical semiring (min-plus): addition = min, multiplication = + */
export const tropicalSemiring: Semiring<number> = {
  add: (a, b) => Math.min(a, b),
  mul: (a, b) => a + b,
  zero: Infinity,
  one: 0,
  eq: (a, b) => a === b,
}

/** Boolean semiring: addition = OR, multiplication = AND */
export const booleanSemiring: Semiring<number> = {
  add: (a, b) => a | b,
  mul: (a, b) => a & b,
  zero: 0,
  one: 1,
  eq: (a, b) => a === b,
}

/** Probability semiring (log-semiring variant): addition = +, multiplication = * */
export const probabilitySemiring: Semiring<number> = {
  add: (a, b) => a + b,
  mul: (a, b) => a * b,
  zero: 0,
  one: 1,
  eq: (a, b) => Math.abs(a - b) < 1e-10,
}

/** Construct a semiring from a ring (just drop negation) */
export function semiringFromRing<A>(
  add: (a: A, b: A) => A,
  zero: A,
  mul: (a: A, b: A) => A,
  one: A,
  eq: (a: A, b: A) => boolean
): Semiring<A> {
  return { add, mul, zero, one, eq }
}

// ============================================================================
// Power and Sum
// ============================================================================

/** Compute a^n using semiring multiplication */
export function semiringPower<A>(sr: Semiring<A>, a: A, n: number): A {
  if (n === 0) return sr.one
  let result = a
  for (let i = 1; i < n; i++) {
    result = sr.mul(result, a)
  }
  return result
}

/** Sum a list of elements using semiring addition */
export function semiringSum<A>(sr: Semiring<A>, elements: A[]): A {
  let result = sr.zero
  for (const a of elements) {
    result = sr.add(result, a)
  }
  return result
}

// ============================================================================
// Matrix Operations over Semirings
// ============================================================================

export type Matrix<A> = A[][]

/** Add two matrices element-wise using semiring addition */
export function semiringMatrixAdd<A>(sr: Semiring<A>, a: Matrix<A>, b: Matrix<A>): Matrix<A> {
  const rows = a.length
  const cols = a[0].length
  const result: Matrix<A> = []
  for (let i = 0; i < rows; i++) {
    const row: A[] = []
    for (let j = 0; j < cols; j++) {
      row.push(sr.add(a[i][j], b[i][j]))
    }
    result.push(row)
  }
  return result
}

/** Multiply two matrices using semiring operations */
export function semiringMatrixMul<A>(sr: Semiring<A>, a: Matrix<A>, b: Matrix<A>): Matrix<A> {
  const rows = a.length
  const cols = b[0].length
  const inner = b.length
  const result: Matrix<A> = []
  for (let i = 0; i < rows; i++) {
    const row: A[] = []
    for (let j = 0; j < cols; j++) {
      let sum = sr.zero
      for (let k = 0; k < inner; k++) {
        sum = sr.add(sum, sr.mul(a[i][k], b[k][j]))
      }
      row.push(sum)
    }
    result.push(row)
  }
  return result
}

/** Compute the reflexive-transitive closure of a matrix (Kleene star analog) */
export function semiringClosure<A>(sr: Semiring<A>, matrix: Matrix<A>, iterations?: number): Matrix<A> {
  const n = matrix.length
  const maxIter = iterations ?? n

  // Initialize result = I + M (identity + original matrix)
  let result: Matrix<A> = []
  for (let i = 0; i < n; i++) {
    const row: A[] = []
    for (let j = 0; j < n; j++) {
      if (i === j) {
        row.push(sr.add(sr.one, matrix[i][j]))
      } else {
        row.push(matrix[i][j])
      }
    }
    result.push(row)
  }

  // Iterate: result = I + M * result (fixed point iteration)
  for (let iter = 0; iter < maxIter; iter++) {
    const product = semiringMatrixMul(sr, matrix, result)
    const newResult: Matrix<A> = []
    for (let i = 0; i < n; i++) {
      const row: A[] = []
      for (let j = 0; j < n; j++) {
        if (i === j) {
          row.push(sr.add(sr.one, product[i][j]))
        } else {
          row.push(product[i][j])
        }
      }
      newResult.push(row)
    }
    result = newResult
  }

  return result
}

// ============================================================================
// Integer Mod Semiring (Z/nZ without negation check)
// ============================================================================

export function modSemiring(n: number): Semiring<number> {
  return {
    add: (a, b) => ((a % n) + (b % n)) % n,
    mul: (a, b) => ((a % n) * (b % n)) % n,
    zero: 0,
    one: 1 % n,
    eq: (a, b) => ((a % n) + n) % n === ((b % n) + n) % n,
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runSemiringTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Boolean semiring ---
  const boolElems = [0, 1]
  results.push({ name: 'boolean_is_semiring', result: isSemiring(booleanSemiring, boolElems) })
  results.push({ name: 'boolean_is_commutative_semiring', result: isCommutativeSemiring(booleanSemiring, boolElems) })

  // --- Probability semiring ---
  const probElems = [0, 0.5, 1]
  results.push({ name: 'probability_is_semiring', result: isSemiring(probabilitySemiring, probElems) })

  // --- Tropical semiring ---
  const tropElems = [1, 2, 3, 5]
  results.push({ name: 'tropical_is_semiring', result: isSemiring(tropicalSemiring, tropElems) })
  // Tropical semiring: min(2,3) = 2
  results.push({ name: 'tropical_add', result: tropicalSemiring.add(2, 3) === 2 })
  // Tropical multiplication: 2 + 3 = 5
  results.push({ name: 'tropical_mul', result: tropicalSemiring.mul(2, 3) === 5 })
  // Tropical zero is Infinity
  results.push({ name: 'tropical_zero', result: tropicalSemiring.zero === Infinity })
  // Tropical one is 0
  results.push({ name: 'tropical_one', result: tropicalSemiring.one === 0 })

  // --- Modular semiring Z/5Z ---
  const z5 = modSemiring(5)
  const z5Elems = [0, 1, 2, 3, 4]
  results.push({ name: 'z5_is_semiring', result: isSemiring(z5, z5Elems) })
  results.push({ name: 'z5_is_commutative_semiring', result: isCommutativeSemiring(z5, z5Elems) })

  // --- semiringPower ---
  // 2^3 in integer semiring = 8
  const intSR = semiringFromRing(
    (a, b) => a + b, 0,
    (a, b) => a * b, 1,
    (a, b) => a === b
  )
  results.push({ name: 'semiring_power', result: semiringPower(intSR, 2, 3) === 8 })
  results.push({ name: 'semiring_power_zero', result: semiringPower(intSR, 5, 0) === 1 })
  results.push({ name: 'semiring_power_one', result: semiringPower(intSR, 7, 1) === 7 })

  // --- semiringSum ---
  results.push({ name: 'semiring_sum', result: semiringSum(intSR, [1, 2, 3, 4]) === 10 })
  results.push({ name: 'semiring_sum_empty', result: semiringSum(intSR, []) === 0 })

  // --- Matrix operations over boolean semiring ---
  const matA: Matrix<number> = [[0, 1], [1, 0]]
  const matB: Matrix<number> = [[1, 0], [0, 1]]
  const matSum = semiringMatrixAdd(booleanSemiring, matA, matB)
  results.push({
    name: 'boolean_matrix_add',
    result: matSum[0][0] === 1 && matSum[0][1] === 1 && matSum[1][0] === 1 && matSum[1][1] === 1,
  })

  const matC: Matrix<number> = [[1, 1], [0, 1]]
  const matD: Matrix<number> = [[1, 0], [1, 1]]
  const matProd = semiringMatrixMul(booleanSemiring, matC, matD)
  // Row 0: [(1 AND 1) OR (1 AND 1), (1 AND 0) OR (1 AND 1)] = [1, 1]
  // Row 1: [(0 AND 1) OR (1 AND 1), (0 AND 0) OR (1 AND 1)] = [1, 1]
  results.push({
    name: 'boolean_matrix_mul',
    result: matProd[0][0] === 1 && matProd[0][1] === 1 && matProd[1][0] === 1 && matProd[1][1] === 1,
  })

  // --- Matrix over tropical semiring ---
  const tropMatA: Matrix<number> = [[1, 3], [2, 4]]
  const tropMatB: Matrix<number> = [[5, 1], [2, 6]]
  const tropProd = semiringMatrixMul(tropicalSemiring, tropMatA, tropMatB)
  // Row 0, Col 0: min(1+5, 3+2) = min(6, 5) = 5
  // Row 0, Col 1: min(1+1, 3+6) = min(2, 9) = 2
  // Row 1, Col 0: min(2+5, 4+2) = min(7, 6) = 6
  // Row 1, Col 1: min(2+1, 4+6) = min(3, 10) = 3
  results.push({
    name: 'tropical_matrix_mul',
    result: tropProd[0][0] === 5 && tropProd[0][1] === 2 && tropProd[1][0] === 6 && tropProd[1][1] === 3,
  })

  // --- semiringFromRing ---
  const sr = semiringFromRing(
    (a, b) => a + b, 0,
    (a, b) => a * b, 1,
    (a, b) => a === b
  )
  results.push({ name: 'from_ring_add', result: sr.add(3, 4) === 7 })
  results.push({ name: 'from_ring_mul', result: sr.mul(3, 4) === 12 })
  results.push({ name: 'from_ring_zero', result: sr.zero === 0 })
  results.push({ name: 'from_ring_one', result: sr.one === 1 })

  // --- Matrix closure over boolean semiring ---
  // Adjacency matrix: [[0,1,0],[0,0,1],[0,0,0]]
  // Closure should make reachability: [[1,1,1],[0,1,1],[0,0,1]]
  const adjMat: Matrix<number> = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
  const closure = semiringClosure(booleanSemiring, adjMat, 3)
  results.push({
    name: 'closure_reachability',
    result: closure[0][0] === 1 && closure[0][1] === 1 && closure[0][2] === 1 &&
            closure[1][0] === 0 && closure[1][1] === 1 && closure[1][2] === 1 &&
            closure[2][0] === 0 && closure[2][1] === 0 && closure[2][2] === 1,
  })

  return results
}
