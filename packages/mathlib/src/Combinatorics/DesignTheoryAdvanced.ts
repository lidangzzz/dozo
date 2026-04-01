/**
 * Advanced Design Theory: difference sets, Hadamard matrices, Latin squares.
 * Extends basic design theory with more advanced constructions and checks.
 * Inspired by mathlib4's Combinatorics.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDesignTheoryAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DifferenceSet', eSort(lvlSucc(lvlZero)))
  env.axiom('HadamardMatrix', eSort(lvlSucc(lvlZero)))
  env.axiom('LatinSquare', eSort(lvlSucc(lvlZero)))
  env.axiom('BlockDesign', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Difference Sets
// ============================================================================

/**
 * Check if S is a (v, k, lambda) difference set in Z_v.
 * A subset D of Z_v of size k such that every nonzero element of Z_v
 * can be represented as a difference of two elements of D in exactly lambda ways.
 */
export function isDifferenceSet(
  S: number[],
  v: number,
  k: number,
  lambda: number
): boolean {
  if (S.length !== k) return false
  for (const d of S) {
    if (d < 0 || d >= v) return false
  }

  const diffCount = new Map<number, number>()
  for (const a of S) {
    for (const b of S) {
      if (a !== b) {
        const diff = ((a - b) % v + v) % v
        diffCount.set(diff, (diffCount.get(diff) || 0) + 1)
      }
    }
  }

  for (let i = 1; i < v; i++) {
    if ((diffCount.get(i) || 0) !== lambda) return false
  }
  return true
}

// ============================================================================
// Hadamard Matrices
// ============================================================================

/**
 * Generate a Hadamard matrix of order n using Sylvester's construction.
 * Only works for n = 1, 2, 4, 8, 16, ... (powers of 2).
 */
export function hadamardMatrix(n: number): number[][] {
  if (n === 1) return [[1]]
  if (n === 2) return [[1, 1], [1, -1]]
  const half = hadamardMatrix(n / 2)
  const h = half.length
  const result: number[][] = []
  for (let i = 0; i < h; i++) {
    result.push([...half[i], ...half[i]])
  }
  for (let i = 0; i < h; i++) {
    const row: number[] = []
    for (let j = 0; j < h; j++) row.push(half[i][j])
    for (let j = 0; j < h; j++) row.push(-half[i][j])
    result.push(row)
  }
  return result
}

/**
 * Verify that a matrix M is a Hadamard matrix:
 * all entries are +1/-1 and M * M^T = n * I.
 */
export function isHadamard(M: number[][]): boolean {
  const n = M.length
  if (n === 0) return false
  for (const row of M) {
    if (row.length !== n) return false
    for (const x of row) {
      if (x !== 1 && x !== -1) return false
    }
  }

  // Check M * M^T = n * I
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let d = 0
      for (let k = 0; k < n; k++) {
        d += M[i][k] * M[j][k]
      }
      if (i === j && d !== n) return false
      if (i !== j && d !== 0) return false
    }
  }
  return true
}

// ============================================================================
// Latin Squares
// ============================================================================

/**
 * Generate a Latin square of order n using cyclic shifts.
 */
export function latinSquare(n: number): number[][] {
  const result: number[][] = []
  for (let i = 0; i < n; i++) {
    const row: number[] = []
    for (let j = 0; j < n; j++) {
      row.push((i + j) % n)
    }
    result.push(row)
  }
  return result
}

/**
 * Verify that an n x n matrix is a valid Latin square:
 * each row and each column is a permutation of {0, 1, ..., n-1}.
 */
export function isLatinSquare(square: number[][]): boolean {
  const n = square.length
  if (n === 0) return false
  for (const row of square) {
    if (row.length !== n) return false
  }

  const checkPerm = (arr: number[]): boolean => {
    const seen = new Set<number>()
    for (const x of arr) {
      if (x < 0 || x >= n || seen.has(x)) return false
      seen.add(x)
    }
    return seen.size === n
  }

  // Check rows
  for (const row of square) {
    if (!checkPerm(row)) return false
  }

  // Check columns
  for (let j = 0; j < n; j++) {
    const col: number[] = []
    for (let i = 0; i < n; i++) col.push(square[i][j])
    if (!checkPerm(col)) return false
  }

  return true
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runDesignTheoryAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Difference Sets ---
  // (7, 3, 1) difference set
  results.push({
    name: 'difference_set_7_3_1',
    result: isDifferenceSet([0, 1, 3], 7, 3, 1)
  })

  // (13, 4, 1) difference set
  results.push({
    name: 'difference_set_13_4_1',
    result: isDifferenceSet([0, 1, 3, 9], 13, 4, 1)
  })

  // (11, 5, 2) difference set
  results.push({
    name: 'difference_set_11_5_2',
    result: isDifferenceSet([0, 1, 2, 4, 7], 11, 5, 2)
  })

  // Not a difference set
  results.push({
    name: 'not_difference_set',
    result: !isDifferenceSet([0, 1, 2], 7, 3, 1)
  })

  // --- Hadamard Matrices ---
  // Order 2
  const h2 = hadamardMatrix(2)
  results.push({
    name: 'hadamard_order_2',
    result: isHadamard(h2)
  })

  // Order 4
  const h4 = hadamardMatrix(4)
  results.push({
    name: 'hadamard_order_4',
    result: isHadamard(h4)
  })

  // Order 8
  const h8 = hadamardMatrix(8)
  results.push({
    name: 'hadamard_order_8',
    result: isHadamard(h8)
  })

  // Hadamard determinant: |det(H_n)| = n^(n/2)
  const h4det = determinant(h4)
  results.push({
    name: 'hadamard_determinant_4',
    result: Math.abs(Math.abs(h4det) - Math.pow(4, 2)) < 1e-6
  })

  // Not Hadamard
  results.push({
    name: 'not_hadamard',
    result: !isHadamard([[1, 0], [0, 1]])
  })

  // --- Latin Squares ---
  // Order 3
  const ls3 = latinSquare(3)
  results.push({
    name: 'latin_square_order_3',
    result: isLatinSquare(ls3)
  })

  // Order 4
  const ls4 = latinSquare(4)
  results.push({
    name: 'latin_square_order_4',
    result: isLatinSquare(ls4)
  })

  // Order 5
  const ls5 = latinSquare(5)
  results.push({
    name: 'latin_square_order_5',
    result: isLatinSquare(ls5)
  })

  // Not a Latin square
  results.push({
    name: 'not_latin_square',
    result: !isLatinSquare([[0, 0], [0, 0]])
  })

  // Verify Latin square property: each symbol appears exactly once per row and column
  const ls7 = latinSquare(7)
  results.push({
    name: 'latin_square_order_7',
    result: isLatinSquare(ls7)
  })

  // --- Environment ---
  const env = createDesignTheoryAdvancedEnv()
  results.push({
    name: 'env_has_DifferenceSet',
    result: env.has('DifferenceSet')
  })
  results.push({
    name: 'env_has_HadamardMatrix',
    result: env.has('HadamardMatrix')
  })
  results.push({
    name: 'env_has_LatinSquare',
    result: env.has('LatinSquare')
  })

  return results
}

// ============================================================================
// Utility: Determinant
// ============================================================================

function determinant(M: number[][]): number {
  const n = M.length
  if (n === 1) return M[0][0]
  if (n === 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const minor: number[][] = []
    for (let i = 1; i < n; i++) {
      const row: number[] = []
      for (let k = 0; k < n; k++) {
        if (k !== j) row.push(M[i][k])
      }
      minor.push(row)
    }
    det += Math.pow(-1, j) * M[0][j] * determinant(minor)
  }
  return det
}
