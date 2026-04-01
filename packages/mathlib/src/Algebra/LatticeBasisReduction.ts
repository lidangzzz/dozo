/**
 * Lattice Basis Reduction module.
 *
 * Implements:
 * - Gram-Schmidt orthogonalization
 * - LLL (Lenstra-Lenstra-Lovasz) basis reduction algorithm
 * - Shortest vector problem (approximate)
 * - Minkowski's theorem (bounds)
 * - Basis quality measures
 *
 * Inspired by mathlib4's LinearAlgebra.* and computational algebra.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createLatticeBasisReductionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LatticeBasis', eSort(lvlSucc(lvlZero)))
  env.axiom('LLLReduction', eSort(lvlSucc(lvlZero)))
  env.axiom('ShortestVector', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Vector Operations
// ============================================================================

/** Dot product of two vectors. */
export function dot(a: number[], b: number[]): number {
  let s = 0
  for (let i = 0; i < a.length; i++) s += a[i] * b[i]
  return s
}

/** Vector norm squared. */
export function normSquared(v: number[]): number {
  return dot(v, v)
}

/** Vector norm. */
export function norm(v: number[]): number {
  return Math.sqrt(normSquared(v))
}

/** Subtract scaled vector: a - c*b. */
export function vecSubScaled(a: number[], b: number[], c: number): number[] {
  return a.map((ai, i) => ai - c * b[i])
}

/** Scale a vector. */
export function vecScale(v: number[], c: number): number[] {
  return v.map(vi => vi * c)
}

/** Round a number to nearest integer. */
function roundNearest(x: number): number {
  return Math.round(x)
}

// ============================================================================
// Gram-Schmidt Orthogonalization
// ============================================================================

/**
 * Gram-Schmidt orthogonalization of a basis.
 * Returns { B_star: orthogonal basis, mu: projection coefficients }
 *
 * mu[i][j] = <b_i, b*_j> / <b*_j, b*_j> for j < i
 * B*_i = b_i - sum_{j<i} mu[i][j] * B*_j
 */
export function gramSchmidt(basis: number[][]): {
  BStar: number[][]
  mu: number[][]
} {
  const n = basis.length
  const BStar: number[][] = basis.map(b => [...b])
  const mu: number[][] = Array.from({ length: n }, () => Array(n).fill(0))

  for (let i = 0; i < n; i++) {
    BStar[i] = [...basis[i]]
    for (let j = 0; j < i; j++) {
      const denom = dot(BStar[j], BStar[j])
      if (Math.abs(denom) < 1e-15) {
        mu[i][j] = 0
      } else {
        mu[i][j] = dot(basis[i], BStar[j]) / denom
      }
      BStar[i] = vecSubScaled(BStar[i], BStar[j], mu[i][j])
    }
  }

  return { BStar, mu }
}

// ============================================================================
// LLL Reduction
// ============================================================================

/**
 * LLL basis reduction algorithm.
 *
 * Input: a basis (array of vectors) and a parameter delta in (1/4, 1].
 * Output: an LLL-reduced basis.
 *
 * A basis is LLL-reduced with parameter delta if:
 * 1. |mu[i][j]| <= 1/2 for all j < i  (size-reduced)
 * 2. delta * |B*_j|^2 <= |B*_{j+1}|^2 + mu[j+1][j]^2 * |B*_j|^2  (Lovasz condition)
 *
 * The standard choice is delta = 3/4.
 */
export function lllReduce(basis: number[][], delta: number = 0.75): number[][] {
  const n = basis.length
  const B = basis.map(b => [...b])

  let k = 1
  while (k < n) {
    // Compute Gram-Schmidt up to k
    const { BStar, mu } = gramSchmidt(B.slice(0, k + 1))

    // Size-reduce B[k]
    for (let j = k - 1; j >= 0; j--) {
      if (Math.abs(mu[k][j]) > 0.5) {
        const r = roundNearest(mu[k][j])
        B[k] = vecSubScaled(B[k], B[j], r)
        // Update mu
        const { mu: newMu } = gramSchmidt(B.slice(0, k + 1))
        for (let jj = 0; jj <= k; jj++) {
          // mu values are recalculated implicitly
        }
      }
    }

    // Recompute after size reduction
    const gs2 = gramSchmidt(B.slice(0, k + 1))

    // Check Lovasz condition
    const bStarK = gs2.BStar[k]
    const bStarK1 = gs2.BStar[k - 1]
    const muK = gs2.mu[k][k - 1]

    const lovaszLHS = delta * dot(bStarK1, bStarK1)
    const lovaszRHS = dot(bStarK, bStarK) + muK * muK * dot(bStarK1, bStarK1)

    if (lovaszLHS > lovaszRHS) {
      // Swap B[k] and B[k-1]
      ;[B[k], B[k - 1]] = [B[k - 1], B[k]]
      k = Math.max(k - 1, 1)
    } else {
      k++
    }
  }

  return B
}

// ============================================================================
// Basis Quality Measures
// ============================================================================

/**
 * Compute the Gram matrix of a basis.
 */
export function gramMatrix(basis: number[][]): number[][] {
  const n = basis.length
  const G: number[][] = Array.from({ length: n }, () => Array(n).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      G[i][j] = dot(basis[i], basis[j])
    }
  }
  return G
}

/**
 * Compute the determinant of the lattice (volume of the fundamental parallelepiped).
 * det(L) = sqrt(det(G)) where G is the Gram matrix.
 */
export function latticeDeterminant(basis: number[][]): number {
  const G = gramMatrix(basis)
  return Math.sqrt(Math.abs(matrixDeterminant(G)))
}

/**
 * Compute the orthogonality defect of a basis.
 * defect = product of ||b_i|| / det(L)
 * A smaller defect means a more orthogonal basis.
 */
export function orthogonalityDefect(basis: number[][]): number {
  const det = latticeDeterminant(basis)
  if (det < 1e-15) return Infinity
  let product = 1
  for (const b of basis) {
    product *= norm(b)
  }
  return product / det
}

/**
 * Find the shortest vector in a basis (approximate shortest vector problem).
 * Returns the vector with smallest norm.
 */
export function shortestVector(basis: number[][]): number[] {
  let best = basis[0]
  let bestNorm = normSquared(best)
  for (let i = 1; i < basis.length; i++) {
    const n2 = normSquared(basis[i])
    if (n2 < bestNorm) {
      bestNorm = n2
      best = basis[i]
    }
  }
  return [...best]
}

// ============================================================================
// Minkowski's Theorem
// ============================================================================

/**
 * Minkowski's bound on the shortest nonzero vector in a lattice.
 *
 * Minkowski's theorem: every lattice L of rank n has a nonzero vector v
 * with ||v|| <= sqrt(n) * det(L)^{1/n}.
 *
 * This returns the bound.
 */
export function minkowskiBound(basis: number[][]): number {
  const n = basis.length
  const det = latticeDeterminant(basis)
  return Math.sqrt(n) * Math.pow(det, 1 / n)
}

/**
 * Check if a basis satisfies the Lovasz condition.
 */
export function checkLovaszCondition(basis: number[][], delta: number = 0.75): boolean {
  const { BStar, mu } = gramSchmidt(basis)
  for (let k = 1; k < basis.length; k++) {
    const lhs = delta * dot(BStar[k - 1], BStar[k - 1])
    const rhs = dot(BStar[k], BStar[k]) + mu[k][k - 1] ** 2 * dot(BStar[k - 1], BStar[k - 1])
    if (lhs > rhs + 1e-10) return false
  }
  return true
}

/**
 * Check if a basis is size-reduced (|mu[i][j]| <= 1/2 for all j < i).
 */
export function isSizeReduced(basis: number[][]): boolean {
  const { mu } = gramSchmidt(basis)
  for (let i = 0; i < basis.length; i++) {
    for (let j = 0; j < i; j++) {
      if (Math.abs(mu[i][j]) > 0.5 + 1e-10) return false
    }
  }
  return true
}

// ============================================================================
// Determinant Computation
// ============================================================================

/** Compute the determinant of an n x n matrix. */
function matrixDeterminant(m: number[][]): number {
  const n = m.length
  if (n === 0) return 1
  if (n === 1) return m[0][0]
  if (n === 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0]

  const a = m.map(row => [...row])
  let det = 1

  for (let col = 0; col < n; col++) {
    let maxRow = col
    let maxVal = Math.abs(a[col][col])
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(a[row][col]) > maxVal) {
        maxVal = Math.abs(a[row][col])
        maxRow = row
      }
    }

    if (maxVal < 1e-14) return 0

    if (maxRow !== col) {
      ;[a[col], a[maxRow]] = [a[maxRow], a[col]]
      det *= -1
    }

    det *= a[col][col]

    for (let row = col + 1; row < n; row++) {
      const factor = a[row][col] / a[col][col]
      for (let j = col; j < n; j++) {
        a[row][j] -= factor * a[col][j]
      }
    }
  }

  return det
}

// ============================================================================
// Theorems
// ============================================================================

export function runLatticeBasisReductionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Gram-Schmidt orthogonalization
  {
    const basis = [[1, 1], [1, 2]]
    const { BStar, mu } = gramSchmidt(basis)
    // BStar[0] = [1, 1], BStar[1] should be orthogonal to BStar[0]
    const ortho = Math.abs(dot(BStar[0], BStar[1]))
    results.push({
      name: 'gram_schmidt_orthogonal',
      result: ortho < 1e-10,
    })
  }

  // 2. Gram-Schmidt preserves span
  {
    const basis = [[2, 0], [1, 3]]
    const { BStar } = gramSchmidt(basis)
    // BStar[0] should be [2, 0]
    results.push({
      name: 'gram_schmidt_first_vector',
      result: Math.abs(BStar[0][0] - 2) < 1e-10 && Math.abs(BStar[0][1]) < 1e-10,
    })
  }

  // 3. Dot product
  {
    results.push({
      name: 'dot_product',
      result: Math.abs(dot([1, 2, 3], [4, 5, 6]) - 32) < 1e-10,
    })
  }

  // 4. Norm squared
  {
    results.push({
      name: 'norm_squared',
      result: Math.abs(normSquared([3, 4]) - 25) < 1e-10,
    })
  }

  // 5. LLL reduction on simple 2D basis
  {
    const basis = [[4, 1], [1, 3]]
    const reduced = lllReduce(basis)
    const short = shortestVector(reduced)
    const shortNorm = normSquared(short)
    // The reduced basis should have a shorter vector
    const originalShort = Math.min(normSquared(basis[0]), normSquared(basis[1]))
    results.push({
      name: 'lll_reduces_shortest',
      result: shortNorm <= originalShort + 1e-10,
    })
  }

  // 6. LLL reduction preserves lattice determinant
  {
    const basis = [[1, 1], [1, -1]]
    const reduced = lllReduce(basis)
    const det1 = latticeDeterminant(basis)
    const det2 = latticeDeterminant(reduced)
    results.push({
      name: 'lll_preserves_determinant',
      result: Math.abs(det1 - det2) < 1e-6,
    })
  }

  // 7. Orthogonality defect improves or stays same
  {
    const basis = [[100, 1], [99, 2]]
    const reduced = lllReduce(basis)
    const defect1 = orthogonalityDefect(basis)
    const defect2 = orthogonalityDefect(reduced)
    results.push({
      name: 'lll_improves_orthogonality',
      result: defect2 <= defect1 + 1e-6,
    })
  }

  // 8. LLL on already reduced basis
  {
    const basis = [[1, 0], [0, 1]]
    const reduced = lllReduce(basis)
    results.push({
      name: 'lll_identity_stable',
      result: Math.abs(reduced[0][0] - 1) < 1e-10 && Math.abs(reduced[1][1] - 1) < 1e-10,
    })
  }

  // 9. Minkowski bound
  {
    const basis = [[1, 0], [0, 1]]
    const bound = minkowskiBound(basis)
    // For Z^2, det = 1, bound = sqrt(2) * 1 = sqrt(2)
    results.push({
      name: 'minkowski_bound_z2',
      result: Math.abs(bound - Math.sqrt(2)) < 1e-10,
    })
  }

  // 10. Minkowski bound is respected
  {
    const basis = [[3, 0], [1, 2]]
    const bound = minkowskiBound(basis)
    const shortest = Math.sqrt(normSquared(shortestVector(basis)))
    results.push({
      name: 'minkowski_bound_respected',
      result: shortest <= bound + 1e-10,
    })
  }

  // 11. Lattice determinant for Z^2
  {
    const basis = [[1, 0], [0, 1]]
    const det = latticeDeterminant(basis)
    results.push({
      name: 'lattice_det_z2',
      result: Math.abs(det - 1) < 1e-10,
    })
  }

  // 12. Gram matrix
  {
    const basis = [[1, 0], [0, 1]]
    const G = gramMatrix(basis)
    results.push({
      name: 'gram_matrix_identity',
      result: G[0][0] === 1 && G[0][1] === 0 && G[1][0] === 0 && G[1][1] === 1,
    })
  }

  // 13. LLL on 3D lattice
  {
    const basis = [[1, 1, 1], [-1, 0, 2], [3, 5, 6]]
    const reduced = lllReduce(basis)
    const det1 = latticeDeterminant(basis)
    const det2 = latticeDeterminant(reduced)
    results.push({
      name: 'lll_3d_preserves_det',
      result: Math.abs(det1 - det2) < 1e-4,
    })
  }

  // 14. Shortest vector
  {
    const basis = [[10, 0], [0, 1]]
    const sv = shortestVector(basis)
    results.push({
      name: 'shortest_vector_selection',
      result: Math.abs(normSquared(sv) - 1) < 1e-10,
    })
  }

  // 15. Size-reduced check for LLL output
  {
    const basis = [[5, 3], [2, 7]]
    const reduced = lllReduce(basis)
    results.push({
      name: 'lll_output_size_reduced',
      result: isSizeReduced(reduced),
    })
  }

  return results
}
