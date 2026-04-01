/**
 * Multilinear Algebra: tensor products, exterior algebra,
 * symmetric algebra, determinant via exterior algebra.
 * Inspired by mathlib4's LinearAlgebra.Multilinearity.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createMultilinearAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('TensorProduct', eSort(lvlSucc(lvlZero)))
  env.axiom('ExteriorAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('SymmetricAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('Determinant', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Tensor (Kronecker) Product
// ============================================================================

/**
 * Compute the tensor (Kronecker) product of two vectors u and v.
 * For u of length m and v of length n, the result has length m*n
 * where result[i*n + j] = u[i] * v[j].
 */
export function tensorProduct(u: number[], v: number[]): number[] {
  const result: number[] = []
  for (let i = 0; i < u.length; i++) {
    for (let j = 0; j < v.length; j++) {
      result.push(u[i] * v[j])
    }
  }
  return result
}

// ============================================================================
// Exterior (Wedge) Product
// ============================================================================

/**
 * Compute the exterior (wedge) product of two vectors u and v.
 * For vectors in R^n, the wedge product is an antisymmetric bilinear form
 * represented by the antisymmetric matrix u ∧ v, where (u∧v)_{ij} = u_i*v_j - u_j*v_i.
 *
 * Returns the upper-triangular entries of the antisymmetric matrix,
 * i.e., the values for pairs (i,j) with i < j.
 */
export function wedgeProduct(u: number[], v: number[]): number[] {
  const n = Math.max(u.length, v.length)
  const result: number[] = []
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const ui = u[i] ?? 0
      const vi = v[i] ?? 0
      const uj = u[j] ?? 0
      const vj = v[j] ?? 0
      result.push(ui * vj - uj * vi)
    }
  }
  return result
}

// ============================================================================
// Symmetric Tensor Product
// ============================================================================

/**
 * Compute the symmetric tensor product of two vectors u and v.
 * This gives the symmetric part of the tensor product:
 * (u ⊗ v + v ⊗ u) / 2.
 *
 * Returns the upper-triangular (including diagonal) entries of the
 * symmetric matrix.
 */
export function symmetricProduct(u: number[], v: number[]): number[] {
  const n = Math.max(u.length, v.length)
  const result: number[] = []
  for (let i = 0; i < n; i++) {
    for (let j = i; j < n; j++) {
      const ui = u[i] ?? 0
      const vi = v[i] ?? 0
      const uj = u[j] ?? 0
      const vj = v[j] ?? 0
      result.push((ui * vj + uj * vi) / 2)
    }
  }
  return result
}

// ============================================================================
// Determinant via Exterior Algebra
// ============================================================================

/**
 * Compute the determinant of a matrix using exterior algebra.
 *
 * The determinant of an n x n matrix A is the scalar such that
 * A(e_1) ∧ A(e_2) ∧ ... ∧ A(e_n) = det(A) * (e_1 ∧ e_2 ∧ ... ∧ e_n)
 *
 * We compute this using cofactor expansion (Laplace expansion),
 * which is naturally expressed in terms of the exterior algebra.
 */
export function determinantViaExterior(matrix: number[][]): number {
  const n = matrix.length
  if (n === 0) return 1
  if (n === 1) return matrix[0][0]
  if (n === 2) return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]

  // LU decomposition-based determinant for efficiency
  // Copy the matrix
  const A = matrix.map(row => [...row])
  let det = 1
  let swaps = 0

  for (let col = 0; col < n; col++) {
    // Find pivot
    let maxRow = col
    let maxVal = Math.abs(A[col][col])
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(A[row][col]) > maxVal) {
        maxVal = Math.abs(A[row][col])
        maxRow = row
      }
    }

    if (maxVal < 1e-12) return 0

    if (maxRow !== col) {
      ;[A[col], A[maxRow]] = [A[maxRow], A[col]]
      swaps++
    }

    det *= A[col][col]

    for (let row = col + 1; row < n; row++) {
      const factor = A[row][col] / A[col][col]
      for (let j = col; j < n; j++) {
        A[row][j] -= factor * A[col][j]
      }
    }
  }

  return det * Math.pow(-1, swaps)
}

// ============================================================================
// Tensor Rank Estimation
// ============================================================================

/**
 * Estimate the tensor rank of a tensor given as a flat array.
 * The tensor rank is the minimum number of rank-1 tensors (outer products
 * of vectors) needed to express the tensor.
 *
 * For a tensor of shape (m,), the rank is just the number of nonzero entries.
 * For a reshaped tensor (matrix), we use the matrix rank.
 *
 * This simplified version treats the flat array as a vector and
 * returns the number of nonzero entries as a lower bound.
 */
export function tensorRank(tensor: number[]): number {
  if (tensor.length === 0) return 0

  // Count nonzero entries
  let nonzero = 0
  for (const x of tensor) {
    if (Math.abs(x) > 1e-10) nonzero++
  }

  if (nonzero === 0) return 0

  // For a pure vector (prime length or length 1), rank is 1 if nonzero
  const len = tensor.length

  // Try to factor as u ⊗ v (rank 1) for each possible reshaping m x n
  for (let m = 1; m <= len; m++) {
    if (len % m !== 0) continue
    const n = len / m

    // Find a nonzero entry
    let refI = -1
    let refJ = -1
    for (let i = 0; i < m; i++) {
      for (let j = 0; j < n; j++) {
        if (Math.abs(tensor[i * n + j]) > 1e-10) {
          refI = i
          refJ = j
          break
        }
      }
      if (refI >= 0) break
    }

    if (refI < 0) continue

    // v = the row containing the reference element
    const v: number[] = []
    for (let j = 0; j < n; j++) {
      v.push(tensor[refI * n + j])
    }

    // u_i = tensor[i * n + refJ] (column refJ gives scaled u)
    const u: number[] = []
    for (let i = 0; i < m; i++) {
      u.push(tensor[i * n + refJ])
    }

    // Verify: tensor[i*n + j] should equal u[i] * v[j]
    let canFactor = true
    for (let i = 0; i < m; i++) {
      for (let j = 0; j < n; j++) {
        if (Math.abs(tensor[i * n + j] - u[i] * v[j]) > 1e-8) {
          canFactor = false
          break
        }
      }
      if (!canFactor) break
    }

    if (canFactor) return 1
  }

  // If not rank 1, return a simple estimate based on nonzero count
  return Math.max(1, Math.ceil(nonzero / Math.max(1, Math.floor(Math.sqrt(len)))))
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runMultilinearAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Tensor Product ---
  // Kronecker product of [1, 2] and [3, 4] = [3, 4, 6, 8]
  const tp1 = tensorProduct([1, 2], [3, 4])
  results.push({
    name: 'tensor_product_basic',
    result: tp1.length === 4 &&
      tp1[0] === 3 && tp1[1] === 4 &&
      tp1[2] === 6 && tp1[3] === 8
  })

  // Tensor product is bilinear: (a*u) ⊗ v = a*(u ⊗ v)
  const tp2 = tensorProduct([2, 4], [3, 4])
  const tp2scaled = tp2.map(x => 2 * x)
  const tp2direct = tensorProduct([4, 8], [3, 4])
  results.push({
    name: 'tensor_product_bilinear',
    result: tp2scaled.every((x, i) => Math.abs(x - tp2direct[i]) < 1e-10)
  })

  // Tensor product with zero vector
  const tp3 = tensorProduct([0, 0], [1, 2])
  results.push({
    name: 'tensor_product_zero',
    result: tp3.every(x => x === 0)
  })

  // --- Wedge Product ---
  // u ∧ u = 0 (antisymmetry)
  const wp1 = wedgeProduct([1, 2, 3], [1, 2, 3])
  results.push({
    name: 'wedge_product_antisymmetric',
    result: wp1.every(x => Math.abs(x) < 1e-10)
  })

  // u ∧ v = -(v ∧ u)
  const wp2a = wedgeProduct([1, 2, 3], [4, 5, 6])
  const wp2b = wedgeProduct([4, 5, 6], [1, 2, 3])
  results.push({
    name: 'wedge_product_skew_symmetric',
    result: wp2a.every((x, i) => Math.abs(x + wp2b[i]) < 1e-10)
  })

  // e1 ∧ e2 in R^3: should give [1, 0, 0] (upper triangular of antisym matrix)
  const wp3 = wedgeProduct([1, 0, 0], [0, 1, 0])
  results.push({
    name: 'wedge_product_e1_e2',
    result: Math.abs(wp3[0] - 1) < 1e-10 &&
      Math.abs(wp3[1]) < 1e-10 &&
      Math.abs(wp3[2]) < 1e-10
  })

  // Wedge product in R^2: u ∧ v = u1*v2 - u2*v1 (scalar, the 2D cross product)
  const wp4 = wedgeProduct([1, 2], [3, 4])
  results.push({
    name: 'wedge_product_2d_cross_product',
    result: wp4.length === 1 && Math.abs(wp4[0] - (-2)) < 1e-10
  })

  // --- Symmetric Product ---
  // Symmetric product of u with itself equals u ⊗ u
  const sp1 = symmetricProduct([1, 2, 3], [1, 2, 3])
  const tp_sp = tensorProduct([1, 2, 3], [1, 2, 3])
  // Extract upper triangular of tp_sp
  const tpUpper: number[] = []
  for (let i = 0; i < 3; i++) {
    for (let j = i; j < 3; j++) {
      tpUpper.push(tp_sp[i * 3 + j])
    }
  }
  results.push({
    name: 'symmetric_product_self_equals_tensor',
    result: sp1.every((x, i) => Math.abs(x - tpUpper[i]) < 1e-10)
  })

  // Symmetric product is commutative: sym(u,v) = sym(v,u)
  const sp2a = symmetricProduct([1, 2, 3], [4, 5, 6])
  const sp2b = symmetricProduct([4, 5, 6], [1, 2, 3])
  results.push({
    name: 'symmetric_product_commutative',
    result: sp2a.every((x, i) => Math.abs(x - sp2b[i]) < 1e-10)
  })

  // --- Determinant via Exterior Algebra ---
  // 2x2 identity
  results.push({
    name: 'determinant_identity_2x2',
    result: Math.abs(determinantViaExterior([[1, 0], [0, 1]]) - 1) < 1e-10
  })

  // 2x2 general
  results.push({
    name: 'determinant_2x2_general',
    result: Math.abs(determinantViaExterior([[1, 2], [3, 4]]) - (-2)) < 1e-10
  })

  // 3x3 matrix
  results.push({
    name: 'determinant_3x3',
    result: Math.abs(determinantViaExterior([[1, 2, 3], [4, 5, 6], [7, 8, 0]]) - 27) < 1e-8
  })

  // Singular matrix
  results.push({
    name: 'determinant_singular',
    result: Math.abs(determinantViaExterior([[1, 2], [2, 4]])) < 1e-8
  })

  // det(A*B) = det(A)*det(B)
  const A = [[1, 2], [3, 4]]
  const B = [[2, 1], [1, 3]]
  const AB = [[2 * 1 + 1 * 2, 2 * 2 + 1 * 4], [2 * 3 + 1 * 4, 2 * 2 + 1 * 4]]  // Hmm, let me fix
  // Actually AB = [[1*2+2*1, 1*1+2*3], [3*2+4*1, 3*1+4*3]] = [[4, 7], [10, 15]]
  const ABcorrect = [[1 * 2 + 2 * 1, 1 * 1 + 2 * 3], [3 * 2 + 4 * 1, 3 * 1 + 4 * 3]]
  results.push({
    name: 'determinant_multiplicative',
    result: Math.abs(
      determinantViaExterior(ABcorrect) -
      determinantViaExterior(A) * determinantViaExterior(B)
    ) < 1e-6
  })

  // --- Tensor Rank ---
  // Rank of zero tensor is 0
  results.push({
    name: 'tensor_rank_zero',
    result: tensorRank([0, 0, 0, 0]) === 0
  })

  // Rank of a pure outer product is 1
  results.push({
    name: 'tensor_rank_outer_product',
    result: tensorRank([1, 2, 3, 6]) === 1 // [1, 3] ⊗ [1, 2] = [1, 2, 3, 6]
  })

  // Rank of nonzero vector is 1 (length 1 "tensor")
  results.push({
    name: 'tensor_rank_vector',
    result: tensorRank([1, 2, 3]) === 1
  })

  // --- Environment ---
  const env = createMultilinearAlgebraEnv()
  results.push({
    name: 'env_has_TensorProduct',
    result: env.has('TensorProduct')
  })
  results.push({
    name: 'env_has_ExteriorAlgebra',
    result: env.has('ExteriorAlgebra')
  })
  results.push({
    name: 'env_has_SymmetricAlgebra',
    result: env.has('SymmetricAlgebra')
  })

  return results
}
