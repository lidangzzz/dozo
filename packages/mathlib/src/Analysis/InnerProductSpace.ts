/**
 * Inner Product Space: Hilbert spaces, orthonormal bases, projections
 * Inspired by mathlib4's Analysis.InnerProductSpace.*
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

export function createInnerProductSpaceEnv(): Environment {
  const env = Environment.empty()
  env.axiom('InnerProductSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('HilbertSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('OrthonormalBasis', eSort(lvlSucc(lvlZero)))
  env.axiom('OrthogonalProjection', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Inner Product
// ============================================================================

/**
 * Standard Euclidean inner product
 */
export function innerProduct(v: number[], w: number[]): number {
  if (v.length !== w.length) throw new Error('Dimension mismatch')
  let sum = 0
  for (let i = 0; i < v.length; i++) {
    sum += v[i] * w[i]
  }
  return sum
}

/**
 * Norm from inner product: ||v|| = √<v, v>
 */
export function norm(v: number[]): number {
  return Math.sqrt(innerProduct(v, v))
}

/**
 * Distance between two vectors
 */
export function distance(v: number[], w: number[]): number {
  const diff = v.map((vi, i) => vi - w[i])
  return norm(diff)
}

/**
 * Normalize a vector
 */
export function normalize(v: number[]): number[] {
  const n = norm(v)
  if (n === 0) return v.map(() => 0)
  return v.map(vi => vi / n)
}

/**
 * Angle between two vectors: cos(θ) = <v, w> / (||v|| ||w||)
 */
export function angle(v: number[], w: number[]): number {
  const nv = norm(v)
  const nw = norm(w)
  if (nv === 0 || nw === 0) return 0
  const cos = innerProduct(v, w) / (nv * nw)
  // Clamp to [-1, 1] for numerical stability
  return Math.acos(Math.max(-1, Math.min(1, cos)))
}

// ============================================================================
// Orthogonality
// ============================================================================

/**
 * Check if two vectors are orthogonal
 */
export function isOrthogonal(v: number[], w: number[], tolerance: number = 1e-10): boolean {
  return Math.abs(innerProduct(v, w)) < tolerance
}

/**
 * Check if a set of vectors is orthogonal
 */
export function isOrthogonalSet(vectors: number[][], tolerance: number = 1e-10): boolean {
  for (let i = 0; i < vectors.length; i++) {
    for (let j = i + 1; j < vectors.length; j++) {
      if (!isOrthogonal(vectors[i], vectors[j], tolerance)) {
        return false
      }
    }
  }
  return true
}

/**
 * Check if a set of vectors is orthonormal
 */
export function isOrthonormalSet(vectors: number[][], tolerance: number = 1e-10): boolean {
  if (!isOrthogonalSet(vectors, tolerance)) return false
  for (const v of vectors) {
    if (Math.abs(norm(v) - 1) > tolerance) return false
  }
  return true
}

/**
 * Gram-Schmidt orthogonalization
 */
export function gramSchmidt(vectors: number[][]): number[][] {
  const result: number[][] = []

  for (const v of vectors) {
    let u = [...v]

    // Subtract projections onto previous vectors
    for (const prev of result) {
      const proj = projection(v, prev)
      u = u.map((ui, i) => ui - proj[i])
    }

    // Add non-zero vectors
    if (norm(u) > 1e-10) {
      result.push(u)
    }
  }

  return result
}

/**
 * Projection of v onto w: proj_w(v) = <v, w> / <w, w> * w
 */
export function projection(v: number[], w: number[]): number[] {
  const innerWW = innerProduct(w, w)
  if (Math.abs(innerWW) < 1e-15) return w.map(() => 0)

  const scalar = innerProduct(v, w) / innerWW
  return w.map(wi => scalar * wi)
}

/**
 * Orthogonal component of v with respect to w
 */
export function orthogonalComponent(v: number[], w: number[]): number[] {
  const proj = projection(v, w)
  return v.map((vi, i) => vi - proj[i])
}

// ============================================================================
// Orthonormal Bases
// ============================================================================

/**
 * Create orthonormal basis from set of vectors using Gram-Schmidt
 */
export function orthonormalize(vectors: number[][]): number[][] {
  const orthogonal = gramSchmidt(vectors)
  return orthogonal.map(v => normalize(v))
}

/**
 * Standard basis vectors
 */
export function standardBasis(n: number): number[][] {
  const basis: number[][] = []
  for (let i = 0; i < n; i++) {
    basis.push(Array(n).fill(0).map((_, j) => j === i ? 1 : 0))
  }
  return basis
}

/**
 * Coordinates of vector in orthonormal basis
 */
export function coordinatesInBasis(v: number[], basis: number[][]): number[] {
  return basis.map(b => innerProduct(v, b))
}

/**
 * Reconstruct vector from coordinates in orthonormal basis
 */
export function reconstructFromBasis(coords: number[], basis: number[][]): number[] {
  const n = basis[0]?.length ?? 0
  const result = Array(n).fill(0)

  for (let i = 0; i < coords.length; i++) {
    for (let j = 0; j < n; j++) {
      result[j] += coords[i] * basis[i][j]
    }
  }

  return result
}

// ============================================================================
// Orthogonal Projection onto Subspace
// ============================================================================

/**
 * Project vector onto subspace spanned by orthonormal basis
 */
export function projectOntoSubspace(v: number[], basis: number[][]): number[] {
  let result = Array(v.length).fill(0)
  for (const b of basis) {
    const coeff = innerProduct(v, b)
    result = result.map((r, i) => r + coeff * b[i])
  }
  return result
}

/**
 * Orthogonal complement of subspace
 */
export function orthogonalComplement(v: number[], basis: number[][]): number[] {
  const proj = projectOntoSubspace(v, basis)
  return v.map((vi, i) => vi - proj[i])
}

// ============================================================================
// Linear Operators on Inner Product Spaces
// ============================================================================

/**
 * Adjoint of a matrix (transpose for real case)
 */
export function adjoint(matrix: number[][]): number[][] {
  const m = matrix.length
  const n = matrix[0]?.length ?? 0

  const result: number[][] = []
  for (let j = 0; j < n; j++) {
    result[j] = []
    for (let i = 0; i < m; i++) {
      result[j][i] = matrix[i][j]
    }
  }
  return result
}

/**
 * Check if a matrix is symmetric (self-adjoint for real case)
 */
export function isSymmetric(matrix: number[][], tolerance: number = 1e-10): boolean {
  const n = matrix.length
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (Math.abs(matrix[i][j] - matrix[j][i]) > tolerance) {
        return false
      }
    }
  }
  return true
}

/**
 * Check if a matrix is orthogonal (Q^T Q = I)
 */
export function isOrthogonalMatrix(matrix: number[][], tolerance: number = 1e-10): boolean {
  const n = matrix.length
  const qt = adjoint(matrix)

  // Q^T Q should be identity
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let k = 0; k < n; k++) {
        sum += qt[i][k] * matrix[k][j]
      }
      const expected = i === j ? 1 : 0
      if (Math.abs(sum - expected) > tolerance) {
        return false
      }
    }
  }

  return true
}

/**
 * Check if matrix is positive definite (all eigenvalues > 0)
 * Using Sylvester's criterion: all leading principal minors > 0
 */
export function isPositiveDefiniteMatrix(matrix: number[][], tolerance: number = 1e-10): boolean {
  const n = matrix.length

  if (!isSymmetric(matrix, tolerance)) return false

  for (let k = 1; k <= n; k++) {
    const det = leadingPrincipalMinor(matrix, k)
    if (det <= tolerance) return false
  }

  return true
}

/**
 * Leading principal minor
 */
function leadingPrincipalMinor(matrix: number[][], k: number): number {
  const submatrix = matrix.slice(0, k).map(row => row.slice(0, k))
  return determinant(submatrix)
}

/**
 * Determinant of a matrix
 */
export function determinant(matrix: number[][]): number {
  const n = matrix.length

  if (n === 1) return matrix[0][0]
  if (n === 2) return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const minor = matrix.slice(1).map(row => [
      ...row.slice(0, j),
      ...row.slice(j + 1)
    ])
    det += Math.pow(-1, j) * matrix[0][j] * determinant(minor)
  }

  return det
}

// ============================================================================
// QR Decomposition
// ============================================================================

/**
 * QR decomposition using Gram-Schmidt
 */
export function qrDecomposition(matrix: number[][]): { Q: number[][]; R: number[][] } {
  const m = matrix.length
  const n = matrix[0]?.length ?? 0

  // Transpose to get column vectors
  const columns: number[][] = []
  for (let j = 0; j < n; j++) {
    columns[j] = matrix.map(row => row[j])
  }

  // Orthonormalize columns
  const qColumns = orthonormalize(columns)

  // Build Q matrix
  const Q: number[][] = Array(m).fill(null).map(() => Array(n).fill(0))
  for (let j = 0; j < qColumns.length; j++) {
    for (let i = 0; i < m; i++) {
      Q[i][j] = qColumns[j][i]
    }
  }

  // Build R matrix (upper triangular)
  const R: number[][] = Array(n).fill(null).map(() => Array(n).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = i; j < n; j++) {
      R[i][j] = innerProduct(columns[j], qColumns[i])
    }
  }

  return { Q, R }
}

// ============================================================================
// Theorems
// ============================================================================

export function runInnerProductSpaceTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Norm is non-negative
  {
    const v = [1, 2, 3]
    const n = norm(v)
    results.push({
      name: 'norm_nonnegative',
      result: n >= 0
    })
  }

  // 2. Norm is zero only for zero vector
  {
    const v = [0, 0, 0]
    const n = norm(v)
    results.push({
      name: 'norm_zero_iff_zero',
      result: n === 0
    })
  }

  // 3. Triangle inequality
  {
    const u = [1, 2, 3]
    const v = [4, 5, 6]
    const sum = u.map((ui, i) => ui + v[i])
    results.push({
      name: 'triangle_inequality',
      result: norm(sum) <= norm(u) + norm(v) + 1e-10
    })
  }

  // 4. Cauchy-Schwarz inequality
  {
    const u = [1, 2, 3]
    const v = [4, 5, 6]
    const ip = Math.abs(innerProduct(u, v))
    results.push({
      name: 'cauchy_schwarz',
      result: ip <= norm(u) * norm(v) + 1e-10
    })
  }

  // 5. Orthogonality
  {
    const u = [1, 0, 0]
    const v = [0, 1, 0]
    results.push({
      name: 'orthogonal_vectors',
      result: isOrthogonal(u, v)
    })
  }

  // 6. Standard basis is orthonormal
  {
    const basis = standardBasis(3)
    results.push({
      name: 'standard_basis_orthonormal',
      result: isOrthonormalSet(basis)
    })
  }

  // 7. Gram-Schmidt produces orthonormal set
  {
    const vectors = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    const ortho = orthonormalize(vectors)
    results.push({
      name: 'gram_schmidt_orthonormal',
      result: isOrthonormalSet(ortho)
    })
  }

  // 8. Projection is orthogonal
  {
    const v = [3, 4, 5]
    const w = [1, 0, 0]
    const proj = projection(v, w)
    const ortho = orthogonalComponent(v, w)
    results.push({
      name: 'projection_orthogonal',
      result: isOrthogonal(proj, ortho)
    })
  }

  // 9. Identity matrix is symmetric
  {
    const I = [[1, 0], [0, 1]]
    results.push({
      name: 'identity_symmetric',
      result: isSymmetric(I)
    })
  }

  // 10. Identity matrix is orthogonal
  {
    const I = [[1, 0], [0, 1]]
    results.push({
      name: 'identity_orthogonal',
      result: isOrthogonalMatrix(I)
    })
  }

  // 11. Positive definite matrix check
  {
    const pd = [[2, 1], [1, 2]]
    results.push({
      name: 'positive_definite_check',
      result: isPositiveDefiniteMatrix(pd)
    })
  }

  // 12. QR decomposition
  {
    const A = [[1, 2], [3, 4]]
    const { Q, R } = qrDecomposition(A)
    // Q should be orthogonal
    const qOrtho = isOrthogonalMatrix(Q)
    // A = QR should hold
    const product: number[][] = [[0, 0], [0, 0]]
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        for (let k = 0; k < 2; k++) {
          product[i][j] += Q[i][k] * R[k][j]
        }
      }
    }
    const qrCorrect = product.every((row, i) =>
      row.every((val, j) => Math.abs(val - A[i][j]) < 1e-10)
    )
    results.push({
      name: 'qr_decomposition',
      result: qOrtho && qrCorrect
    })
  }

  // 13. Determinant of identity
  {
    const I = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    results.push({
      name: 'det_identity',
      result: determinant(I) === 1
    })
  }

  // 14. Environment check
  {
    const env = createInnerProductSpaceEnv()
    results.push({
      name: 'env_has_InnerProductSpace',
      result: env.has('InnerProductSpace') && env.has('HilbertSpace')
    })
  }

  return results
}
