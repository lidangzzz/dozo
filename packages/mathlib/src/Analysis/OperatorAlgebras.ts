/**
 * Operator Algebras: C*-algebras, von Neumann algebras, spectral theory.
 * Inspired by mathlib4's Analysis.OperatorAlgebras.*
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

export function createOperatorAlgebrasEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CStarAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('VonNeumannAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('HilbertSpace', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// C*-Algebra Elements (Finite-dimensional: matrices)
// ============================================================================

/**
 * In finite dimensions, C*-algebra elements are matrices.
 * We represent them as square matrices with adjoint operation.
 */

/**
 * Matrix operations
 */
export function matMul(A: number[][], B: number[][]): number[][] {
  const n = A.length
  const m = B[0].length
  const k = B.length
  const C: number[][] = Array(n).fill(null).map(() => Array(m).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < m; j++) {
      for (let l = 0; l < k; l++) {
        C[i][j] += A[i][l] * B[l][j]
      }
    }
  }
  return C
}

export function matAdd(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((a, j) => a + B[i][j]))
}

export function matScale(s: number, A: number[][]): number[][] {
  return A.map(row => row.map(a => s * a))
}

export function matTranspose(A: number[][]): number[][] {
  const n = A.length
  const m = A[0].length
  return Array(m).fill(null).map((_, j) => Array(n).fill(null).map((_, i) => A[i][j]))
}

export function matConjugateTranspose(A: number[][]): number[][] {
  return matTranspose(A) // For real matrices, conjugate = identity
}

export function matIdentity(n: number): number[][] {
  return Array(n).fill(null).map((_, i) => Array(n).fill(null).map((_, j) => i === j ? 1 : 0))
}

export function matTrace(A: number[][]): number {
  return A.reduce((sum, row, i) => sum + row[i], 0)
}

/**
 * Frobenius norm: ||A||_F = sqrt(Σ |a_ij|²)
 */
export function frobeniusNorm(A: number[][]): number {
  return Math.sqrt(A.reduce((sum, row) => sum + row.reduce((s, a) => s + a * a, 0), 0))
}

/**
 * Operator norm (largest singular value, approximated).
 */
export function operatorNorm(A: number[][], nIter: number = 100): number {
  const n = A.length
  // Power method for largest singular value
  let v: number[] = Array(n).fill(1 / Math.sqrt(n))

  for (let iter = 0; iter < nIter; iter++) {
    // w = A * v
    const w: number[] = Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        w[i] += A[i][j] * v[j]
      }
    }
    const norm = Math.sqrt(w.reduce((s, x) => s + x * x, 0))
    if (norm < 1e-15) return 0
    v = w.map(x => x / norm)
  }

  // Compute Rayleigh quotient: v^T A^T A v
  const AtA = matMul(matTranspose(A), A)
  let maxEig = 0
  for (let i = 0; i < n; i++) {
    let sum = 0
    for (let j = 0; j < n; j++) {
      sum += AtA[i][j] * v[j]
    }
    maxEig += v[i] * sum
  }
  return Math.sqrt(Math.max(0, maxEig))
}

// ============================================================================
// C*-Algebra Axioms
// ============================================================================

/**
 * Verify C*-identity: ||A* A|| = ||A||²
 */
export function verifyCStarIdentity(A: number[][]): boolean {
  const AsA = matMul(matConjugateTranspose(A), A)
  const lhs = operatorNorm(AsA)
  const rhs = operatorNorm(A)
  const rhsSquared = rhs * rhs
  return Math.abs(lhs - rhsSquared) / Math.max(1, Math.abs(lhs)) < 0.1
}

/**
 * Verify involution: (A*)* = A
 */
export function verifyInvolution(A: number[][]): boolean {
  const As = matConjugateTranspose(A)
  const Ass = matConjugateTranspose(As)
  return frobeniusNorm(matAdd(Ass, matScale(-1, A))) < 1e-10
}

/**
 * Verify involution is anti-multiplicative: (AB)* = B*A*
 */
export function verifyAntiMultiplicative(A: number[][], B: number[][]): boolean {
  const ABs = matConjugateTranspose(matMul(A, B))
  const BsAs = matMul(matConjugateTranspose(B), matConjugateTranspose(A))
  return frobeniusNorm(matAdd(ABs, matScale(-1, BsAs))) < 1e-10
}

// ============================================================================
// Positive Elements
// ============================================================================

/**
 * Check if a matrix is positive semi-definite.
 * A matrix is PSD iff all eigenvalues are non-negative.
 */
export function isPositiveSemiDefinite(A: number[][], tol: number = 1e-8): boolean {
  // Check symmetric
  const n = A.length
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (Math.abs(A[i][j] - A[j][i]) > tol) return false
    }
  }

  // Check eigenvalues via characteristic polynomial of 2x2
  if (n === 2) {
    const tr = A[0][0] + A[1][1]
    const det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    const disc = tr * tr - 4 * det
    if (disc < -tol) return tr > -tol // Both eigenvalues are tr/2
    const lambda1 = (tr + Math.sqrt(Math.max(0, disc))) / 2
    const lambda2 = (tr - Math.sqrt(Math.max(0, disc))) / 2
    return lambda1 > -tol && lambda2 > -tol
  }

  // For larger: check that v^T A v >= 0 for random vectors
  for (let trial = 0; trial < 100; trial++) {
    const v: number[] = Array(n).fill(0).map(() => Math.random() - 0.5)
    let vAv = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        vAv += v[i] * A[i][j] * v[j]
      }
    }
    if (vAv < -tol) return false
  }
  return true
}

/**
 * Compute A*A (positive element in C*-algebra)
 */
export function positiveElement(A: number[][]): number[][] {
  return matMul(matConjugateTranspose(A), A)
}

// ============================================================================
// Spectrum
// ============================================================================

/**
 * Compute eigenvalues of a 2x2 matrix.
 */
export function eigenvalues2x2(A: number[][]): number[] {
  const tr = A[0][0] + A[1][1]
  const det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
  const disc = tr * tr - 4 * det
  if (disc < 0) return [tr / 2, tr / 2] // Complex eigenvalues
  const sqrtDisc = Math.sqrt(disc)
  return [(tr + sqrtDisc) / 2, (tr - sqrtDisc) / 2]
}

/**
 * Spectral radius: max |λ_i|
 */
export function spectralRadius(A: number[][]): number {
  if (A.length === 2) {
    const eigs = eigenvalues2x2(A)
    return Math.max(...eigs.map(Math.abs))
  }
  return operatorNorm(A) // Approximation for larger matrices
}

// ============================================================================
// Functional Calculus
// ============================================================================

/**
 * Apply a function to a matrix via functional calculus.
 * For a diagonalizable matrix A = PDP^{-1}, f(A) = Pf(D)P^{-1}
 * Simplified for 2x2 symmetric matrices.
 */
export function functionalCalculus(
  A: number[][],
  f: (x: number) => number
): number[][] {
  const n = A.length
  if (n === 2) {
    const eigs = eigenvalues2x2(A)
    // For symmetric 2x2, use spectral decomposition
    const [lambda1, lambda2] = eigs

    // Compute eigenvectors
    let v1: number[], v2: number[]
    if (Math.abs(A[0][1]) > 1e-10) {
      v1 = [A[0][1], lambda1 - A[0][0]]
      v2 = [A[0][1], lambda2 - A[0][0]]
    } else {
      v1 = [1, 0]
      v2 = [0, 1]
    }

    // Normalize
    const n1 = Math.sqrt(v1[0] * v1[0] + v1[1] * v1[1])
    const n2 = Math.sqrt(v2[0] * v2[0] + v2[1] * v2[1])
    v1 = v1.map(x => x / n1)
    v2 = v2.map(x => x / n2)

    // f(A) = f(λ1) v1 v1^T + f(λ2) v2 v2^T (for symmetric)
    const fA = Array(2).fill(null).map(() => Array(2).fill(0))
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        fA[i][j] = f(lambda1) * v1[i] * v1[j] + f(lambda2) * v2[i] * v2[j]
      }
    }
    return fA
  }

  // Fallback: identity scaled
  return matScale(f(1), matIdentity(n))
}

// ============================================================================
// Theorems
// ============================================================================

export function runOperatorAlgebrasTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Matrix operations
  {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [7, 8]]
    const AB = matMul(A, B)
    results.push({
      name: 'mat_mul_correct',
      result: AB[0][0] === 19 && AB[0][1] === 22 && AB[1][0] === 43 && AB[1][1] === 50
    })
  }

  // 2. Identity element
  {
    const I = matIdentity(3)
    results.push({
      name: 'identity_trace',
      result: Math.abs(matTrace(I) - 3) < 1e-10
    })
  }

  // 3. Frobenius norm
  {
    const A = [[3, 4], [0, 0]]
    results.push({
      name: 'frobenius_norm',
      result: Math.abs(frobeniusNorm(A) - 5) < 1e-10
    })
  }

  // 4. Involution
  {
    const A = [[1, 2], [3, 4]]
    results.push({
      name: 'involution',
      result: verifyInvolution(A)
    })
  }

  // 5. Anti-multiplicative
  {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [7, 8]]
    results.push({
      name: 'anti_multiplicative',
      result: verifyAntiMultiplicative(A, B)
    })
  }

  // 6. C*-identity
  {
    const A = [[1, 2], [3, 4]]
    results.push({
      name: 'c_star_identity',
      result: verifyCStarIdentity(A)
    })
  }

  // 7. Positive element
  {
    const A = [[1, 2], [3, 4]]
    const AsA = positiveElement(A)
    results.push({
      name: 'positive_element_is_psd',
      result: isPositiveSemiDefinite(AsA)
    })
  }

  // 8. Eigenvalues of 2x2
  {
    const A = [[2, 1], [1, 2]]
    const eigs = eigenvalues2x2(A)
    results.push({
      name: 'eigenvalues_2x2',
      result: Math.abs(eigs[0] - 3) < 1e-8 && Math.abs(eigs[1] - 1) < 1e-8
    })
  }

  // 9. Spectral radius
  {
    const A = [[2, 1], [1, 2]]
    const sr = spectralRadius(A)
    results.push({
      name: 'spectral_radius',
      result: Math.abs(sr - 3) < 1e-8
    })
  }

  // 10. Functional calculus: sqrt of identity = identity
  {
    const I = [[1, 0], [0, 1]]
    const sqrtI = functionalCalculus(I, Math.sqrt)
    results.push({
      name: 'functional_calc_sqrt_identity',
      result: Math.abs(sqrtI[0][0] - 1) < 1e-8 && Math.abs(sqrtI[1][1] - 1) < 1e-8
    })
  }

  // 11. Operator norm
  {
    const A = [[3, 0], [0, 4]]
    const norm = operatorNorm(A)
    results.push({
      name: 'operator_norm_diagonal',
      result: Math.abs(norm - 4) < 0.1
    })
  }

  // 12. Environment check
  {
    const env = createOperatorAlgebrasEnv()
    results.push({
      name: 'env_has_CStarAlgebra',
      result: env.has('CStarAlgebra') && env.has('VonNeumannAlgebra') && env.has('HilbertSpace')
    })
  }

  return results
}
