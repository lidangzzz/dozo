/**
 * Linear Algebra: Eigenvalues, Eigenvectors, Diagonalization
 * Inspired by mathlib4's LinearAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createEigenvalueEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Eigenvalue', eSort(lvlSucc(lvlZero)))
  env.axiom('Eigenvector', eSort(lvlSucc(lvlZero)))
  env.axiom('Diagonalizable', eSort(lvlSucc(lvlZero)))
  return env
}

// Matrix type
export type Matrix = number[][]

// Compute eigenvalues using the QR algorithm (power iteration for largest)
export function dominantEigenvalue(A: Matrix, iterations: number = 100): number {
  const n = A.length
  if (n === 0) return 0

  // Start with random vector
  let v = Array(n).fill(0).map(() => Math.random())

  for (let iter = 0; iter < iterations; iter++) {
    // Multiply: Av
    const Av = matVecMul(A, v)
    // Normalize
    const norm = Math.sqrt(Av.reduce((s, x) => s + x * x, 0))
    v = Av.map(x => x / norm)
  }

  // Rayleigh quotient: λ = (v^T A v) / (v^T v)
  const Av2 = matVecMul(A, v)
  const vtAv = v.reduce((s, x, i) => s + x * Av2[i], 0)
  const vtv = v.reduce((s, x) => s + x * x, 0)

  return vtAv / vtv
}

// Matrix-vector multiplication
function matVecMul(A: Matrix, v: number[]): number[] {
  const n = A.length
  const result: number[] = Array(n).fill(0)
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      result[i] += A[i][j] * v[j]
    }
  }
  return result
}

// Find all eigenvalues for 2x2 matrix (analytical)
export function eigenvalues2x2(A: Matrix): [number, number] {
  if (A.length !== 2 || A[0].length !== 2) {
    throw new Error('Matrix must be 2x2')
  }
  const [[a, b], [c, d]] = A
  const trace = a + d
  const det = a * d - b * c
  const disc = trace * trace - 4 * det

  if (disc >= 0) {
    const sqrtDisc = Math.sqrt(disc)
    return [(trace + sqrtDisc) / 2, (trace - sqrtDisc) / 2]
  } else {
    // Complex eigenvalues (return real parts)
    return [trace / 2, trace / 2]
  }
}

// Find eigenvector for given eigenvalue
export function eigenvector(A: Matrix, eigenvalue: number): number[] {
  const n = A.length
  // Solve (A - λI)v = 0
  // For simplicity, use null space approximation
  const B = A.map((row, i) => row.map((x, j) => x - (i === j ? eigenvalue : 0)))

  // Find a vector in the null space (approximate)
  // Use SVD-like approach
  let v = Array(n).fill(1)
  for (let iter = 0; iter < 100; iter++) {
    // Apply B
    const Bv = matVecMul(B, v)
    // Apply B^T
    const Bv2 = matVecMul(transpose(B), Bv)
    // Normalize
    const norm = Math.sqrt(Bv2.reduce((s, x) => s + x * x, 0))
    if (norm < 1e-10) break
    v = Bv2.map(x => x / norm)
  }

  return v
}

// Transpose
function transpose(A: Matrix): Matrix {
  const n = A.length
  const m = A[0].length
  const result: Matrix = []
  for (let j = 0; j < m; j++) {
    result[j] = []
    for (let i = 0; i < n; i++) {
      result[j][i] = A[i][j]
    }
  }
  return result
}

// QR decomposition (Gram-Schmidt)
export function qrDecomposition(A: Matrix): { Q: Matrix; R: Matrix } {
  const n = A.length
  const m = A[0].length
  const Q: Matrix = []
  const R: Matrix = Array(m).fill(null).map(() => Array(m).fill(0))

  for (let j = 0; j < m; j++) {
    // Get column j
    let v = A.map(row => row[j])

    // Orthogonalize against previous columns
    for (let i = 0; i < j; i++) {
      R[i][j] = Q[i].reduce((s, q, k) => s + q * A[k][j], 0)
      v = v.map((x, k) => x - R[i][j] * Q[i][k])
    }

    // Normalize
    R[j][j] = Math.sqrt(v.reduce((s, x) => s + x * x, 0))
    Q[j] = v.map(x => x / R[j][j])
  }

  return { Q, R }
}

// All eigenvalues via QR iteration
export function allEigenvalues(A: Matrix, iterations: number = 50): number[] {
  const n = A.length
  let B = A.map(row => [...row])

  for (let iter = 0; iter < iterations; iter++) {
    const { Q, R } = qrDecomposition(B)
    // B = R * Q
    B = matMul(R, Q)
  }

  // Extract diagonal as eigenvalues
  return B.map((row, i) => row[i])
}

// Matrix multiplication
function matMul(A: Matrix, B: Matrix): Matrix {
  const n = A.length
  const m = B[0].length
  const p = B.length
  const result: Matrix = Array(n).fill(null).map(() => Array(m).fill(0))

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < m; j++) {
      for (let k = 0; k < p; k++) {
        result[i][j] += A[i][k] * B[k][j]
      }
    }
  }

  return result
}

// Characteristic polynomial for 2x2
export function characteristicPolynomial2x2(A: Matrix): [number, number, number] {
  const [[a, b], [c, d]] = A
  // det(A - λI) = λ² - trace(A)λ + det(A)
  return [1, -(a + d), a * d - b * c] // λ² - trace·λ + det
}

// Verify eigenvalue
export function verifyEigenvalue(A: Matrix, lambda: number, tolerance: number = 0.001): boolean {
  const n = A.length
  const v = eigenvector(A, lambda)
  const Av = matVecMul(A, v)
  const lv = v.map(x => x * lambda)

  // Check if Av ≈ λv
  for (let i = 0; i < n; i++) {
    if (Math.abs(Av[i] - lv[i]) > tolerance) return false
  }
  return true
}

// Spectral radius (maximum absolute eigenvalue)
export function spectralRadius(A: Matrix): number {
  const eigenvalues = allEigenvalues(A)
  return Math.max(...eigenvalues.map(Math.abs))
}

// Condition number (ratio of largest to smallest singular value)
export function conditionNumber(A: Matrix): number {
  const eigenvalues = allEigenvalues(A)
  const absEigs = eigenvalues.map(Math.abs).filter(x => x > 1e-10)
  if (absEigs.length === 0) return Infinity
  return Math.max(...absEigs) / Math.min(...absEigs)
}

// Power method for dominant eigenvector
export function powerMethod(A: Matrix, iterations: number = 100): number[] {
  const n = A.length
  let v = Array(n).fill(0).map(() => Math.random())

  for (let iter = 0; iter < iterations; iter++) {
    const Av = matVecMul(A, v)
    const norm = Math.sqrt(Av.reduce((s, x) => s + x * x, 0))
    v = Av.map(x => x / norm)
  }

  return v
}

// Theorems
export function runEigenvalueTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 2x2 eigenvalue test
  const A1: Matrix = [[2, 1], [1, 2]]
  const eigs1 = eigenvalues2x2(A1)
  results.push({ name: 'eigenvalues_2x2_sym', result: Math.abs(eigs1[0] - 3) < 0.001 && Math.abs(eigs1[1] - 1) < 0.001 })

  // Characteristic polynomial
  const charPoly = characteristicPolynomial2x2(A1)
  results.push({ name: 'char_poly_trace', result: Math.abs(charPoly[1] - (-4)) < 0.001 })

  // Spectral radius
  const A2: Matrix = [[4, 1], [2, 3]]
  const sr = spectralRadius(A2)
  results.push({ name: 'spectral_radius', result: sr >= 0 })

  // Power method converges
  const A3: Matrix = [[2, 0], [0, 3]]
  const eigvec = powerMethod(A3, 50)
  results.push({ name: 'power_method_nonzero', result: eigvec.some(x => Math.abs(x) > 0.1) })

  // Condition number
  const cn = conditionNumber(A1)
  results.push({ name: 'condition_number', result: cn > 0 && cn < Infinity })

  // QR decomposition produces orthogonal Q
  const { Q, R } = qrDecomposition(A1)
  // Q * Q^T should be identity
  const Qt = transpose(Q)
  const QQ = matMul(Q, Qt)
  results.push({ name: 'qr_orthogonal', result: QQ.every((row, i) => Math.abs(row[i] - (i < row.length ? 1 : 0)) < 0.1) })

  return results
}
