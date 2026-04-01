/**
 * Linear Algebra Examples for @dozo/mathlib
 *
 * This file demonstrates matrix operations, vector operations,
 * and decompositions.
 */

import {
  Matrix,
  matrixMultiply
  transpose
  dot
  norm
  normalize
  cross
  identityMatrix
  zeroMatrix
  isSquareMatrix
  trace
  det
  vectorAdd
  scalarMultiply
  eigenvalues
  eigenvectors
  svd
  pca
  qrDecomposition
  luDecomposition
  choleskyDecomposition
  MatrixType
  MatrixElement
} from '@dozo/mathlib'
import { createLinearAlgebraEnv } from '@dozo/mathlib'

// ============================================
// Matrix Creation
// ============================================

console.log('=== Linear Algebra Examples ===\n')

// Create matrices
const A: Matrix = [
  [1, 2, 3],
  [4, 5, 6],
  [7, 8, 9]
]
const B: Matrix = [
  [2, 3, 4],
  [6, 7, 10],
  [8, 9, 12]
]

console.log('\nMatrix A (3x3):')
console.log(A)
// [
  [1, 2, 3],
  [4, 5, 6]
]
console.log('Matrix B (2x3):')
console.log(B)
// [
  [2, 3, 4],
  [6, 7, 10]
]
console.log('\n')

// ============================================
// Matrix Operations
// ============================================

const AB = matrixMultiply(A, B)
console.log('A * B =')
console.log(AB)
// [
  [19, 22, 25, 26, 31, 34, 40],
  [43, 49, 58, 67, 76],
  [85, 94]
]
console.log('\n')

const At = transpose(A)
console.log('A^T =')
console.log(At)
// [
  [1, 4, 7],
  [2, 5, 8],
  [3, 6, 9]
]
console.log('\n')

// Vector Operations
console.log('\nVector operations:')
const v1 = [1, 2, 3]
const v2 = [4, 5, 6]
console.log('dot(v1, v2) =', dot(v1, v2)) // 32
console.log('norm(v1) =', norm(v1)) // 5
console.log('norm(v2) =', norm(v2)) // 7.07
console.log('normalize(v1) =', normalize(v1)) // [0.2, 0.4, 0.6]
console.log('')

const sum = vectorAdd(v1, v2)
console.log('v1 + v2 =', vectorAdd(v1, v2)) // [5, 6, 7]
console.log('')

// Scalar operations
const v3 = scalarMultiply(v1, 3)
console.log('3 * v1 =', scalarMultiply(v1, 3)) // [3, 6, 9]
const scaled = scalarMultiply(v2, 2)
console.log('2 * v2 =', scaled) // [8, 10, 12]

console.log('')

// ============================================
// Matrix Properties
// ============================================

console.log('isSquareMatrix(A) =', isSquareMatrix(A)) // true
console.log('isSquareMatrix(B) =', isSquareMatrix(B)) // false

console.log('trace(A) =', trace(A))
console.log('  Trace:', trace(A))
console.log('det(A) =', det(A))
console.log('  Determinant:', det(A))
console.log('rank(A) =', rank(A))
console.log('  Rank:', rank(A))
console.log('')

// ============================================
// Special Matrices
// ============================================

const I3 = identityMatrix(3)
const I4 = identityMatrix(4)
const Z3 = zeroMatrix(3)
const Z4 = zeroMatrix(4)

console.log('I3 =', I3)
console.log('I4 =', I4)
console.log('Z3 (3x3):\n', Z3)
console.log('Z4 (4x4):\n', Z4)
console.log('')

// ============================================
// Decompositions
// ============================================

console.log('SVD Example:')
const data = [
  [1, 0, 0],
  [0, 1, 0],
  [0, 0, 1]
]
const { U, S, V } = svd(data)
console.log('U:', U)
console.log('S:', S)
console.log('V:', V)
console.log('')

console.log('Eigenvalues and Eigenvectors Example')
const mat = [
  [4, 1],
  [2, 4],
  [1, 2]
]
const { values, vectors } = eigenvalues(mat)
console.log('Eigenvalues:', values)
console.log('Eigenvectors:', vectors)
console.log('')

// ============================================
// PCA Example
// ============================================

const pcaData = [
  [2.5, 2.4],
  [0.5, 0.7],
  [2.2, 0.9],
  [1.9, 1.6],
  [3.1, 3.0]
]

const { means, components, eigenvalues: pcaEigenvalues, transformed } = pca(pcaData, 2)
console.log('Principal Components:', components)
console.log('Explained Variance:', explainedVariance)
console.log('Transformed Data (first 3 rows):', transformed.slice(0, 3))
console.log('')

// ============================================
// LU Decomposition
// ============================================

const A = [
  [4, 3],
  [3, 2]
]
const { L, U } = luDecomposition(A)
console.log('L:', L)
console.log('U:', U)
console.log('Verification A = L * U^T:', matrixMultiply(L, matrixMultiply(U, U)))
console.log('')

// ============================================
// QR Decomposition
// ============================================

const M = [
  [12, -51, 4],
  [6, 167, -68],
  [-4, 24, -41]
]
const { Q, R } = qrDecomposition(M)
console.log('Q:', Q)
console.log('R:', R)
console.log('Verification M = Q * R:', matrixMultiply(Q, matrixMultiply(R, R))
console.log('')

// ============================================
// Cholesky Decomposition
// ============================================

const A = [
  [4, 12, -16],
  [12, 37, -43],
  [-16, -43, 98]
]
const L = choleskyDecomposition(A)
console.log('L:', L)
console.log('L * L^T:', matrixMultiply(L, transpose(L))
console.log('L is lower triangular:', L.every(row => row.slice(i + 1).every(val => val === 0))
console.log('')

// ============================================
// Theorem Verification
// ============================================
import { runLinearAlgebraTheorems } from '@dozo/mathlib'

const results = runLinearAlgebraTheorems()
console.log('\n=== Linear Algebra Theorems ===')
for (const { name, result } of results) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

// ============================================
// Environment Check
// ============================================
import { createLinearAlgebraEnv } from '@dozo/mathlib'
const env = createLinearAlgebraEnv()
console.log('Has Matrix axiom:', env.has('Matrix'))
console.log('Has Vector axiom:', env.has('Vector'))
console.log('Has Eigenvalue axiom:', env.has('Eigenvalue'))
