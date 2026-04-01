/**
 * Lie Groups: Lie groups, Lie algebras, exponential map, representation theory.
 * Inspired by mathlib4's Geometry.Manifold.LieGroup.*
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

export function createLieGroupsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LieGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('LieAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('ExponentialMap', eSort(lvlSucc(lvlZero)))
  env.axiom('AdjointRepresentation', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Matrix Lie Groups
// ============================================================================

/**
 * A matrix Lie group is a closed subgroup of GL(n, R)
 */

/**
 * General Linear Group GL(n, R): invertible matrices
 */
export function isGL(g: number[][], tolerance: number = 1e-10): boolean {
  return Math.abs(determinant(g)) > tolerance
}

/**
 * Special Linear Group SL(n, R): matrices with det = 1
 */
export function isSL(g: number[][], tolerance: number = 1e-10): boolean {
  return Math.abs(determinant(g) - 1) < tolerance
}

/**
 * Orthogonal Group O(n): matrices with A^T A = I
 */
export function isOrthogonal(g: number[][], tolerance: number = 1e-10): boolean {
  const n = g.length
  const gt = transpose(g)
  const gtg = matMul(gt, g)
  const I = identity(n)

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (Math.abs(gtg[i][j] - I[i][j]) > tolerance) return false
    }
  }
  return true
}

/**
 * Special Orthogonal Group SO(n): orthogonal with det = 1
 */
export function isSO(g: number[][], tolerance: number = 1e-10): boolean {
  return isOrthogonal(g, tolerance) && determinant(g) > 0
}

/**
 * Unitary Group U(n): matrices with A* A = I (for complex, simplified to real)
 */
export function isUnitary(g: number[][], tolerance: number = 1e-10): boolean {
  return isOrthogonal(g, tolerance)
}

/**
 * Special Unitary Group SU(n): unitary with det = 1
 */
export function isSU(g: number[][], tolerance: number = 1e-10): boolean {
  return isUnitary(g, tolerance) && Math.abs(determinant(g) - 1) < tolerance
}

// ============================================================================
// Lie Algebras
// ============================================================================

/**
 * Lie algebra element (skew-symmetric for SO(n), trace-zero for SL(n))
 */

/**
 * Check if matrix is in so(n) (skew-symmetric)
 */
export function isSkewSymmetric(X: number[][], tolerance: number = 1e-10): boolean {
  const n = X.length
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (Math.abs(X[i][j] + X[j][i]) > tolerance) return false
    }
  }
  return true
}

/**
 * Check if matrix is in sl(n) (trace zero)
 */
export function isTraceZero(X: number[][], tolerance: number = 1e-10): boolean {
  return Math.abs(trace(X)) < tolerance
}

/**
 * Lie bracket: [X, Y] = XY - YX
 */
export function lieBracket(X: number[][], Y: number[][]): number[][] {
  const XY = matMul(X, Y)
  const YX = matMul(Y, X)
  return matSub(XY, YX)
}

/**
 * Jacobi identity: [X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0
 */
export function verifyJacobiIdentity(X: number[][], Y: number[][], Z: number[][], tolerance: number = 1e-8): boolean {
  const term1 = lieBracket(X, lieBracket(Y, Z))
  const term2 = lieBracket(Y, lieBracket(Z, X))
  const term3 = lieBracket(Z, lieBracket(X, Y))
  const sum = matAdd(matAdd(term1, term2), term3)

  for (let i = 0; i < sum.length; i++) {
    for (let j = 0; j < sum[i].length; j++) {
      if (Math.abs(sum[i][j]) > tolerance) return false
    }
  }
  return true
}

// ============================================================================
// Exponential Map
// ============================================================================

/**
 * Matrix exponential via Taylor series
 * exp(X) = I + X + X²/2! + X³/3! + ...
 */
export function matrixExponential(X: number[][], terms: number = 20): number[][] {
  const n = X.length
  let result = identity(n)
  let Xk = identity(n)
  let factorial = 1

  for (let k = 1; k <= terms; k++) {
    factorial *= k
    Xk = matMul(Xk, X)
    result = matAdd(result, matScale(1 / factorial, Xk))
  }

  return result
}

/**
 * Matrix logarithm (for matrices close to identity)
 */
export function matrixLogarithm(A: number[][], terms: number = 20, tolerance: number = 1e-10): number[][] | null {
  const n = A.length
  const I = identity(n)

  // Check that A is close to identity
  const diff = matSub(A, I)
  let maxDiff = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      maxDiff = Math.max(maxDiff, Math.abs(diff[i][j]))
    }
  }
  if (maxDiff > 0.5) return null // Not close enough to identity

  // log(A) = (A-I) - (A-I)²/2 + (A-I)³/3 - ...
  let result = zero(n)
  let Ak = diff
  for (let k = 1; k <= terms; k++) {
    const sign = k % 2 === 1 ? 1 : -1
    result = matAdd(result, matScale(sign / k, Ak))
    Ak = matMul(Ak, diff)
  }

  return result
}

/**
 * Verify exp: so(n) → SO(n)
 */
export function verifyExpMapSoToSO(X: number[][], tolerance: number = 0.01): boolean {
  if (!isSkewSymmetric(X)) return false
  const expX = matrixExponential(X)
  return isSO(expX, tolerance)
}

/**
 * Verify exp: sl(n) → SL(n)
 */
export function verifyExpMapSlToSL(X: number[][], tolerance: number = 0.01): boolean {
  if (!isTraceZero(X)) return false
  const expX = matrixExponential(X)
  return isSL(expX, tolerance)
}

// ============================================================================
// Adjoint Representation
// ============================================================================

/**
 * Adjoint action: Ad(g)X = g X g^{-1}
 */
export function adjointAction(g: number[][], X: number[][]): number[][] {
  const gInv = matrixInverse(g)
  if (!gInv) throw new Error('Matrix not invertible')
  return matMul(matMul(g, X), gInv)
}

/**
 * Adjoint representation of the Lie algebra: ad(X)Y = [X, Y]
 */
export function adjointAlgebraAction(X: number[][], Y: number[][]): number[][] {
  return lieBracket(X, Y)
}

/**
 * Verify Ad(exp(X)) = exp(ad(X))
 */
export function verifyAdjointExponential(X: number[][], Y: number[][], tolerance: number = 0.1): boolean {
  const expX = matrixExponential(X)
  const adXY = lieBracket(X, Y)

  // Ad(exp(X))Y = exp(X) Y exp(-X)
  const left = adjointAction(expX, Y)

  // exp(ad(X))(Y) ≈ Y + [X,Y] + [X,[X,Y]]/2! + ...
  let right = Y
  let adkY = Y
  let factorial = 1
  for (let k = 1; k <= 10; k++) {
    adkY = lieBracket(X, adkY)
    factorial *= k
    right = matAdd(right, matScale(1 / factorial, adkY))
  }

  for (let i = 0; i < left.length; i++) {
    for (let j = 0; j < left[i].length; j++) {
      if (Math.abs(left[i][j] - right[i][j]) > tolerance) return false
    }
  }
  return true
}

// ============================================================================
// Killing Form
// ============================================================================

/**
 * Killing form: B(X, Y) = tr(ad(X) ad(Y))
 * Simplified for so(3): B(X, Y) = 2 tr(XY) for skew-symmetric
 */
export function killingForm(X: number[][], Y: number[][]): number {
  const XY = matMul(X, Y)
  return 2 * trace(XY) // For so(3) and similar
}

/**
 * Check if Killing form is negative definite (semisimple compact Lie algebra)
 */
export function isNegativeDefiniteKilling(basis: number[][][], tolerance: number = 1e-8): boolean {
  for (const X of basis) {
    const B = killingForm(X, X)
    if (B > tolerance) return false
  }
  return true
}

// ============================================================================
// Helper Functions
// ============================================================================

function determinant(m: number[][]): number {
  const n = m.length
  if (n === 1) return m[0][0]
  if (n === 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const minor = m.slice(1).map(row => [...row.slice(0, j), ...row.slice(j + 1)])
    det += Math.pow(-1, j) * m[0][j] * determinant(minor)
  }
  return det
}

function trace(m: number[][]): number {
  return m.reduce((sum, row, i) => sum + row[i], 0)
}

function transpose(m: number[][]): number[][] {
  return m[0].map((_, j) => m.map(row => row[j]))
}

function matMul(A: number[][], B: number[][]): number[][] {
  const n = A.length
  return Array(n).fill(0).map((_, i) =>
    Array(n).fill(0).map((_, j) => {
      let sum = 0
      for (let k = 0; k < n; k++) sum += A[i][k] * B[k][j]
      return sum
    })
  )
}

function matAdd(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((a, j) => a + B[i][j]))
}

function matSub(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((a, j) => a - B[i][j]))
}

function matScale(s: number, A: number[][]): number[][] {
  return A.map(row => row.map(a => s * a))
}

function identity(n: number): number[][] {
  return Array(n).fill(0).map((_, i) => Array(n).fill(0).map((_, j) => i === j ? 1 : 0))
}

function zero(n: number): number[][] {
  return Array(n).fill(0).map(() => Array(n).fill(0))
}

function matrixInverse(m: number[][]): number[][] | null {
  const n = m.length
  const det = determinant(m)
  if (Math.abs(det) < 1e-10) return null

  // For 2x2: [[a,b],[c,d]]^(-1) = (1/det) [[d,-b],[-c,a]]
  if (n === 2) {
    return [
      [m[1][1] / det, -m[0][1] / det],
      [-m[1][0] / det, m[0][0] / det]
    ]
  }

  // For larger: use adjugate
  const cofactors = Array(n).fill(0).map((_, i) =>
    Array(n).fill(0).map((_, j) => {
      const minor = m.filter((_, ri) => ri !== i).map(row => row.filter((_, ci) => ci !== j))
      return Math.pow(-1, i + j) * determinant(minor)
    })
  )
  const adjugate = transpose(cofactors)
  return adjugate.map(row => row.map(x => x / det))
}

// ============================================================================
// Theorems
// ============================================================================

export function runLieGroupsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Identity is in SO(n)
  {
    const I = identity(3)
    results.push({
      name: 'identity_in_SO',
      result: isSO(I)
    })
  }

  // 2. Skew-symmetric check
  {
    const X = [[0, -1, 0], [1, 0, -1], [0, 1, 0]]
    results.push({
      name: 'skew_symmetric',
      result: isSkewSymmetric(X)
    })
  }

  // 3. Lie bracket is skew-symmetric
  {
    const X = [[0, 1], [-1, 0]]
    const Y = [[0, 2], [-2, 0]]
    const XY = lieBracket(X, Y)
    const YX = lieBracket(Y, X)
    results.push({
      name: 'lie_bracket_skew',
      result: matricesEqual(matScale(-1, XY), YX)
    })
  }

  // 4. Jacobi identity
  {
    const X = [[0, 1, 0], [-1, 0, 0], [0, 0, 0]]
    const Y = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]
    const Z = [[0, 0, 0], [0, 0, 1], [0, -1, 0]]
    results.push({
      name: 'jacobi_identity',
      result: verifyJacobiIdentity(X, Y, Z)
    })
  }

  // 5. Exponential of zero is identity
  {
    const O = zero(2)
    const expO = matrixExponential(O)
    results.push({
      name: 'exp_zero_identity',
      result: matricesEqual(expO, identity(2))
    })
  }

  // 6. exp: so(2) → SO(2)
  {
    const X = [[0, -0.5], [0.5, 0]] // Small skew-symmetric
    results.push({
      name: 'exp_so_to_SO',
      result: verifyExpMapSoToSO(X, 0.01)
    })
  }

  // 7. Rotation matrix is in SO(2)
  {
    const theta = Math.PI / 4
    const R = [[Math.cos(theta), -Math.sin(theta)], [Math.sin(theta), Math.cos(theta)]]
    results.push({
      name: 'rotation_in_SO',
      result: isSO(R)
    })
  }

  // 8. Adjoint preserves Lie bracket
  {
    const g = [[1, 0], [0, 1]] // Identity
    const X = [[0, 1], [-1, 0]]
    const Y = [[0, 2], [-2, 0]]
    const Ad_g_X = adjointAction(g, X)
    const Ad_g_Y = adjointAction(g, Y)
    const bracket_Ad = lieBracket(Ad_g_X, Ad_g_Y)
    const Ad_bracket = adjointAction(g, lieBracket(X, Y))
    results.push({
      name: 'adjoint_preserves_bracket',
      result: matricesEqual(bracket_Ad, Ad_bracket)
    })
  }

  // 9. Killing form is bilinear
  {
    const X = [[0, 1], [-1, 0]]
    const Y = [[0, 2], [-2, 0]]
    const B_XY = killingForm(X, Y)
    // B(X, 2Y) should equal 2*B(X, Y)
    const B_X2Y = killingForm(X, matScale(2, Y))
    results.push({
      name: 'killing_bilinear',
      result: Math.abs(B_X2Y - 2 * B_XY) < 1e-8
    })
  }

  // 10. Negative definite Killing form for so(3)
  {
    const e1 = [[0, 0, 0], [0, 0, -1], [0, 1, 0]]
    const e2 = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]
    const e3 = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]
    results.push({
      name: 'killing_negative_definite',
      result: isNegativeDefiniteKilling([e1, e2, e3])
    })
  }

  // 11. Trace zero matrices form sl(n)
  {
    const X = [[1, 0], [0, -1]]
    results.push({
      name: 'trace_zero_sl',
      result: isTraceZero(X)
    })
  }

  // 12. Environment check
  {
    const env = createLieGroupsEnv()
    results.push({
      name: 'env_has_LieGroup',
      result: env.has('LieGroup') && env.has('LieAlgebra') && env.has('ExponentialMap')
    })
  }

  return results
}

function matricesEqual(A: number[][], B: number[][], tolerance: number = 1e-10): boolean {
  for (let i = 0; i < A.length; i++) {
    for (let j = 0; j < A[i].length; j++) {
      if (Math.abs(A[i][j] - B[i][j]) > tolerance) return false
    }
  }
  return true
}
