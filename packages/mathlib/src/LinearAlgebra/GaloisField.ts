/**
 * Linear Algebra: Galois Field Linear Algebra
 * Finite field arithmetic GF(p) and GF(p^n), matrix operations over finite fields.
 * Inspired by mathlib4's LinearAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createGaloisFieldEnv(): Environment {
  const env = Environment.empty()
  env.axiom('GaloisField', eSort(lvlSucc(lvlZero)))
  env.axiom('FieldExtension', eSort(lvlSucc(lvlZero)))
  env.axiom('FiniteFieldMatrix', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// GF(p) Arithmetic
// ---------------------------------------------------------------------------

/**
 * Create a GF(p) context with all arithmetic operations bound to the given prime.
 */
export function createGF(p: number) {
  if (p < 2 || !isPrime(p)) {
    throw new Error(`p must be a prime number, got ${p}`)
  }
  return {
    p,
    add: (a: number, b: number) => gfAdd(a, b, p),
    sub: (a: number, b: number) => gfSub(a, b, p),
    mul: (a: number, b: number) => gfMul(a, b, p),
    div: (a: number, b: number) => gfDiv(a, b, p),
    inv: (a: number) => gfInv(a, p),
    pow: (a: number, e: number) => gfPow(a, e, p),
    neg: (a: number) => ((-a) % p + p) % p,
  }
}

function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i * i <= n; i += 2) {
    if (n % i === 0) return false
  }
  return true
}

function mod(a: number, p: number): number {
  return ((a % p) + p) % p
}

/** Add in GF(p) */
export function gfAdd(a: number, b: number, p: number): number {
  return mod(a + b, p)
}

/** Subtract in GF(p) */
export function gfSub(a: number, b: number, p: number): number {
  return mod(a - b, p)
}

/** Multiply in GF(p) */
export function gfMul(a: number, b: number, p: number): number {
  return mod(a * b, p)
}

/** Divide in GF(p): a * b^{-1} */
export function gfDiv(a: number, b: number, p: number): number {
  return gfMul(a, gfInv(b, p), p)
}

/** Multiplicative inverse in GF(p) using Fermat's little theorem: a^{p-2} mod p */
export function gfInv(a: number, p: number): number {
  if (mod(a, p) === 0) throw new Error('Cannot invert 0 in GF(p)')
  return gfPow(a, p - 2, p)
}

/** Exponentiation in GF(p) */
export function gfPow(a: number, e: number, p: number): number {
  if (e < 0) return gfPow(gfInv(a, p), -e, p)
  a = mod(a, p)
  let result = 1
  let base = a
  while (e > 0) {
    if (e % 2 === 1) result = mod(result * base, p)
    base = mod(base * base, p)
    e = Math.floor(e / 2)
  }
  return result
}

/**
 * Evaluate polynomial with coefficients [a0, a1, ..., an] at x in GF(p).
 * poly(x) = a0 + a1*x + a2*x^2 + ... + an*x^n
 */
export function gfPoly(coeffs: number[], x: number, p: number): number {
  let result = 0
  let xp = 1 // x^0 = 1
  for (let i = 0; i < coeffs.length; i++) {
    result = gfAdd(result, gfMul(coeffs[i], xp, p), p)
    xp = gfMul(xp, x, p)
  }
  return result
}

// ---------------------------------------------------------------------------
// Matrix operations over GF(p)
// ---------------------------------------------------------------------------

export type GFMatrix = number[][]

function gfMatZero(m: number, n: number): GFMatrix {
  return Array.from({ length: m }, () => Array(n).fill(0))
}

function gfMatIdentity(n: number, p: number): GFMatrix {
  const M = gfMatZero(n, n)
  for (let i = 0; i < n; i++) M[i][i] = 1
  return M
}

/** Matrix addition in GF(p) */
export function gfMatrixAdd(A: GFMatrix, B: GFMatrix, p: number): GFMatrix {
  return A.map((row, i) => row.map((val, j) => gfAdd(val, B[i][j], p)))
}

/** Matrix multiplication in GF(p) */
export function gfMatrixMul(A: GFMatrix, B: GFMatrix, p: number): GFMatrix {
  const m = A.length
  const n = B[0].length
  const k = B.length
  const C = gfMatZero(m, n)
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let l = 0; l < k; l++) {
        sum = gfAdd(sum, gfMul(A[i][l], B[l][j], p), p)
      }
      C[i][j] = sum
    }
  }
  return C
}

/** Matrix inverse in GF(p) using Gauss-Jordan elimination */
export function gfMatrixInv(A: GFMatrix, p: number): GFMatrix {
  const n = A.length
  // Augment with identity
  const aug = A.map((row, i) => [...row.map(v => mod(v, p)), ...Array(n).fill(0).map((_, j) => i === j ? 1 : 0)])

  for (let col = 0; col < n; col++) {
    // Find pivot
    let pivotRow = -1
    for (let row = col; row < n; row++) {
      if (aug[row][col] !== 0) {
        pivotRow = row
        break
      }
    }
    if (pivotRow === -1) throw new Error('Matrix is not invertible over GF(p)')

    // Swap
    if (pivotRow !== col) {
      [aug[col], aug[pivotRow]] = [aug[pivotRow], aug[col]]
    }

    // Scale pivot row
    const invPivot = gfInv(aug[col][col], p)
    for (let j = 0; j < 2 * n; j++) {
      aug[col][j] = gfMul(aug[col][j], invPivot, p)
    }

    // Eliminate
    for (let row = 0; row < n; row++) {
      if (row === col) continue
      const factor = aug[row][col]
      for (let j = 0; j < 2 * n; j++) {
        aug[row][j] = gfSub(aug[row][j], gfMul(factor, aug[col][j], p), p)
      }
    }
  }

  return aug.map(row => row.slice(n))
}

/** Determinant in GF(p) */
export function gfDeterminant(A: GFMatrix, p: number): number {
  const n = A.length
  const M = A.map(row => row.map(v => mod(v, p)))
  let det = 1

  for (let col = 0; col < n; col++) {
    // Find pivot
    let pivotRow = -1
    for (let row = col; row < n; row++) {
      if (M[row][col] !== 0) {
        pivotRow = row
        break
      }
    }
    if (pivotRow === -1) return 0

    if (pivotRow !== col) {
      [M[col], M[pivotRow]] = [M[pivotRow], M[col]]
      det = gfSub(0, det, p) // Swap changes sign
    }

    det = gfMul(det, M[col][col], p)
    const invPivot = gfInv(M[col][col], p)

    for (let row = col + 1; row < n; row++) {
      if (M[row][col] === 0) continue
      const factor = gfMul(M[row][col], invPivot, p)
      for (let j = col; j < n; j++) {
        M[row][j] = gfSub(M[row][j], gfMul(factor, M[col][j], p), p)
      }
    }
  }
  return det
}

/** Rank of a matrix in GF(p) */
export function gfRank(A: GFMatrix, p: number): number {
  const m = A.length
  const n = A[0].length
  const M = A.map(row => row.map(v => mod(v, p)))
  let rank = 0

  for (let col = 0; col < n && rank < m; col++) {
    let pivotRow = -1
    for (let row = rank; row < m; row++) {
      if (M[row][col] !== 0) {
        pivotRow = row
        break
      }
    }
    if (pivotRow === -1) continue

    if (pivotRow !== rank) {
      [M[rank], M[pivotRow]] = [M[pivotRow], M[rank]]
    }

    const invPivot = gfInv(M[rank][col], p)
    for (let row = rank + 1; row < m; row++) {
      if (M[row][col] === 0) continue
      const factor = gfMul(M[row][col], invPivot, p)
      for (let j = col; j < n; j++) {
        M[row][j] = gfSub(M[row][j], gfMul(factor, M[rank][j], p), p)
      }
    }
    rank++
  }
  return rank
}

/** Solve Ax = b in GF(p) */
export function gfSolve(A: GFMatrix, b: number[], p: number): number[] {
  const n = A.length
  // Augment
  const aug = A.map((row, i) => [...row.map(v => mod(v, p)), mod(b[i], p)])

  for (let col = 0; col < n; col++) {
    let pivotRow = -1
    for (let row = col; row < n; row++) {
      if (aug[row][col] !== 0) {
        pivotRow = row
        break
      }
    }
    if (pivotRow === -1) throw new Error('System has no unique solution')

    if (pivotRow !== col) {
      [aug[col], aug[pivotRow]] = [aug[pivotRow], aug[col]]
    }

    const invPivot = gfInv(aug[col][col], p)
    for (let j = 0; j <= n; j++) {
      aug[col][j] = gfMul(aug[col][j], invPivot, p)
    }

    for (let row = 0; row < n; row++) {
      if (row === col) continue
      const factor = aug[row][col]
      for (let j = 0; j <= n; j++) {
        aug[row][j] = gfSub(aug[row][j], gfMul(factor, aug[col][j], p), p)
      }
    }
  }

  return aug.map(row => row[n])
}

/**
 * Compute eigenvalues in GF(p) by exhaustive search.
 * Returns list of eigenvalues (with multiplicity).
 */
export function gfEigenvalues(A: GFMatrix, p: number): number[] {
  const n = A.length
  const charPoly = gfCharacteristicPoly(A, p)
  const eigenvalues: number[] = []

  // Find roots of characteristic polynomial in GF(p)
  for (let x = 0; x < p; x++) {
    if (gfPoly(charPoly, x, p) === 0) {
      eigenvalues.push(x)
    }
  }
  return eigenvalues
}

/**
 * Characteristic polynomial of A in GF(p).
 * Computes det(xI - A) directly using cofactor expansion with polynomial entries.
 * Returns coefficients [c0, c1, ..., cn] where p(x) = c0 + c1*x + ... + cn*x^n.
 * cn = 1 (monic).
 */
export function gfCharacteristicPoly(A: GFMatrix, p: number): number[] {
  const n = A.length

  if (n === 0) return [1]
  if (n === 1) {
    // det(x - a00) = -a00 + x => coeffs [-a00, 1]
    return [mod(-A[0][0], p), 1]
  }
  if (n === 2) {
    // det(xI - A) = (x - a00)(x - a11) - a01*a10
    //             = x^2 - (a00+a11)*x + (a00*a11 - a01*a10)
    const trace = gfAdd(mod(A[0][0], p), mod(A[1][1], p), p)
    const det = gfSub(gfMul(mod(A[0][0], p), mod(A[1][1], p), p),
                       gfMul(mod(A[0][1], p), mod(A[1][0], p), p), p)
    return [det, gfSub(0, trace, p), 1]
  }

  // General case: use cofactor expansion along first row of (xI - A)
  // Polynomials represented as coefficient arrays [c0, c1, ...]
  // Polynomial arithmetic mod p
  function polyAdd(a: number[], b: number[]): number[] {
    const len = Math.max(a.length, b.length)
    const result: number[] = Array(len).fill(0)
    for (let i = 0; i < a.length; i++) result[i] = gfAdd(result[i], a[i], p)
    for (let i = 0; i < b.length; i++) result[i] = gfAdd(result[i], b[i], p)
    return result
  }

  function polySub(a: number[], b: number[]): number[] {
    const len = Math.max(a.length, b.length)
    const result: number[] = Array(len).fill(0)
    for (let i = 0; i < a.length; i++) result[i] = gfAdd(result[i], a[i], p)
    for (let i = 0; i < b.length; i++) result[i] = gfSub(result[i], b[i], p)
    return result
  }

  function polyMul(a: number[], b: number[]): number[] {
    if (a.length === 0 || b.length === 0) return [0]
    const result: number[] = Array(a.length + b.length - 1).fill(0)
    for (let i = 0; i < a.length; i++)
      for (let j = 0; j < b.length; j++)
        result[i + j] = gfAdd(result[i + j], gfMul(a[i], b[j], p), p)
    return result
  }

  function polyScale(s: number, a: number[]): number[] {
    return a.map(c => gfMul(s, c, p))
  }

  // Minor: matrix with row i and column j removed
  function minor(mat: GFMatrix, row: number, col: number): GFMatrix {
    return mat.filter((_, i) => i !== row).map(r => r.filter((_, j) => j !== col))
  }

  // Recursive determinant using polynomial cofactor expansion
  // For matrix (xI - A), entry (i,j) is:
  //   x - A[i][i] if i == j (polynomial [-A[i][i], 1])
  //   -A[i][j] if i != j (polynomial [mod(-A[i][j], p)])
  function charDet(mat: GFMatrix): number[] {
    const sz = mat.length
    if (sz === 1) {
      // Entry is x - mat[0][0] if diagonal, or -mat[0][0]
      // Since we're computing det(xI - A), we need the original A indices
      // Simpler: just use numerical values with polynomial entries
      // Actually let's use a different approach for general case
      return [mod(-mat[0][0], p), 1] // x - a
    }
    if (sz === 2) {
      // (x-a)(x-d) - bc where a=mat[0][0], b=-mat[0][1], c=-mat[1][0], d=mat[1][1]
      const a_poly: number[] = [mod(-mat[0][0], p), 1] // x - a
      const d_poly: number[] = [mod(-mat[1][1], p), 1] // x - d
      const bc = gfMul(mod(-mat[0][1], p), mod(-mat[1][0], p), p) // b*c constant
      return polySub(polyMul(a_poly, d_poly), [bc])
    }

    // Expand along first row
    let result: number[] = [0]
    for (let j = 0; j < sz; j++) {
      const min = minor(mat, 0, j)
      const subDet = charDet(min)
      // Entry (0,j) of (xI - mat):
      if (j === 0) {
        // x - mat[0][0]
        const entry: number[] = [mod(-mat[0][j], p), 1]
        const term = polyMul(entry, subDet)
        result = polyAdd(result, term)
      } else {
        // -mat[0][j]
        const entry: number[] = [mod(-mat[0][j], p)]
        const sign = j % 2 === 0 ? 1 : -1
        const term = polyScale(mod(sign, p), polyMul(entry, subDet))
        result = polyAdd(result, term)
      }
    }
    return result
  }

  // For n >= 3, compute characteristic polynomial via Faddeev-LeVerrier
  // which is more numerically stable in finite fields
  // Newton's identities: s_k = tr(A^k)
  // c_n = 1
  // c_{n-k} = -1/k * sum_{i=0}^{k-1} c_{n-i} * s_{k-i}
  // where s_j = tr(A^j)

  // Compute powers of A and their traces
  const traces: number[] = [n % p] // tr(I) = n (since we compute tr of (A^0) = tr(I))
  let Ak = gfMatIdentity(n, p)
  for (let k = 1; k <= n; k++) {
    Ak = gfMatrixMul(A, Ak, p) // A^k
    let tr = 0
    for (let i = 0; i < n; i++) tr = gfAdd(tr, Ak[i][i], p)
    traces.push(tr)
  }

  // Characteristic polynomial: det(xI - A) = sum_{k=0}^{n} c_k x^k
  // where c_n = 1, and c_{n-k} = -1/k * sum_{j=1}^{k} c_{n-k+j} * s_j
  // s_j = tr(A^j)
  const c: number[] = Array(n + 1).fill(0)
  c[n] = 1 // Leading coefficient

  for (let k = 1; k <= n; k++) {
    let sum = 0
    for (let j = 1; j <= k; j++) {
      sum = gfAdd(sum, gfMul(c[n - k + j], traces[j], p), p)
    }
    const invK = gfInv(k, p)
    c[n - k] = gfMul(gfSub(0, sum, p), invK, p)
  }

  return c
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runGaloisFieldTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const p = 7

  // Theorem: a + 0 = a in GF(p)
  results.push({
    name: 'gf_add_zero',
    result: gfAdd(3, 0, p) === 3
  })

  // Theorem: a * 1 = a in GF(p)
  results.push({
    name: 'gf_mul_one',
    result: gfMul(5, 1, p) === 5
  })

  // Theorem: a * a^{-1} = 1 in GF(p)
  results.push({
    name: 'gf_mul_inv',
    result: gfMul(3, gfInv(3, p), p) === 1
  })

  // Theorem: a^{p-1} = 1 for a != 0 (Fermat's little theorem)
  results.push({
    name: 'fermat_little',
    result: gfPow(3, p - 1, p) === 1 && gfPow(5, p - 1, p) === 1
  })

  // Theorem: GF(p) subtraction is inverse of addition
  results.push({
    name: 'gf_sub_inv_add',
    result: gfSub(gfAdd(3, 5, p), 5, p) === 3
  })

  // Theorem: Matrix A * I = A in GF(p)
  const A = [[1, 2], [3, 4]]
  const I2 = gfMatIdentity(2, p)
  const AI = gfMatrixMul(A, I2, p)
  results.push({
    name: 'gf_mat_mul_identity',
    result: AI.every((row, i) => row.every((val, j) => val === mod(A[i][j], p)))
  })

  // Theorem: Determinant of identity is 1
  results.push({
    name: 'gf_det_identity',
    result: gfDeterminant(gfMatIdentity(3, p), p) === 1
  })

  // Theorem: A * A^{-1} = I in GF(p)
  const B: GFMatrix = [[1, 1], [0, 1]]
  const Binv = gfMatrixInv(B, p)
  const BI = gfMatrixMul(B, Binv, p)
  results.push({
    name: 'gf_mat_inv_correct',
    result: BI[0][0] === 1 && BI[0][1] === 0 && BI[1][0] === 0 && BI[1][1] === 1
  })

  // Theorem: det(A*B) = det(A)*det(B) in GF(p)
  const C: GFMatrix = [[2, 0], [0, 3]]
  const D: GFMatrix = [[1, 1], [1, 0]]
  const detCD = gfMul(gfDeterminant(C, p), gfDeterminant(D, p), p)
  const detCD2 = gfDeterminant(gfMatrixMul(C, D, p), p)
  results.push({
    name: 'gf_det_mul',
    result: detCD === detCD2
  })

  // Theorem: gfRank of identity is n
  results.push({
    name: 'gf_rank_identity',
    result: gfRank(gfMatIdentity(3, p), p) === 3
  })

  // Theorem: gfSolve works for simple system
  // [[1,0],[0,1]] * x = [3,5] => x = [3,5]
  const x = gfSolve([[1, 0], [0, 1]], [3, 5], p)
  results.push({
    name: 'gf_solve_identity',
    result: x[0] === 3 && x[1] === 5
  })

  // Theorem: gfSolve for non-trivial system in GF(7)
  // x + 2y = 3, 3x + y = 4
  const sol = gfSolve([[1, 2], [3, 1]], [3, 4], 7)
  // Verify: 1*sol[0] + 2*sol[1] = 3 and 3*sol[0] + sol[1] = 4 mod 7
  results.push({
    name: 'gf_solve_verify',
    result: gfAdd(gfMul(1, sol[0], 7), gfMul(2, sol[1], 7), 7) === 3 &&
            gfAdd(gfMul(3, sol[0], 7), gfMul(1, sol[1], 7), 7) === 4
  })

  // Theorem: createGF works
  const gf = createGF(5)
  results.push({
    name: 'create_gf',
    result: gf.add(2, 3) === 0 && gf.mul(2, 3) === 1 && gf.inv(2) === 3
  })

  // Theorem: gfPoly evaluates correctly
  // p(x) = x^2 + 1 at x=2 in GF(5) = 4+1 = 0
  results.push({
    name: 'gf_poly_eval',
    result: gfPoly([1, 0, 1], 2, 5) === 0
  })

  return results
}
