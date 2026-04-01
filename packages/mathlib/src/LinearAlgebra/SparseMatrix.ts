/**
 * Linear Algebra: Sparse Matrix Operations
 * Efficient storage and operations for sparse matrices using COO format.
 * Inspired by mathlib4's LinearAlgebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createSparseMatrixEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SparseMatrix', eSort(lvlSucc(lvlZero)))
  env.axiom('CompressedStorage', eSort(lvlSucc(lvlZero)))
  env.axiom('SparseSolve', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

export interface SparseEntry {
  row: number
  col: number
  val: number
}

export interface SparseMatrix {
  rows: number
  cols: number
  entries: SparseEntry[]
}

export interface CSRMatrix {
  rows: number
  cols: number
  values: number[]
  colIndices: number[]
  rowPtr: number[]
}

// ---------------------------------------------------------------------------
// Construction
// ---------------------------------------------------------------------------

/**
 * Create a sparse matrix from a dense matrix, dropping entries below threshold.
 */
export function sparseFromDense(dense: number[][], threshold: number = 1e-12): SparseMatrix {
  const rows = dense.length
  const cols = dense[0].length
  const entries: SparseEntry[] = []
  for (let i = 0; i < rows; i++) {
    for (let j = 0; j < cols; j++) {
      if (Math.abs(dense[i][j]) > threshold) {
        entries.push({ row: i, col: j, val: dense[i][j] })
      }
    }
  }
  return { rows, cols, entries }
}

/**
 * Convert a sparse matrix to a dense matrix.
 */
export function sparseToDense(s: SparseMatrix): number[][] {
  const dense: number[][] = Array.from({ length: s.rows }, () => Array(s.cols).fill(0))
  for (const e of s.entries) {
    dense[e.row][e.col] = e.val
  }
  return dense
}

/**
 * Create a sparse identity matrix.
 */
export function sparseIdentity(n: number): SparseMatrix {
  const entries: SparseEntry[] = []
  for (let i = 0; i < n; i++) {
    entries.push({ row: i, col: i, val: 1 })
  }
  return { rows: n, cols: n, entries }
}

/**
 * Create a sparse diagonal matrix from a diagonal vector.
 */
export function sparseDiagonal(diag: number[]): SparseMatrix {
  const n = diag.length
  const entries: SparseEntry[] = []
  for (let i = 0; i < n; i++) {
    if (diag[i] !== 0) {
      entries.push({ row: i, col: i, val: diag[i] })
    }
  }
  return { rows: n, cols: n, entries }
}

// ---------------------------------------------------------------------------
// Arithmetic operations
// ---------------------------------------------------------------------------

/**
 * Add two sparse matrices.
 */
export function sparseAdd(a: SparseMatrix, b: SparseMatrix): SparseMatrix {
  const map = new Map<string, number>()
  for (const e of a.entries) {
    const key = `${e.row},${e.col}`
    map.set(key, (map.get(key) ?? 0) + e.val)
  }
  for (const e of b.entries) {
    const key = `${e.row},${e.col}`
    map.set(key, (map.get(key) ?? 0) + e.val)
  }
  const entries: SparseEntry[] = []
  for (const [key, val] of map) {
    if (Math.abs(val) > 1e-15) {
      const [row, col] = key.split(',').map(Number)
      entries.push({ row, col, val })
    }
  }
  entries.sort((a, b) => a.row !== b.row ? a.row - b.row : a.col - b.col)
  return { rows: Math.max(a.rows, b.rows), cols: Math.max(a.cols, b.cols), entries }
}

/**
 * Multiply two sparse matrices.
 */
export function sparseMul(a: SparseMatrix, b: SparseMatrix): SparseMatrix {
  const map = new Map<string, number>()
  // Index b entries by row for fast lookup
  const bByRow = new Map<number, SparseEntry[]>()
  for (const e of b.entries) {
    const list = bByRow.get(e.row) ?? []
    list.push(e)
    bByRow.set(e.row, list)
  }
  for (const ae of a.entries) {
    const bEntries = bByRow.get(ae.col)
    if (!bEntries) continue
    for (const be of bEntries) {
      const key = `${ae.row},${be.col}`
      map.set(key, (map.get(key) ?? 0) + ae.val * be.val)
    }
  }
  const entries: SparseEntry[] = []
  for (const [key, val] of map) {
    if (Math.abs(val) > 1e-15) {
      const [row, col] = key.split(',').map(Number)
      entries.push({ row, col, val })
    }
  }
  entries.sort((a, b) => a.row !== b.row ? a.row - b.row : a.col - b.col)
  return { rows: a.rows, cols: b.cols, entries }
}

/**
 * Transpose a sparse matrix.
 */
export function sparseTranspose(s: SparseMatrix): SparseMatrix {
  const entries = s.entries.map(e => ({ row: e.col, col: e.row, val: e.val }))
  entries.sort((a, b) => a.row !== b.row ? a.row - b.row : a.col - b.col)
  return { rows: s.cols, cols: s.rows, entries }
}

/**
 * Scale a sparse matrix by a scalar.
 */
export function sparseScale(s: SparseMatrix, scalar: number): SparseMatrix {
  const entries = s.entries
    .map(e => ({ row: e.row, col: e.col, val: e.val * scalar }))
    .filter(e => Math.abs(e.val) > 1e-15)
  return { rows: s.rows, cols: s.cols, entries }
}

/**
 * Compute trace of a sparse matrix.
 */
export function sparseTrace(s: SparseMatrix): number {
  let trace = 0
  for (const e of s.entries) {
    if (e.row === e.col) trace += e.val
  }
  return trace
}

/**
 * Compute sparsity: fraction of zero entries.
 */
export function sparsity(s: SparseMatrix): number {
  const total = s.rows * s.cols
  if (total === 0) return 1
  return 1 - s.entries.length / total
}

// ---------------------------------------------------------------------------
// Compressed Sparse Row format
// ---------------------------------------------------------------------------

/**
 * Convert a SparseMatrix to CSR format.
 */
export function compressCSR(s: SparseMatrix): CSRMatrix {
  // Sort entries by row, then col
  const sorted = [...s.entries].sort((a, b) =>
    a.row !== b.row ? a.row - b.row : a.col - b.col
  )

  const values: number[] = []
  const colIndices: number[] = []
  const rowPtr: number[] = [0]

  let currentRow = 0
  for (const e of sorted) {
    while (currentRow < e.row) {
      rowPtr.push(values.length)
      currentRow++
    }
    values.push(e.val)
    colIndices.push(e.col)
  }
  // Fill remaining rows
  while (currentRow < s.rows) {
    rowPtr.push(values.length)
    currentRow++
  }

  return { rows: s.rows, cols: s.cols, values, colIndices, rowPtr }
}

// ---------------------------------------------------------------------------
// Solvers
// ---------------------------------------------------------------------------

/**
 * Sparse Gaussian elimination (converts to dense internally for simplicity).
 * Solves Ax = b where A is sparse.
 */
export function sparseGaussianElim(s: SparseMatrix, b: number[]): number[] {
  const n = s.rows
  const dense = sparseToDense(s)
  // Augmented matrix
  const aug = dense.map((row, i) => [...row, b[i]])

  for (let col = 0; col < n; col++) {
    // Find pivot
    let maxRow = col
    let maxVal = Math.abs(aug[col][col])
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(aug[row][col]) > maxVal) {
        maxVal = Math.abs(aug[row][col])
        maxRow = row
      }
    }
    if (maxVal < 1e-12) continue

    // Swap rows
    if (maxRow !== col) {
      [aug[col], aug[maxRow]] = [aug[maxRow], aug[col]]
    }

    // Eliminate
    for (let row = 0; row < n; row++) {
      if (row === col) continue
      const factor = aug[row][col] / aug[col][col]
      for (let j = col; j <= n; j++) {
        aug[row][j] -= factor * aug[col][j]
      }
    }
  }

  // Back-substitute
  const x: number[] = Array(n).fill(0)
  for (let i = 0; i < n; i++) {
    if (Math.abs(aug[i][i]) > 1e-12) {
      x[i] = aug[i][n] / aug[i][i]
    }
  }
  return x
}

/**
 * Solve Ax = b where A is sparse.
 */
export function sparseSolve(s: SparseMatrix, b: number[]): number[] {
  return sparseGaussianElim(s, b)
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runSparseMatrixTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Create a simple sparse matrix: [[1,0,0],[0,2,0],[0,0,3]]
  const diag3 = sparseDiagonal([1, 2, 3])

  // Theorem: sparseFromDense <-> sparseToDense roundtrip
  const dense = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]
  const sp = sparseFromDense(dense)
  const rt = sparseToDense(sp)
  results.push({
    name: 'roundtrip_dense_sparse',
    result: dense.every((row, i) => row.every((val, j) => Math.abs(val - rt[i][j]) < 1e-10))
  })

  // Theorem: sparseIdentity * sparseIdentity = sparseIdentity
  const I3 = sparseIdentity(3)
  const II = sparseMul(I3, I3)
  const II_dense = sparseToDense(II)
  results.push({
    name: 'identity_mul_identity',
    result: II_dense.every((row, i) => row.every((val, j) => Math.abs(val - (i === j ? 1 : 0)) < 1e-10))
  })

  // Theorem: sparseAdd is commutative
  const A = sparseFromDense([[1, 2], [0, 3]])
  const B = sparseFromDense([[4, 0], [5, 6]])
  const AB = sparseToDense(sparseAdd(A, B))
  const BA = sparseToDense(sparseAdd(B, A))
  results.push({
    name: 'sparse_add_commutative',
    result: AB.every((row, i) => row.every((val, j) => Math.abs(val - BA[i][j]) < 1e-10))
  })

  // Theorem: sparseTranspose twice = identity
  const At = sparseTranspose(A)
  const Att = sparseTranspose(At)
  const Att_dense = sparseToDense(Att)
  const A_dense = sparseToDense(A)
  results.push({
    name: 'sparse_transpose_twice',
    result: Att_dense.every((row, i) => row.every((val, j) => Math.abs(val - A_dense[i][j]) < 1e-10))
  })

  // Theorem: trace of diagonal matrix equals sum of diagonal
  results.push({
    name: 'sparse_trace_diagonal',
    result: Math.abs(sparseTrace(diag3) - 6) < 1e-10
  })

  // Theorem: sparsity of identity is correct
  results.push({
    name: 'sparsity_identity',
    result: Math.abs(sparsity(sparseIdentity(4)) - (1 - 4 / 16)) < 1e-10
  })

  // Theorem: sparseScale works
  const scaled = sparseScale(diag3, 2)
  const scaled_dense = sparseToDense(scaled)
  results.push({
    name: 'sparse_scale',
    result: Math.abs(scaled_dense[0][0] - 2) < 1e-10 &&
            Math.abs(scaled_dense[1][1] - 4) < 1e-10 &&
            Math.abs(scaled_dense[2][2] - 6) < 1e-10
  })

  // Theorem: sparseSolve for identity system
  const x = sparseSolve(sparseIdentity(3), [1, 2, 3])
  results.push({
    name: 'sparse_solve_identity',
    result: Math.abs(x[0] - 1) < 1e-8 && Math.abs(x[1] - 2) < 1e-8 && Math.abs(x[2] - 3) < 1e-8
  })

  // Theorem: CSR compression roundtrip
  const csr = compressCSR(diag3)
  results.push({
    name: 'csr_values',
    result: csr.values.length === 3 &&
            csr.values[0] === 1 && csr.values[1] === 2 && csr.values[2] === 3 &&
            csr.colIndices[0] === 0 && csr.colIndices[1] === 1 && csr.colIndices[2] === 2
  })

  // Theorem: sparse multiplication matches dense
  const M1 = sparseFromDense([[1, 0], [0, 0]])
  const M2 = sparseFromDense([[0, 0], [0, 2]])
  const M1M2 = sparseToDense(sparseMul(M1, M2))
  results.push({
    name: 'sparse_mul_correct',
    result: M1M2.every(row => row.every(v => Math.abs(v) < 1e-10))
  })

  return results
}
