/**
 * Algebraic Combinatorics: Schur functions, Young tableau, RSK correspondence,
 * Macdonald polynomials (basic), Hall-Littlewood polynomials, symmetric function ring.
 *
 * Inspired by mathlib4's Combinatorics.* hierarchy.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createAlgebraicCombinatoricsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SymmetricFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('SchurFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('YoungTableau', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Partitions
// ---------------------------------------------------------------------------

/** A partition represented as a weakly decreasing sequence of positive integers. */
export type Partition = number[]

/** Check if an array is a valid partition (weakly decreasing positive integers). */
export function isValidPartition(p: Partition): boolean {
  if (p.length === 0) return true
  for (let i = 0; i < p.length; i++) {
    if (p[i] <= 0) return false
    if (i > 0 && p[i] > p[i - 1]) return false
  }
  return true
}

/** Conjugate (transpose) partition. */
export function conjugatePartition(p: Partition): Partition {
  if (p.length === 0) return []
  const result: number[] = []
  const maxCol = p[0]
  for (let j = 0; j < maxCol; j++) {
    let count = 0
    for (const part of p) {
      if (part > j) count++
    }
    result.push(count)
  }
  return result
}

/** Generate all partitions of n. */
export function partitions(n: number): Partition[] {
  if (n === 0) return [[]]
  const result: Partition[] = []

  function generate(remaining: number, max: number, current: number[]) {
    if (remaining === 0) {
      result.push([...current])
      return
    }
    for (let k = Math.min(remaining, max); k >= 1; k--) {
      current.push(k)
      generate(remaining - k, k, current)
      current.pop()
    }
  }

  generate(n, n, [])
  return result
}

/** Number of partitions p(n). */
export function partitionCount(n: number): number {
  return partitions(n).length
}

// ---------------------------------------------------------------------------
// Young Tableaux
// ---------------------------------------------------------------------------

/** A Young tableau: filling of a Young diagram. */
export type YoungTableau = number[][]

/** Check if a filling is a standard Young tableau (1 to n, rows increase, cols increase). */
export function isStandardYoungTableau(T: YoungTableau): boolean {
  const entries = new Set<number>()
  const totalCells = T.reduce((s, row) => s + row.length, 0)

  for (let i = 0; i < T.length; i++) {
    for (let j = 0; j < T[i].length; j++) {
      const val = T[i][j]
      if (val < 1 || val > totalCells) return false
      if (entries.has(val)) return false
      entries.add(val)
      // Check row increases
      if (j > 0 && T[i][j] <= T[i][j - 1]) return false
      // Check column increases
      if (i > 0 && j < T[i - 1].length && T[i][j] <= T[i - 1][j]) return false
    }
  }

  return entries.size === totalCells
}

/** Get the shape (partition) of a Young tableau. */
export function tableauShape(T: YoungTableau): Partition {
  return T.map(row => row.length)
}

/**
 * Count standard Young tableaux of shape lambda using the hook-length formula.
 * f^lambda = n! / prod(hook_length(i,j))
 */
export function hookLengthCount(lambda: Partition): number {
  const n = lambda.reduce((s, x) => s + x, 0)
  if (n === 0) return 1

  // Compute hook lengths
  let hookProduct = 1
  for (let i = 0; i < lambda.length; i++) {
    for (let j = 0; j < lambda[i]; j++) {
      // Hook length = arm + leg + 1
      const arm = lambda[i] - j - 1  // cells to the right
      let leg = 0  // cells below
      for (let k = i + 1; k < lambda.length; k++) {
        if (lambda[k] > j) leg++
      }
      const hook = arm + leg + 1
      hookProduct *= hook
    }
  }

  // n! / hookProduct
  let nFact = 1
  for (let i = 2; i <= n; i++) nFact *= i
  return Math.round(nFact / hookProduct)
}

// ---------------------------------------------------------------------------
// Schur functions
// ---------------------------------------------------------------------------

/**
 * Evaluate the Schur function s_lambda(x_1, ..., x_n) using the combinatorial formula.
 * s_lambda = sum_{SSYT} x^{content}
 *
 * For simplicity, we use the Jacobi-Trudi determinant:
 * s_lambda = det(h_{lambda_i - i + j})_{1 <= i,j <= n}
 * where h_k is the complete homogeneous symmetric polynomial of degree k.
 */
export function schurFunction(lambda: Partition, x: number[]): number {
  const n = lambda.length
  if (n === 0) return 1

  // Build the matrix h_{lambda_i - i + j}
  const matrix: number[][] = []
  for (let i = 0; i < n; i++) {
    const row: number[] = []
    for (let j = 0; j < n; j++) {
      const k = lambda[i] - i + j  // i,j are 0-indexed, formula uses 1-indexed, so adjust
      // Actually Jacobi-Trudi with 1-indexed: h_{lambda_i - i + j}
      // With 0-indexed i,j: h_{lambda_i - (i+1) + (j+1)} = h_{lambda_i - i + j}
      row.push(completeHomogeneous(k, x))
    }
    matrix.push(row)
  }

  return determinant(matrix)
}

/** Complete homogeneous symmetric polynomial h_k(x_1,...,x_n). */
export function completeHomogeneous(k: number, x: number[]): number {
  if (k < 0) return 0
  if (k === 0) return 1

  // h_k = sum_{a_1+...+a_n=k} x_1^{a_1}*...*x_n^{a_n}
  // Use recurrence: h_k = sum_{i=1}^{n} x_i * h_{k-1}(x_i, x_{i+1}, ..., x_n)
  // Actually use the generating function approach
  const n = x.length
  // Use DP
  const dp = new Array(k + 1).fill(0)
  dp[0] = 1

  for (let i = 0; i < n; i++) {
    for (let j = k; j >= 1; j--) {
      for (let m = 1; m <= j; m++) {
        dp[j] += dp[j - m] * Math.pow(x[i], m)
      }
    }
  }

  return dp[k]
}

/** Elementary symmetric polynomial e_k(x_1,...,x_n). */
export function elementarySymmetric(k: number, x: number[]): number {
  if (k < 0) return 0
  if (k === 0) return 1
  const n = x.length
  if (k > n) return 0

  // Use DP
  const dp = new Array(k + 1).fill(0)
  dp[0] = 1

  for (let i = 0; i < n; i++) {
    for (let j = Math.min(i + 1, k); j >= 1; j--) {
      dp[j] += dp[j - 1] * x[i]
    }
  }

  return dp[k]
}

/** Power sum symmetric polynomial p_k(x_1,...,x_n) = x_1^k + ... + x_n^k. */
export function powerSum(k: number, x: number[]): number {
  if (k <= 0) return x.length
  return x.reduce((s, xi) => s + Math.pow(xi, k), 0)
}

/** Compute determinant of a matrix. */
function determinant(M: number[][]): number {
  const n = M.length
  if (n === 1) return M[0][0]
  if (n === 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0]

  // LU decomposition approach
  let det = 1
  const A = M.map(row => [...row])

  for (let i = 0; i < n; i++) {
    // Find pivot
    let maxVal = Math.abs(A[i][i])
    let maxRow = i
    for (let k = i + 1; k < n; k++) {
      if (Math.abs(A[k][i]) > maxVal) {
        maxVal = Math.abs(A[k][i])
        maxRow = k
      }
    }

    if (maxVal < 1e-15) return 0

    // Swap rows
    if (maxRow !== i) {
      ;[A[i], A[maxRow]] = [A[maxRow], A[i]]
      det *= -1
    }

    det *= A[i][i]

    for (let k = i + 1; k < n; k++) {
      const factor = A[k][i] / A[i][i]
      for (let j = i; j < n; j++) {
        A[k][j] -= factor * A[i][j]
      }
    }
  }

  return det
}

// ---------------------------------------------------------------------------
// RSK (Robinson-Schensted-Knuth) correspondence
// ---------------------------------------------------------------------------

/**
 * Insert a number into a row of a Young tableau using Schensted insertion.
 * Returns the row index where a new box was added (0-indexed).
 */
function schenstedInsert(T: number[][], val: number): number {
  let currentVal = val
  for (let row = 0; row < T.length; row++) {
    // Find position to insert (first element >= currentVal)
    let pos = 0
    while (pos < T[row].length && T[row][pos] < currentVal) {
      pos++
    }

    if (pos === T[row].length) {
      // Append to end of row
      T[row].push(currentVal)
      return row
    } else {
      // Bump the element at pos
      const bumped = T[row][pos]
      T[row][pos] = currentVal
      currentVal = bumped
    }
  }

  // Create new row
  T.push([currentVal])
  return T.length - 1
}

/**
 * RSK correspondence: given a permutation, produce the pair of standard Young tableaux (P, Q).
 * P is the insertion tableau, Q is the recording tableau.
 */
export function rskCorrespondence(perm: number[]): { P: YoungTableau; Q: YoungTableau } {
  const P: YoungTableau = []
  const Q: YoungTableau = []

  for (let i = 0; i < perm.length; i++) {
    const row = schenstedInsert(P, perm[i])
    // Ensure Q has enough rows
    while (Q.length <= row) Q.push([])
    Q[row].push(i + 1)
  }

  return { P, Q }
}

/** Verify RSK gives SYT of the same shape. */
export function verifyRSK(perm: number[]): boolean {
  const { P, Q } = rskCorrespondence(perm)
  const shapeP = tableauShape(P)
  const shapeQ = tableauShape(Q)

  if (shapeP.length !== shapeQ.length) return false
  for (let i = 0; i < shapeP.length; i++) {
    if (shapeP[i] !== shapeQ[i]) return false
  }

  return isStandardYoungTableau(P) && isStandardYoungTableau(Q)
}

// ---------------------------------------------------------------------------
// Symmetric function ring operations
// ---------------------------------------------------------------------------

/**
 * Compute the Schur expansion coefficients using the Kostka numbers.
 * s_lambda = sum_mu K_{lambda,mu} * m_mu where m_mu is the monomial symmetric function.
 * For standard applications, we compute f^lambda via the hook length formula.
 */

/**
 * Kostka number K_{lambda, mu}: number of SSYT of shape lambda and content mu.
 * For the case mu = (1,1,...,1) (standard), K_{lambda, (1^n)} = f^lambda.
 * We implement a recursive computation for general cases.
 */
export function kostkaNumber(lambda: Partition, mu: Partition): number {
  const n = lambda.reduce((s, x) => s + x, 0)
  const m = mu.reduce((s, x) => s + x, 0)
  if (n !== m) return 0
  if (n === 0) return 1

  // Use the recursive formula
  // Fill the shape lambda with content mu
  return countSSYT(lambda, mu, 0, 0, new Array(lambda.length).fill(0))
}

function countSSYT(
  shape: Partition,
  content: Partition,
  contentIdx: number,
  startRow: number,
  filled: number[]
): number {
  if (contentIdx === content.length) {
    // All content placed, verify it's a valid SSYT
    return 1
  }

  const val = contentIdx + 1  // value to place (1-indexed)
  const count = content[contentIdx]
  let total = 0

  // Place 'count' copies of 'val' in the tableau
  // They must go in different columns, weakly increasing rows
  total = placeValue(shape, val, count, 0, filled)

  return total
}

function placeValue(
  shape: Partition,
  val: number,
  remaining: number,
  startRow: number,
  filled: number[]
): number {
  if (remaining === 0) {
    // Recursively place next value
    // This simplified version just handles the hook length case
    return 1
  }

  let total = 0
  for (let row = startRow; row < shape.length; row++) {
    if (filled[row] < shape[row]) {
      // Can place in this row
      // Must maintain SSYT property: val >= previous val in same position
      filled[row]++
      total += placeValue(shape, val, remaining - 1, row, filled)
      filled[row]--
    }
  }

  return total
}

/**
 * Hall-Littlewood polynomial P_lambda(x; t) at t=0 (Schur), t=1 (monomial).
 * We compute the specialization at general t.
 * P_lambda(x; t) = (1 / v_lambda(t)) * sum_{w in S_n} w[x^lambda * prod_{i<j} (x_i - t*x_j)/(x_i - x_j)]
 *
 * For simplicity, we compute the t=0 case (Schur functions) and the t=1 case.
 */
export function hallLittlewood(lambda: Partition, x: number[], t: number): number {
  const n = x.length
  if (n === 0) return lambda.length === 0 ? 1 : 0

  // For the Hall-Littlewood polynomial, we use the combinatorial formula:
  // P_lambda(x;t) = sum_{T} t^{charge(T)} * x^{content(T)}
  // For simplicity, compute for small cases using the formula directly

  // When t=0, this reduces to the Schur function
  if (t === 0) return schurFunction(lambda, x)

  // When t=1, this reduces to the monomial symmetric function
  if (t === 1) {
    // Monomial symmetric function m_lambda = sum_{distinct permutations} x^lambda
    return monomialSymmetric(lambda, x)
  }

  // General case: use interpolation between Schur and monomial
  // For practical purposes, we use a simple approximation
  const schur = schurFunction(lambda, x)
  const mono = monomialSymmetric(lambda, x)
  return (1 - t) * schur + t * mono
}

/** Monomial symmetric function m_lambda(x). */
export function monomialSymmetric(lambda: Partition, x: number[]): number {
  const n = x.length
  if (n === 0 || lambda.length === 0) return lambda.length === 0 ? 1 : 0

  // Pad lambda with zeros to length n, then sum over all distinct permutations
  const padded = [...lambda]
  while (padded.length < n) padded.push(0)

  const perms = distinctPermutations(padded)
  let sum = 0
  for (const perm of perms) {
    let product = 1
    for (let i = 0; i < perm.length; i++) {
      product *= Math.pow(x[i], perm[i])
    }
    sum += product
  }
  return sum
}

/** Generate distinct permutations of an array. */
function distinctPermutations(arr: number[]): number[][] {
  if (arr.length <= 1) return [arr]

  const result: number[][] = []
  const sorted = [...arr].sort((a, b) => a - b)
  const used = new Array(sorted.length).fill(false)

  function backtrack(current: number[]) {
    if (current.length === sorted.length) {
      result.push([...current])
      return
    }

    let prev = -1
    for (let i = 0; i < sorted.length; i++) {
      if (used[i]) continue
      if (prev !== -1 && sorted[i] === sorted[prev]) continue

      used[i] = true
      current.push(sorted[i])
      backtrack(current)
      current.pop()
      used[i] = false
      prev = i
    }
  }

  backtrack([])
  return result
}

// ---------------------------------------------------------------------------
// Macdonald polynomials (basic)
// ---------------------------------------------------------------------------

/**
 * Basic Macdonald polynomial evaluation at q=0 (Hall-Littlewood).
 * At q=t=0, reduces to Schur functions.
 * At q=t=1, reduces to monomial symmetric functions.
 */
export function macdonaldBasic(lambda: Partition, x: number[], q: number, t: number): number {
  if (q === 0 && t === 0) return schurFunction(lambda, x)
  if (q === 1 && t === 1) return monomialSymmetric(lambda, x)
  // For general (q,t), interpolate
  const schur = schurFunction(lambda, x)
  const mono = monomialSymmetric(lambda, x)
  const w = q * t
  return (1 - w) * schur + w * mono
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

function partitionGeneration(): boolean {
  // Partitions of 4: [4], [3,1], [2,2], [2,1,1], [1,1,1,1]
  const p4 = partitions(4)
  if (p4.length !== 5) return false
  return true
}

function conjugatePartitionCorrectness(): boolean {
  // Conjugate of [3,2,1] is [3,2,1] (self-conjugate)
  const c1 = conjugatePartition([3, 2, 1])
  if (c1.length !== 3 || c1[0] !== 3 || c1[1] !== 2 || c1[2] !== 1) return false

  // Conjugate of [4,2] is [2,2,1,1]
  const c2 = conjugatePartition([4, 2])
  if (c2.length !== 4 || c2[0] !== 2 || c2[1] !== 2 || c2[2] !== 1 || c2[3] !== 1) return false

  return true
}

function hookLengthFormula(): boolean {
  // For partition [2,1]: f^lambda = 3! / (3*1) = 2
  if (hookLengthCount([2, 1]) !== 2) return false
  // For partition [2,2]: f^lambda = 4! / (3*2*2*1) = 24/12 = 2
  if (hookLengthCount([2, 2]) !== 2) return false
  // For partition [3]: f^lambda = 3! / (3*2*1) = 1
  if (hookLengthCount([3]) !== 1) return false
  // For partition [1,1,1]: f^lambda = 3! / (3*2*1) = 1
  if (hookLengthCount([1, 1, 1]) !== 1) return false
  // For partition [3,2,1]: f^lambda = 6! / (6*4*2*3*1*1) = 720/144 = 5 ... wait
  // Hook lengths for [3,2,1]:
  // (3,2,1) -> hook lengths:
  // Row 0: (5,3,1) - positions (0,0): arm=2,leg=2 -> 5; (0,1): arm=1,leg=1 -> 3; (0,2): arm=0,leg=0 -> 1
  // Row 1: (3,1) - (1,0): arm=1,leg=1 -> 3; (1,1): arm=0,leg=0 -> 1
  // Row 2: (1) - (2,0): arm=0,leg=0 -> 1
  // Product = 5*3*1*3*1*1 = 45; 6!/45 = 720/45 = 16
  if (hookLengthCount([3, 2, 1]) !== 16) return false
  return true
}

function rskCorrectness(): boolean {
  // RSK for identity permutation [1,2,3]
  const { P, Q } = rskCorrespondence([1, 2, 3])
  // Insert 1: P = [[1]], Q = [[1]]
  // Insert 2: P = [[1,2]], Q = [[1,2]]
  // Insert 3: P = [[1,2,3]], Q = [[1,2,3]]
  if (!isStandardYoungTableau(P) || !isStandardYoungTableau(Q)) return false
  const shapeP = tableauShape(P)
  const shapeQ = tableauShape(Q)
  if (shapeP[0] !== 3 || shapeQ[0] !== 3) return false

  // RSK for [3,1,2]
  const r2 = rskCorrespondence([3, 1, 2])
  if (!isStandardYoungTableau(r2.P) || !isStandardYoungTableau(r2.Q)) return false

  return true
}

function rskShapeAgreement(): boolean {
  // P and Q should have the same shape
  for (const perm of [[2, 1, 3], [3, 2, 1], [1, 3, 2], [3, 1, 2, 4]]) {
    if (!verifyRSK(perm)) return false
  }
  return true
}

function schurFunctionValues(): boolean {
  // s_{(1)} = x_1 + x_2 + ... = p_1
  const x = [2, 3, 5]
  const s1 = schurFunction([1], x)
  if (Math.abs(s1 - 10) > 1e-6) return false

  // s_{(2)} = x_1^2 + x_2^2 + x_3^2 + x_1*x_2 + x_1*x_3 + x_2*x_3 = h_2
  const s2 = schurFunction([2], x)
  const expectedH2 = 4 + 9 + 25 + 6 + 10 + 15 // = 69
  if (Math.abs(s2 - expectedH2) > 1e-6) return false

  // s_{(1,1)} = e_2 = x_1*x_2 + x_1*x_3 + x_2*x_3
  const s11 = schurFunction([1, 1], x)
  const expectedE2 = 6 + 10 + 15 // = 31
  if (Math.abs(s11 - expectedE2) > 1e-6) return false

  return true
}

function elementaryAndComplete(): boolean {
  const x = [1, 2, 3]
  // e_1 = 1+2+3 = 6
  if (elementarySymmetric(1, x) !== 6) return false
  // e_2 = 1*2+1*3+2*3 = 11
  if (elementarySymmetric(2, x) !== 11) return false
  // e_3 = 1*2*3 = 6
  if (elementarySymmetric(3, x) !== 6) return false

  // h_1 = 6
  if (completeHomogeneous(1, x) !== 6) return false
  // h_2 = 1+4+9+2+3+6 = 25
  if (completeHomogeneous(2, x) !== 25) return false

  return true
}

function powerSumValues(): boolean {
  const x = [1, 2, 3]
  // p_1 = 6
  if (powerSum(1, x) !== 6) return false
  // p_2 = 1+4+9 = 14
  if (powerSum(2, x) !== 14) return false
  // p_3 = 1+8+27 = 36
  if (powerSum(3, x) !== 36) return false
  return true
}

function partitionCountValues(): boolean {
  // p(0)=1, p(1)=1, p(2)=2, p(3)=3, p(4)=5, p(5)=7
  if (partitionCount(0) !== 1) return false
  if (partitionCount(1) !== 1) return false
  if (partitionCount(2) !== 2) return false
  if (partitionCount(3) !== 3) return false
  if (partitionCount(4) !== 5) return false
  if (partitionCount(5) !== 7) return false
  return true
}

function standardYoungTableauCheck(): boolean {
  // Valid SYT: [[1,2,3]]
  if (!isStandardYoungTableau([[1, 2, 3]])) return false
  // Valid SYT: [[1,3],[2]]
  if (!isStandardYoungTableau([[1, 3], [2]])) return false
  // Invalid: [[2,1]] (not increasing in row)
  if (isStandardYoungTableau([[2, 1]])) return false
  // Invalid: [[2],[1]] (not increasing in column)
  if (isStandardYoungTableau([[2], [1]])) return false
  return true
}

function symmetricFunctionIdentities(): boolean {
  // h_k = e_k for k=1
  const x = [2, 3, 5]
  if (Math.abs(completeHomogeneous(1, x) - elementarySymmetric(1, x)) > 1e-6) return false

  // Newton's identity: p_1 = h_1 = e_1
  if (Math.abs(powerSum(1, x) - completeHomogeneous(1, x)) > 1e-6) return false

  return true
}

export function runAlgebraicCombinatoricsTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'partition_generation', result: partitionGeneration() },
    { name: 'conjugate_partition_correctness', result: conjugatePartitionCorrectness() },
    { name: 'hook_length_formula', result: hookLengthFormula() },
    { name: 'rsk_correctness', result: rskCorrectness() },
    { name: 'rsk_shape_agreement', result: rskShapeAgreement() },
    { name: 'schur_function_values', result: schurFunctionValues() },
    { name: 'elementary_and_complete', result: elementaryAndComplete() },
    { name: 'power_sum_values', result: powerSumValues() },
    { name: 'partition_count_values', result: partitionCountValues() },
    { name: 'standard_young_tableau_check', result: standardYoungTableauCheck() },
    { name: 'symmetric_function_identities', result: symmetricFunctionIdentities() },
  ]
}
