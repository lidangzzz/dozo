/**
 * Homological Algebra: chain complexes, exact sequences, homology groups
 * Inspired by mathlib4's Algebra.Homology.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createHomologicalAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ChainComplex', eSort(lvlSucc(lvlZero)))
  env.axiom('ExactSequence', eSort(lvlSucc(lvlZero)))
  env.axiom('HomologyGroup', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Chain Complex
// ============================================================================

/**
 * A chain complex: ... -> C_{n+1} --d_{n+1}--> C_n --d_n--> C_{n-1} -> ...
 *
 * groups: dimension of each chain group C_n (length = number of non-negative degrees)
 * boundaryMaps: boundaryMaps[n] is the matrix for d_n: C_n -> C_{n-1}
 *   boundaryMaps[n] has dim(C_{n-1}) rows and dim(C_n) columns
 *   boundaryMaps[0] maps C_0 -> C_{-1} = 0, so it is a 0 x dim(C_0) matrix (empty rows)
 */
export interface ChainComplex {
  groups: number[]
  boundaryMaps: number[][][]
}

/**
 * Create a chain complex from group dimensions and boundary maps.
 * groups: array of dimensions [dim(C_0), dim(C_1), dim(C_2), ...]
 * boundaryMaps: array of matrices, where boundaryMaps[n] is d_n: C_n -> C_{n-1}
 */
export function createChainComplex(
  groups: number[],
  boundaryMaps: number[][][]
): ChainComplex {
  return { groups, boundaryMaps }
}

// ============================================================================
// Matrix Helpers
// ============================================================================

/**
 * Multiply two matrices A * B.
 * Handles empty matrices (0 rows or 0 cols) correctly.
 */
function matMul(A: number[][], B: number[][]): number[][] {
  if (A.length === 0 || B.length === 0) return []
  const aCols = A[0].length
  if (aCols === 0) return []
  const bCols = B[0].length
  if (bCols === 0) return []
  const m = A.length
  const n = bCols
  const k = B.length
  const result: number[][] = []
  for (let i = 0; i < m; i++) {
    result[i] = new Array(n).fill(0)
    for (let j = 0; j < n; j++) {
      for (let l = 0; l < k; l++) {
        result[i][j] += A[i][l] * B[l][j]
      }
    }
  }
  return result
}

/**
 * Check if a matrix is the zero matrix within tolerance.
 */
function isZeroMatrix(M: number[][]): boolean {
  for (let i = 0; i < M.length; i++) {
    for (let j = 0; j < M[i].length; j++) {
      if (Math.abs(M[i][j]) > 1e-10) return false
    }
  }
  return true
}

/**
 * Matrix subtraction A - B.
 */
function matSub(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((x, j) => x - B[i][j]))
}

/**
 * Get the number of columns in a matrix (handles empty matrices).
 * An empty matrix [] may represent a 0-row x n-col matrix if we know n,
 * or a 0x0 matrix. We use boundary map dimensions to disambiguate.
 */
function matCols(M: number[][]): number {
  if (M.length === 0) return 0
  return M[0].length
}

/**
 * Compute the rank of a matrix using row echelon form (Gaussian elimination).
 */
function matrixRank(M: number[][]): number {
  if (M.length === 0) return 0
  const rows = M.length
  const cols = M[0].length
  if (cols === 0) return 0
  const A: number[][] = M.map(row => row.slice())
  let rank = 0
  for (let col = 0; col < cols && rank < rows; col++) {
    let pivotRow = -1
    let maxVal = 0
    for (let row = rank; row < rows; row++) {
      if (Math.abs(A[row][col]) > maxVal) {
        maxVal = Math.abs(A[row][col])
        pivotRow = row
      }
    }
    if (pivotRow === -1) continue
    const tmp = A[rank]
    A[rank] = A[pivotRow]
    A[pivotRow] = tmp
    const pivotVal = A[rank][col]
    for (let row = rank + 1; row < rows; row++) {
      const factor = A[row][col] / pivotVal
      for (let j = col; j < cols; j++) {
        A[row][j] -= factor * A[rank][j]
      }
    }
    rank++
  }
  return rank
}

/**
 * Compute the nullity (dimension of kernel) of a matrix.
 * nullity = number of columns - rank
 */
function matrixNullity(M: number[][]): number {
  const cols = matCols(M)
  return cols - matrixRank(M)
}

// ============================================================================
// Chain Complex Operations
// ============================================================================

/**
 * Verify the chain condition: d_n ∘ d_{n+1} = 0 for all n.
 */
export function verifyChainCondition(complex: ChainComplex): boolean {
  const { boundaryMaps } = complex
  for (let n = 0; n < boundaryMaps.length - 1; n++) {
    const dn = boundaryMaps[n]
    const dnext = boundaryMaps[n + 1]
    // If either map is empty (zero map to/from trivial group), composition is zero
    if (dn.length === 0 || dnext.length === 0) continue
    if (dn[0].length === 0 || dnext[0].length === 0) continue
    const composition = matMul(dn, dnext)
    if (!isZeroMatrix(composition)) return false
  }
  return true
}

// ============================================================================
// Homology Groups
// ============================================================================

/**
 * Compute the Betti number (dimension of the nth homology group).
 * H_n = ker(d_n) / im(d_{n+1})
 * betti_n = nullity(d_n) - rank(d_{n+1})
 *
 * boundaryMaps[n] is d_n: C_n -> C_{n-1}
 * - d_0: C_0 -> 0, ker(d_0) = C_0, so nullity(d_0) = dim(C_0)
 * - For n >= 1: nullity(d_n) = dim(C_n) - rank(d_n)
 * - rank(d_{n+1}) = dim(im(d_{n+1}))
 */
export function homologyGroup(complex: ChainComplex, n: number): number {
  const { groups, boundaryMaps } = complex
  if (n < 0 || n >= groups.length) return 0

  // dim(ker d_n): since d_n maps C_n -> C_{n-1}, nullity = dim(C_n) - rank(d_n)
  // For n=0: d_0 maps C_0 -> 0, so ker(d_0) = C_0
  let nullityDn: number
  if (n === 0) {
    nullityDn = groups[0]
  } else {
    // d_n exists as boundaryMaps[n], a matrix with dim(C_{n-1}) rows and dim(C_n) cols
    // nullity = dim(C_n) - rank(d_n)
    const dn = n < boundaryMaps.length ? boundaryMaps[n] : []
    nullityDn = groups[n] - matrixRank(dn)
  }

  // dim(im d_{n+1})
  const rankDnext = (n + 1 < boundaryMaps.length)
    ? matrixRank(boundaryMaps[n + 1])
    : 0

  return nullityDn - rankDnext
}

/**
 * Compute all Betti numbers for a chain complex.
 */
export function allBettiNumbers(complex: ChainComplex): number[] {
  const results: number[] = []
  for (let n = 0; n < complex.groups.length; n++) {
    results.push(homologyGroup(complex, n))
  }
  return results
}

// ============================================================================
// Exact Sequences
// ============================================================================

/**
 * Check if a chain complex is exact at position n.
 * Exact at n means im(d_{n+1}) = ker(d_n), i.e., H_n = 0.
 */
export function isExact(complex: ChainComplex, n: number): boolean {
  return homologyGroup(complex, n) === 0
}

/**
 * Check if a chain complex is exact everywhere.
 */
export function isExactEverywhere(complex: ChainComplex): boolean {
  for (let n = 0; n < complex.groups.length; n++) {
    if (!isExact(complex, n)) return false
  }
  return true
}

/**
 * Verify a short exact sequence: 0 -> A --f--> B --g--> C -> 0
 * Conditions:
 *   1. f is injective (ker(f) = 0)
 *   2. im(f) = ker(g) (exactness at B)
 *   3. g is surjective (im(g) = C)
 */
export function shortExactSequence(
  f: number[][],
  g: number[][]
): boolean {
  // f: A -> B, so f has dim(B) rows and dim(A) cols
  // g: B -> C, so g has dim(C) rows and dim(B) cols
  // Condition 1: f is injective => nullity(f) = 0
  const nullityF = matrixNullity(f)
  if (nullityF !== 0) return false
  // Condition 2: im(f) = ker(g) => rank(f) + rank(g) = dim(B) and g ∘ f = 0
  const rankF = matrixRank(f)
  const rankG = matrixRank(g)
  const dimB = f.length
  if (rankF + rankG !== dimB) return false
  // Check g ∘ f = 0
  const composition = matMul(g, f)
  if (!isZeroMatrix(composition)) return false
  // Condition 3: g is surjective => rank(g) = dim(C)
  const dimC = g.length
  if (rankG !== dimC) return false
  return true
}

// ============================================================================
// Euler Characteristic
// ============================================================================

/**
 * Compute the Euler characteristic of a chain complex.
 * chi = sum((-1)^n * dim(C_n)) for all n
 */
export function eulerCharacteristic(complex: ChainComplex): number {
  let chi = 0
  for (let n = 0; n < complex.groups.length; n++) {
    chi += Math.pow(-1, n) * complex.groups[n]
  }
  return chi
}

/**
 * Alternative: compute Euler characteristic from Betti numbers.
 * chi = sum((-1)^n * betti_n)
 */
export function eulerCharacteristicFromBetti(bettiNumbers: number[]): number {
  let chi = 0
  for (let n = 0; n < bettiNumbers.length; n++) {
    chi += Math.pow(-1, n) * bettiNumbers[n]
  }
  return chi
}

// ============================================================================
// Snake Lemma
// ============================================================================

/**
 * Snake Lemma verification on a specific example.
 *
 * Given two short exact sequences connected by chain maps forming a commutative
 * diagram, the Snake Lemma produces a long exact sequence:
 *   ker(alpha) -> ker(beta) -> ker(gamma) -> coker(alpha) -> coker(beta) -> coker(gamma)
 *
 * For a long exact sequence, the alternating sum of dimensions is 0.
 * Additionally, we verify:
 *   1. Both rows are short exact sequences
 *   2. The diagram commutes (beta ∘ f1 = f2 ∘ alpha, gamma ∘ g1 = g2 ∘ beta)
 */
export function verifySnakeLemma(
  // First row: 0 -> A1 --f1--> B1 --g1--> C1 -> 0
  f1: number[][],
  g1: number[][],
  // Second row: 0 -> A2 --f2--> B2 --g2--> C2 -> 0
  f2: number[][],
  g2: number[][],
  // Vertical maps
  alpha: number[][],
  beta: number[][],
  gamma: number[][]
): boolean {
  // Verify both rows are short exact sequences
  if (!shortExactSequence(f1, g1)) return false
  if (!shortExactSequence(f2, g2)) return false

  // Verify commutativity: beta ∘ f1 = f2 ∘ alpha
  const left1 = matMul(beta, f1)
  const right1 = matMul(f2, alpha)
  if (!isZeroMatrix(matSub(left1, right1))) return false

  // Verify commutativity: gamma ∘ g1 = g2 ∘ beta
  const left2 = matMul(gamma, g1)
  const right2 = matMul(g2, beta)
  if (!isZeroMatrix(matSub(left2, right2))) return false

  // Dimension formula for the snake lemma long exact sequence:
  // dim(ker(alpha)) - dim(ker(beta)) + dim(ker(gamma))
  //   - dim(coker(alpha)) + dim(coker(beta)) - dim(coker(gamma)) = 0
  const kerAlpha = matrixNullity(alpha)
  const kerBeta = matrixNullity(beta)
  const kerGamma = matrixNullity(gamma)

  // coker(alpha) = A2 / im(alpha), dim = dim(A2) - rank(alpha)
  const dimA2 = alpha.length > 0 ? alpha.length : 0
  const cokerAlpha = dimA2 - matrixRank(alpha)

  // coker(beta) = B2 / im(beta), dim = dim(B2) - rank(beta)
  const dimB2 = beta.length > 0 ? beta.length : 0
  const cokerBeta = dimB2 - matrixRank(beta)

  // coker(gamma) = C2 / im(gamma), dim = dim(C2) - rank(gamma)
  const dimC2 = gamma.length > 0 ? gamma.length : 0
  const cokerGamma = dimC2 - matrixRank(gamma)

  const alternatingSum = kerAlpha - kerBeta + kerGamma - cokerAlpha + cokerBeta - cokerGamma
  return Math.abs(alternatingSum) < 1e-10
}

// ============================================================================
// Mayer-Vietoris Sequence
// ============================================================================

/**
 * Mayer-Vietoris: Given a space X = A ∪ B with A ∩ B nonempty,
 * there is a long exact sequence:
 *   ... -> H_n(A ∩ B) -> H_n(A) ⊕ H_n(B) -> H_n(X) -> H_{n-1}(A ∩ B) -> ...
 *
 * For a long exact sequence, the alternating sum of dimensions is 0:
 *   sum_n (-1)^n [betti_n(A∩B) - betti_n(A) - betti_n(B) + betti_n(X)] = 0
 */
export function verifyMayerVietoris(
  bettiIntersection: number[],
  bettiA: number[],
  bettiB: number[],
  bettiX: number[]
): boolean {
  const maxLen = Math.max(
    bettiIntersection.length,
    bettiA.length,
    bettiB.length,
    bettiX.length
  )
  let alternatingSum = 0
  for (let n = 0; n < maxLen; n++) {
    const bInt = n < bettiIntersection.length ? bettiIntersection[n] : 0
    const bA = n < bettiA.length ? bettiA[n] : 0
    const bB = n < bettiB.length ? bettiB[n] : 0
    const bX = n < bettiX.length ? bettiX[n] : 0
    alternatingSum += Math.pow(-1, n) * (bInt - bA - bB + bX)
  }
  return Math.abs(alternatingSum) < 1e-10
}

// ============================================================================
// Concrete Examples
// ============================================================================

/**
 * Simplicial complex for S^1 (circle) using a single 1-simplex (loop):
 * C_0 = Z (1 vertex), C_1 = Z (1 edge forming a loop)
 * d_1 = 0 (boundary of the loop is 0)
 *
 * Note: d_0 maps C_0 -> 0, represented as a 0-row matrix.
 * boundaryMaps[0] = [] (empty, 0 rows x 1 col = d_0: C_0 -> 0)
 * boundaryMaps[1] = [[0]] (d_1: C_1 -> C_0, zero map)
 */
export function circleChainComplex(): ChainComplex {
  return createChainComplex(
    [1, 1], // C_0 = Z, C_1 = Z
    [
      [],       // d_0: C_0 -> 0 (0 rows x 1 col)
      [[0]],    // d_1: C_1 -> C_0 (1x1 zero matrix)
    ]
  )
}

/**
 * Simplicial complex for a point:
 * C_0 = Z (1 vertex)
 */
export function pointChainComplex(): ChainComplex {
  return createChainComplex(
    [1],  // C_0 = Z
    [[]]  // d_0: C_0 -> 0 (0 rows x 1 col)
  )
}

/**
 * Chain complex for S^2 (2-sphere):
 * CW structure: 1 vertex, 0 edges, 1 face
 * C_0 = Z, C_1 = 0, C_2 = Z
 * d_1: 0 -> Z (zero map from trivial group)
 * d_2: Z -> 0 (zero map to trivial group)
 * H_0 = Z (betti 0 = 1), H_1 = 0, H_2 = Z (betti 2 = 1)
 */
export function sphere2ChainComplex(): ChainComplex {
  return createChainComplex(
    [1, 0, 1], // C_0 = Z, C_1 = 0, C_2 = Z
    [
      [],  // d_0: C_0 -> 0
      [],  // d_1: C_1(=0) -> C_0 (empty matrix, 0 rows x 0 cols)
      [],  // d_2: C_2(=Z) -> C_1(=0) (empty matrix, 0 rows x 1 col)
    ]
  )
}

/**
 * Chain complex for a contractible space (2-simplex / triangle):
 * 3 vertices, 3 edges, 1 face.
 * C_0 = Z^3, C_1 = Z^3, C_2 = Z
 *
 * d_1: Z^3 -> Z^3: maps [e0, e1, e2] -> [v0, v1, v2]
 *   edge 0: v0 -> v1 => contributes -v0 + v1
 *   edge 1: v1 -> v2 => contributes -v1 + v2
 *   edge 2: v0 -> v2 => contributes -v0 + v2
 * d_1 = [[-1, -1, 0], [1, 0, -1], [0, 1, 1]]  -- NO wait, let me be precise.
 *
 * Actually let me use the standard simplicial boundary map convention:
 * For a simplex [v0, v1, v2]:
 *   d_2([v0,v1,v2]) = [v1,v2] - [v0,v2] + [v0,v1]
 * With edges: e0=[v0,v1], e1=[v1,v2], e2=[v0,v2]
 * d_2 = [[1], [-1], [1]]  -- e0 - e1 + e2? No...
 *
 * Let me use a cleaner formulation. Consider the 2-simplex [0,1,2]:
 * Vertices: v0, v1, v2
 * Edges: e0 = [0,1], e1 = [1,2], e2 = [0,2]
 * Face: f = [0,1,2]
 *
 * d_1([i,j]) = [j] - [i]
 * d_1(e0) = v1 - v0, d_1(e1) = v2 - v1, d_1(e2) = v2 - v0
 * d_1 matrix (3 rows = vertices, 3 cols = edges):
 *   d_1 = [[-1, 0, -1],  // v0: -e0 - e2
 *          [1, -1, 0],    // v1: e0 - e1
 *          [0, 1, 1]]     // v2: e1 + e2
 *
 * d_2([0,1,2]) = [1,2] - [0,2] + [0,1] = e1 - e2 + e0
 * d_2 = [[1], [1], [-1]]  -- e0 coefficient=1, e1 coefficient=1, e2 coefficient=-1
 *
 * Check: d_1 ∘ d_2 = [[-1,0,-1],[1,-1,0],[0,1,1]] * [[1],[1],[-1]]
 *   = [[-1+0+1], [1-1+0], [0+1-1]] = [[0],[0],[0]] ✓
 *
 * rank(d_1) = 2 (3 vertices, image is 2-dim since sum of rows = 0)
 * nullity(d_1) = 3 - 2 = 1
 * rank(d_2) = 1
 *
 * H_0: nullity(d_0) - rank(d_1) = 3 - 2 = 1 ✓ (connected)
 * H_1: nullity(d_1) - rank(d_2) = 1 - 1 = 0 ✓ (contractible)
 * H_2: nullity(d_2) - 0 = 0 ✓ (contractible)
 */
export function contractibleChainComplex(): ChainComplex {
  return createChainComplex(
    [3, 3, 1], // C_0 = Z^3, C_1 = Z^3, C_2 = Z
    [
      [],                              // d_0: C_0 -> 0
      [[-1, 0, -1], [1, -1, 0], [0, 1, 1]],  // d_1: C_1 -> C_0
      [[1], [1], [-1]],                // d_2: C_2 -> C_1
    ]
  )
}

/**
 * Chain complex for the torus T^2:
 * H_0 = Z (betti 0 = 1), H_1 = Z^2 (betti 1 = 2), H_2 = Z (betti 2 = 1)
 *
 * Using a standard CW-complex structure:
 * 1 vertex (v), 2 edges (a, b), 1 face (f)
 * C_0 = Z, C_1 = Z^2, C_2 = Z
 *
 * d_1 = 0 (single vertex, so edge boundaries cancel)
 *   d_1(a) = v - v = 0, d_1(b) = v - v = 0
 *   d_1 = [[0, 0]]
 * d_2 = 0 (the face's boundary is aba^{-1}b^{-1}, which is a cycle)
 *   d_2 = [[0], [0]]
 *
 * H_0 = nullity(d_0) - rank(d_1) = 1 - 0 = 1
 * H_1 = nullity(d_1) - rank(d_2) = 2 - 0 = 2
 * H_2 = nullity(d_2) - 0 = 1 - 0 = 1
 */
export function torusChainComplex(): ChainComplex {
  return createChainComplex(
    [1, 2, 1], // C_0 = Z, C_1 = Z^2, C_2 = Z
    [
      [],              // d_0: C_0 -> 0
      [[0, 0]],        // d_1: C_1 -> C_0 (zero map)
      [[0], [0]],      // d_2: C_2 -> C_1 (zero map)
    ]
  )
}

// ============================================================================
// Theorems
// ============================================================================

export function runHomologicalAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Circle (S^1) ---
  const circle = circleChainComplex()
  results.push({ name: 'circle_chain_condition', result: verifyChainCondition(circle) })
  results.push({ name: 'circle_betti0', result: homologyGroup(circle, 0) === 1 })
  results.push({ name: 'circle_betti1', result: homologyGroup(circle, 1) === 1 })
  results.push({
    name: 'circle_euler',
    result: Math.abs(eulerCharacteristic(circle) - 0) < 1e-10
  })

  // --- Point ---
  const point = pointChainComplex()
  results.push({ name: 'point_chain_condition', result: verifyChainCondition(point) })
  results.push({ name: 'point_betti0', result: homologyGroup(point, 0) === 1 })
  results.push({
    name: 'point_euler',
    result: Math.abs(eulerCharacteristic(point) - 1) < 1e-10
  })

  // --- Contractible space (2-simplex) ---
  const contractible = contractibleChainComplex()
  results.push({
    name: 'contractible_chain_condition',
    result: verifyChainCondition(contractible)
  })
  results.push({ name: 'contractible_betti0', result: homologyGroup(contractible, 0) === 1 })
  results.push({ name: 'contractible_betti1', result: homologyGroup(contractible, 1) === 0 })
  results.push({ name: 'contractible_betti2', result: homologyGroup(contractible, 2) === 0 })

  // --- Torus (T^2) ---
  const torus = torusChainComplex()
  results.push({ name: 'torus_chain_condition', result: verifyChainCondition(torus) })
  results.push({ name: 'torus_betti0', result: homologyGroup(torus, 0) === 1 })
  results.push({ name: 'torus_betti1', result: homologyGroup(torus, 1) === 2 })
  results.push({ name: 'torus_betti2', result: homologyGroup(torus, 2) === 1 })
  results.push({
    name: 'torus_euler',
    result: Math.abs(eulerCharacteristic(torus) - 0) < 1e-10
  })

  // --- S^2 ---
  const s2 = sphere2ChainComplex()
  results.push({ name: 'S2_chain_condition', result: verifyChainCondition(s2) })
  results.push({ name: 'S2_betti0', result: homologyGroup(s2, 0) === 1 })
  results.push({ name: 'S2_betti1', result: homologyGroup(s2, 1) === 0 })
  results.push({ name: 'S2_betti2', result: homologyGroup(s2, 2) === 1 })
  results.push({
    name: 'S2_euler',
    result: Math.abs(eulerCharacteristic(s2) - 2) < 1e-10
  })

  // --- Short Exact Sequence ---
  // 0 -> Z --f--> Z^2 --g--> Z -> 0
  const sesF = [[1], [0]]
  const sesG = [[0, 1]]
  results.push({ name: 'short_exact_sequence', result: shortExactSequence(sesF, sesG) })

  // 0 -> Z^2 --f--> Z^3 --g--> Z -> 0
  const ses2F = [[1, 0], [0, 1], [0, 0]]
  const ses2G = [[0, 0, 1]]
  results.push({ name: 'short_exact_sequence_2', result: shortExactSequence(ses2F, ses2G) })

  // --- Exactness ---
  results.push({ name: 'torus_not_exact_1', result: !isExact(torus, 1) })
  results.push({ name: 'contractible_exact_1', result: isExact(contractible, 1) })

  // --- Snake Lemma ---
  // Two identical rows: 0 -> Z -> Z^2 -> Z -> 0, with identity vertical maps
  const snakeF1 = [[1], [0]]
  const snakeG1 = [[0, 1]]
  const snakeF2 = [[1], [0]]
  const snakeG2 = [[0, 1]]
  const snakeAlpha = [[1]]
  const snakeBeta = [[1, 0], [0, 1]]
  const snakeGamma = [[1]]
  results.push({
    name: 'snake_lemma_identity',
    result: verifySnakeLemma(snakeF1, snakeG1, snakeF2, snakeG2, snakeAlpha, snakeBeta, snakeGamma)
  })

  // --- Mayer-Vietoris ---
  // S^2 = D^2 ∪ D^2, intersection = S^1
  results.push({
    name: 'mayer_vietoris_S2',
    result: verifyMayerVietoris([1, 1], [1], [1], [1, 0, 1])
  })
  // S^1 = arc ∪ arc, intersection = two points
  results.push({
    name: 'mayer_vietoris_S1',
    result: verifyMayerVietoris([2], [1], [1], [1, 1])
  })

  // --- Euler characteristic = alternating sum of Betti numbers ---
  const circleBetti = allBettiNumbers(circle)
  results.push({
    name: 'euler_from_betti_circle',
    result: Math.abs(eulerCharacteristicFromBetti(circleBetti) - eulerCharacteristic(circle)) < 1e-10
  })

  const torusBetti = allBettiNumbers(torus)
  results.push({
    name: 'euler_from_betti_torus',
    result: Math.abs(eulerCharacteristicFromBetti(torusBetti) - eulerCharacteristic(torus)) < 1e-10
  })

  const s2Betti = allBettiNumbers(s2)
  results.push({
    name: 'euler_from_betti_S2',
    result: Math.abs(eulerCharacteristicFromBetti(s2Betti) - eulerCharacteristic(s2)) < 1e-10
  })

  return results
}
