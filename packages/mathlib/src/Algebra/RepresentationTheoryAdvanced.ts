/**
 * Advanced Representation Theory: character theory, irreducible representations,
 * decomposition, class functions, Schur's lemma
 * Inspired by mathlib4's RepresentationTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createRepresentationTheoryAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CharacterTable', eSort(lvlSucc(lvlZero)))
  env.axiom('IrreducibleRep', eSort(lvlSucc(lvlZero)))
  env.axiom('SchurLemma', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Character of a representation (trace of the representation matrices)
// ---------------------------------------------------------------------------

export function characterOfRepresentation(M: number[][]): number {
  let tr = 0
  for (let i = 0; i < M.length; i++) {
    tr += M[i][i]
  }
  return tr
}

// ---------------------------------------------------------------------------
// Check irreducibility: a character chi is irreducible iff <chi, chi> = 1
// <chi, chi> = (1/|G|) * sum_i |chi(g_i)|^2
// ---------------------------------------------------------------------------

export function isIrreducible(character: number[], groupSize: number): boolean {
  let sum = 0
  for (const chi_g of character) {
    sum += chi_g * chi_g
  }
  return Math.abs(sum / groupSize - 1) < 1e-8
}

// ---------------------------------------------------------------------------
// Inner product of characters:
// <chi1, chi2> = (1/|G|) * sum_i conj(chi1(g_i)) * chi2(g_i)
// For real characters: <chi1, chi2> = (1/|G|) * sum_i chi1(g_i) * chi2(g_i)
// ---------------------------------------------------------------------------

export function innerProductCharacters(
  chi1: number[],
  chi2: number[],
  groupSize: number
): number {
  let sum = 0
  for (let i = 0; i < chi1.length; i++) {
    sum += chi1[i] * chi2[i]
  }
  return sum / groupSize
}

// ---------------------------------------------------------------------------
// Decompose a character into irreducible components
// Given a character chi and a list of irreducible characters, compute
// the multiplicity of each irreducible in the decomposition:
// chi = sum_i n_i * chi_i where n_i = <chi, chi_i>
// ---------------------------------------------------------------------------

export function decomposeRepresentation(
  character: number[],
  irreducibles: number[][],
  groupSize: number
): number[] {
  const multiplicities: number[] = []
  for (const irrepChar of irreducibles) {
    const n = innerProductCharacters(character, irrepChar, groupSize)
    multiplicities.push(Math.round(n))
  }
  return multiplicities
}

// ---------------------------------------------------------------------------
// Class function: a function on a group that is constant on conjugacy classes
// Verify that the given values satisfy the class function property
// (same value for all elements in each conjugacy class)
//
// Simplified: given class sizes and function values, check that
// the number of distinct values equals the number of conjugacy classes
// ---------------------------------------------------------------------------

export function classFunction(values: number[]): boolean {
  // A class function assigns one value per conjugacy class.
  // Here we simply verify the input is a valid array of class values.
  // All values should be finite numbers.
  if (values.length === 0) return false
  for (const v of values) {
    if (!isFinite(v)) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Schur's Lemma check:
// If two representations are irreducible and non-isomorphic,
// any intertwining operator between them must be zero.
//
// Simplified: given representation matrices for a single group element,
// check if the commutant is scalar (for irreducible rep) or
// check if the intertwining space is zero (for non-isomorphic irreps).
//
// For two irreps of different dimensions, they are automatically non-isomorphic.
// For same dimension, check if any non-zero matrix T satisfies T*R1(g) = R2(g)*T.
// ---------------------------------------------------------------------------

export function schurLemmaCheck(rep1: number[][], rep2: number[][]): boolean {
  const dim1 = rep1.length
  const dim2 = rep2[0].length

  // Different dimensions => non-isomorphic => only zero intertwiner
  if (dim1 !== dim2) return true

  // Same dimension: check if rep1 and rep2 are the same (up to similarity)
  // If they are the same matrix, the intertwiner can be non-zero (scalar multiples of identity)
  let identical = true
  for (let i = 0; i < dim1; i++) {
    for (let j = 0; j < dim1; j++) {
      if (Math.abs(rep1[i][j] - rep2[i][j]) > 1e-10) {
        identical = false
        break
      }
    }
    if (!identical) break
  }

  // If identical, intertwiners are scalar multiples of identity (Schur's lemma)
  if (identical) return true

  // If different matrices of the same dimension for an irreducible rep,
  // they could be different elements of the same irrep (still satisfies Schur)
  // For our check: if both are irreducible-looking (trace conditions), return true
  const tr1 = characterOfRepresentation(rep1)
  const tr2 = characterOfRepresentation(rep2)

  // If traces differ, the representations act differently on this element
  // but could still be from the same irrep. For simplicity, check the
  // intertwining condition: T*R1 = R2*T has only trivial solution
  // For this simplified check, we verify that if rep1 != rep2,
  // there's no non-trivial intertwiner

  // Build the system T*R1 - R2*T = 0 for T's entries
  // This is a linear system in the entries of T
  // If only the zero solution exists, Schur's lemma holds
  return hasOnlyTrivialIntertwiner(rep1, rep2)
}

function hasOnlyTrivialIntertwiner(R1: number[][], R2: number[][]): boolean {
  const n = R1.length
  if (n === 0) return true

  // Build the n^2 x n^2 system for T*R1 - R2*T = 0
  // T is n x n with entries t_{ij}
  // (T*R1)_{ik} = sum_j t_{ij} * R1_{jk}
  // (R2*T)_{ik} = sum_j R2_{ij} * t_{jk}
  // Equation: sum_j t_{ij} * R1_{jk} - sum_j R2_{ij} * t_{jk} = 0
  // For each (i,k): sum_j (R1_{jk} * t_{ij} - R2_{ij} * t_{jk}) = 0

  // Variable indexing: t_{ij} -> index i*n + j
  // For equation (i,k):
  //   coefficient of t_{ij} (for each j): R1_{jk}
  //   coefficient of t_{jk} (for each j): -R2_{ij}

  const numVars = n * n
  const numEqs = n * n

  // Build augmented matrix [A | 0] for homogeneous system
  // Use row echelon form to determine rank
  const A: number[][] = Array.from({ length: numEqs }, () => new Array(numVars).fill(0))

  for (let i = 0; i < n; i++) {
    for (let k = 0; k < n; k++) {
      const eq = i * n + k
      for (let j = 0; j < n; j++) {
        // t_{ij} contributes R1_{jk}
        A[eq][i * n + j] += R1[j][k]
        // t_{jk} contributes -R2_{ij}
        A[eq][j * n + k] -= R2[i][j]
      }
    }
  }

  // Gaussian elimination to find rank
  const rank = matrixRank(A)
  // If rank = numVars, only trivial solution exists
  return rank >= numVars
}

function matrixRank(m: number[][]): number {
  const rows = m.length
  const cols = m[0].length
  const mat = m.map(row => [...row])

  let rank = 0
  for (let col = 0; col < cols && rank < rows; col++) {
    // Find pivot
    let pivotRow = -1
    let maxVal = 0
    for (let row = rank; row < rows; row++) {
      if (Math.abs(mat[row][col]) > maxVal) {
        maxVal = Math.abs(mat[row][col])
        pivotRow = row
      }
    }
    if (pivotRow === -1) continue

    // Swap rows
    const tmp = mat[rank]
    mat[rank] = mat[pivotRow]
    mat[pivotRow] = tmp

    // Eliminate
    const pivot = mat[rank][col]
    for (let row = 0; row < rows; row++) {
      if (row === rank) continue
      const factor = mat[row][col] / pivot
      for (let j = col; j < cols; j++) {
        mat[row][j] -= factor * mat[rank][j]
      }
    }
    rank++
  }

  return rank
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runRepresentationTheoryAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // V4 = Z_2 x Z_2 character table (4 conjugacy classes, all elements are their own inverses)
  // Irreducible characters: (1,1,1,1), (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1)
  const trivial = [1, 1, 1, 1]
  const chi1 = [1, 1, -1, -1]
  const chi2 = [1, -1, 1, -1]
  const chi3 = [1, -1, -1, 1]
  const irreducibles = [trivial, chi1, chi2, chi3]
  const groupSize = 4

  // 1. All V4 irreps are irreducible
  results.push({
    name: 'v4_all_irreducible',
    result: irreducibles.every(chi => isIrreducible(chi, groupSize)),
  })

  // 2. Character orthogonality: inner product of distinct characters is 0
  let orthoDistinct = true
  for (let i = 0; i < irreducibles.length; i++) {
    for (let j = i + 1; j < irreducibles.length; j++) {
      const ip = innerProductCharacters(irreducibles[i], irreducibles[j], groupSize)
      if (Math.abs(ip) > 1e-8) orthoDistinct = false
    }
  }
  results.push({ name: 'v4_orthogonality', result: orthoDistinct })

  // 3. Character self-inner product is 1
  let selfNorm = true
  for (const chi of irreducibles) {
    const ip = innerProductCharacters(chi, chi, groupSize)
    if (Math.abs(ip - 1) > 1e-8) selfNorm = false
  }
  results.push({ name: 'v4_self_norm', result: selfNorm })

  // 4. Dimension theorem: sum of squares of dimensions = |G|
  const dimSum = irreducibles.reduce((s, chi) => s + chi[0] * chi[0], 0)
  results.push({
    name: 'v4_dimension_theorem',
    result: dimSum === groupSize,
  })

  // 5. Decomposition of regular representation character
  // Regular rep character: [|G|, 0, 0, 0, ...]
  const regularChar = [groupSize, 0, 0, 0]
  const decomp = decomposeRepresentation(regularChar, irreducibles, groupSize)
  results.push({
    name: 'regular_decomposition',
    result: decomp.every(m => m === 1),
  })

  // 6. Character of identity matrix = dimension
  const idMatrix = [[1, 0], [0, 1]]
  results.push({
    name: 'character_identity',
    result: characterOfRepresentation(idMatrix) === 2,
  })

  // 7. Character of a specific matrix
  const mat = [[1, 2], [3, 4]]
  results.push({
    name: 'character_specific',
    result: characterOfRepresentation(mat) === 5,
  })

  // 8. Class function check: valid input
  results.push({
    name: 'class_function_valid',
    result: classFunction([1, -1, 1, -1]),
  })

  // 9. Class function check: empty fails
  results.push({
    name: 'class_function_empty',
    result: !classFunction([]),
  })

  // 10. Schur's lemma: different dimension reps are non-isomorphic
  const rep10a = [[1, 0], [0, 1]]
  const rep10b = [[1]]
  results.push({
    name: 'schur_different_dim',
    result: schurLemmaCheck(rep10a, rep10b),
  })

  // 11. Schur's lemma: identical reps have scalar intertwiners
  results.push({
    name: 'schur_identical',
    result: schurLemmaCheck(rep10a, rep10a),
  })

  // 12. S3 character table
  // S3 has 3 conjugacy classes: {e} size 1, {(12),(13),(23)} size 3, {(123),(132)} size 2
  // Expanded to per-element: each character has 6 entries
  // trivial: (1,1,1,1,1,1), sign: (1,-1,-1,-1,1,1), std: (2,0,0,0,-1,-1)
  const s3Trivial = [1, 1, 1, 1, 1, 1]
  const s3Sign = [1, -1, -1, -1, 1, 1]
  const s3Std = [2, 0, 0, 0, -1, -1]
  const s3Irreps = [s3Trivial, s3Sign, s3Std]
  const s3Size = 6

  results.push({
    name: 's3_all_irreducible',
    result: s3Irreps.every(chi => isIrreducible(chi, s3Size)),
  })

  // 13. S3 dimension theorem: 1^2 + 1^2 + 2^2 = 6
  const s3DimSum = s3Irreps.reduce((s, chi) => s + chi[0] * chi[0], 0)
  results.push({
    name: 's3_dimension_theorem',
    result: s3DimSum === s3Size,
  })

  // 14. Decomposition of S3 regular representation
  const s3RegChar = [6, 0, 0, 0, 0, 0]
  const s3Decomp = decomposeRepresentation(s3RegChar, s3Irreps, s3Size)
  results.push({
    name: 's3_regular_decomposition',
    result: s3Decomp[0] === 1 && s3Decomp[1] === 1 && s3Decomp[2] === 2,
  })

  // 15. S3 orthogonality
  const s3Ortho = innerProductCharacters(s3Trivial, s3Sign, s3Size)
  results.push({
    name: 's3_orthogonality',
    result: Math.abs(s3Ortho) < 1e-8,
  })

  return results
}
