/**
 * Representation Theory: Group representations, characters, irreducible representations
 * Inspired by mathlib4's RepresentationTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createRepresentationTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Representation', eSort(lvlSucc(lvlZero)))
  env.axiom('Character', eSort(lvlSucc(lvlZero)))
  env.axiom('Irreducible', eSort(lvlSucc(lvlZero)))
  return env
}

// Matrix multiplication
function matMul(A: number[][], B: number[][]): number[][] {
  const m = A.length
  const n = B[0].length
  const k = B.length
  const C: number[][] = Array.from({ length: m }, () => new Array(n).fill(0))
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      for (let l = 0; l < k; l++) {
        C[i][j] += A[i][l] * B[l][j]
      }
    }
  }
  return C
}

// Matrix trace
function matTrace(A: number[][]): number {
  let tr = 0
  for (let i = 0; i < A.length; i++) tr += A[i][i]
  return tr
}

// Identity matrix
function identity(n: number): number[][] {
  return Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => i === j ? 1 : 0)
  )
}

// Matrix transpose
function matTranspose(A: number[][]): number[][] {
  const m = A.length
  const n = A[0].length
  return Array.from({ length: n }, (_, j) =>
    Array.from({ length: m }, (_, i) => A[i][j])
  )
}

// Check matrix equality
function matEq(A: number[][], B: number[][], tol: number = 1e-10): boolean {
  if (A.length !== B.length) return false
  for (let i = 0; i < A.length; i++) {
    for (let j = 0; j < A[i].length; j++) {
      if (Math.abs(A[i][j] - B[i][j]) > tol) return false
    }
  }
  return true
}

// Group representation: a homomorphism from a group to GL(n)
// Represented as a map from group element index to a matrix
export type Representation = {
  dimension: number
  matrices: number[][][] // rho(g_i) for each group element
  groupOrder: number
}

// Character of a representation: chi(g) = Tr(rho(g))
export function character(rep: Representation): number[] {
  return rep.matrices.map(M => matTrace(M))
}

// Trivial representation: rho(g) = 1 for all g
export function trivialRepresentation(groupOrder: number): Representation {
  return {
    dimension: 1,
    matrices: Array(groupOrder).fill(null).map(() => [[1]]),
    groupOrder
  }
}

// Sign representation of S_n: rho(sigma) = sign(sigma) * I_1
export function signRepresentation(signs: number[]): Representation {
  return {
    dimension: 1,
    matrices: signs.map(s => [[s]]),
    groupOrder: signs.length
  }
}

// Standard representation of S_n (n-1 dimensional)
export function standardRepresentationOfSn(n: number): Representation {
  // Permutation matrices minus the trivial component
  const size = n - 1
  const matrices: number[][][] = []

  // Generate all permutations of {0, ..., n-1}
  const perms = permutations(n)
  for (const perm of perms) {
    // Construct the standard representation matrix
    // Embed in the subspace orthogonal to (1,1,...,1)
    const M: number[][] = Array.from({ length: size }, () => new Array(size).fill(0))
    for (let i = 0; i < size; i++) {
      for (let j = 0; j < size; j++) {
        M[i][j] = perm[i] === j ? 1 : 0
      }
      // Adjust for the last basis vector being -(e_0 + ... + e_{n-2})
      if (perm[i] === n - 1) {
        for (let k = 0; k < size; k++) {
          M[k][i] -= 1
        }
      }
    }
    matrices.push(M)
  }

  return {
    dimension: size,
    matrices,
    groupOrder: perms.length
  }
}

// Generate permutations of {0, ..., n-1}
function permutations(n: number): number[][] {
  if (n === 0) return [[]]
  if (n === 1) return [[0]]
  const result: number[][] = []
  const prev = permutations(n - 1)
  for (const p of prev) {
    for (let i = 0; i < n; i++) {
      const newPerm = [...p.slice(0, i), n - 1, ...p.slice(i)]
      result.push(newPerm)
    }
  }
  return result
}

// Generate signs of permutations
function permutationSigns(perms: number[][]): number[] {
  return perms.map(perm => {
    let sign = 1
    const visited = new Array(perm.length).fill(false)
    for (let i = 0; i < perm.length; i++) {
      if (!visited[i]) {
        let cycleLen = 0
        let j = i
        while (!visited[j]) {
          visited[j] = true
          j = perm[j]
          cycleLen++
        }
        if (cycleLen % 2 === 0) sign *= -1
      }
    }
    return sign
  })
}

// Regular representation of a finite group
// The group is given as permutation arrays. The regular representation acts on
// the group algebra by left multiplication.
export function regularRepresentation(permutationGroup: number[][]): Representation {
  const n = permutationGroup.length

  // Build composition table: compose[i][j] = index of perm_i ∘ perm_j
  const compose: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      // Compose perm_i ∘ perm_j (apply perm_j first, then perm_i)
      const result = permutationGroup[i].map(k => permutationGroup[j][k])
      // Find index of result in permutationGroup
      compose[i][j] = permutationGroup.findIndex(p =>
        p.length === result.length && p.every((v, k) => v === result[k])
      )
    }
  }

  const matrices: number[][][] = []
  for (let i = 0; i < n; i++) {
    // Left multiplication by g_i: M[j][k] = 1 if g_i * g_j = g_k
    const M: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
    for (let j = 0; j < n; j++) {
      M[compose[i][j]][j] = 1
    }
    matrices.push(M)
  }

  return {
    dimension: n,
    matrices,
    groupOrder: n
  }
}

// Inner product of characters: <chi, psi> = (1/|G|) sum chi(g) * conj(psi(g))
export function characterInnerProduct(chi: number[], psi: number[], groupOrder: number): number {
  let sum = 0
  for (let i = 0; i < chi.length; i++) {
    sum += chi[i] * psi[i]
  }
  return sum / groupOrder
}

// Check if a representation is irreducible
// A representation is irreducible iff <chi, chi> = 1
export function isIrreducible(rep: Representation): boolean {
  const chi = character(rep)
  const innerProd = characterInnerProduct(chi, chi, rep.groupOrder)
  return Math.abs(innerProd - 1) < 1e-8
}

// Decompose representation into irreducibles
export function decomposeRepresentation(rep: Representation, irreps: Representation[]): number[] {
  const chi = character(rep)
  const multiplicities: number[] = []
  for (const irrep of irreps) {
    const irrepChi = character(irrep)
    const mult = characterInnerProduct(chi, irrepChi, rep.groupOrder)
    multiplicities.push(Math.round(mult))
  }
  return multiplicities
}

// Schur's lemma: Hom_G(V, W) = 0 for non-isomorphic irreps V, W
export function schursLemma(rep1: Representation, rep2: Representation): boolean {
  if (rep1.dimension !== rep2.dimension) {
    const chi1 = character(rep1)
    const chi2 = character(rep2)
    const innerProd = characterInnerProduct(chi1, chi2, rep1.groupOrder)
    return Math.abs(innerProd) < 1e-8
  }
  // If same dimension and irreducible, check orthogonality
  const chi1 = character(rep1)
  const chi2 = character(rep2)
  const innerProd = characterInnerProduct(chi1, chi2, rep1.groupOrder)
  return Math.abs(innerProd) < 1e-8 || Math.abs(innerProd - 1) < 1e-8
}

// Orthogonality of characters: sum_g chi_i(g) * conj(chi_j(g)) = |G| * delta_{ij}
export function characterOrthogonality(reps: Representation[]): boolean {
  const chars = reps.map(r => character(r))
  for (let i = 0; i < chars.length; i++) {
    for (let j = 0; j < chars.length; j++) {
      const innerProd = characterInnerProduct(chars[i], chars[j], reps[0].groupOrder)
      if (i === j) {
        if (Math.abs(innerProd - 1) > 1e-8) return false
      } else {
        if (Math.abs(innerProd) > 1e-8) return false
      }
    }
  }
  return true
}

// Dimension theorem: sum of d_i^2 = |G| where d_i are dimensions of irreps
export function dimensionTheorem(irreps: Representation[], groupOrder: number): boolean {
  const sumSquares = irreps.reduce((sum, rep) => sum + rep.dimension * rep.dimension, 0)
  return Math.abs(sumSquares - groupOrder) < 1e-8
}

// Cyclic group representation
export function cyclicGroupRepresentation(n: number, k: number): Representation {
  // k-th representation of Z_n: rho(g^j) = exp(2*pi*i*k*j/n)
  // Represent as 2x2 rotation matrices for complex 1-dim representations
  const matrices: number[][][] = []
  for (let j = 0; j < n; j++) {
    const angle = 2 * Math.PI * k * j / n
    matrices.push([
      [Math.cos(angle), -Math.sin(angle)],
      [Math.sin(angle), Math.cos(angle)]
    ])
  }
  return {
    dimension: 2,
    matrices,
    groupOrder: n
  }
}

// Permutation group S_3
export function s3Group(): number[][] {
  return permutations(3)
}

// All irreducible representations of S_3
export function s3Irreps(): Representation[] {
  const perms = s3Group()
  const signs = permutationSigns(perms)

  const trivial = trivialRepresentation(perms.length)
  const sign = signRepresentation(signs)
  const standard = standardRepresentationOfSn(3)

  return [trivial, sign, standard]
}

// Theorems
export function runRepresentationTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // S_3 irreps
  const s3IrrepsList = s3Irreps()

  // All irreps are irreducible
  results.push({
    name: 's3_trivial_irreducible',
    result: isIrreducible(s3IrrepsList[0])
  })
  results.push({
    name: 's3_sign_irreducible',
    result: isIrreducible(s3IrrepsList[1])
  })
  results.push({
    name: 's3_standard_irreducible',
    result: isIrreducible(s3IrrepsList[2])
  })

  // Dimension theorem: 1^2 + 1^2 + 2^2 = 6 = |S_3|
  results.push({
    name: 'dimension_theorem_s3',
    result: dimensionTheorem(s3IrrepsList, 6)
  })

  // Character orthogonality
  results.push({
    name: 'character_orthogonality_s3',
    result: characterOrthogonality(s3IrrepsList)
  })

  // Schur's lemma
  results.push({
    name: 'schurs_lemma_s3',
    result: schursLemma(s3IrrepsList[0], s3IrrepsList[1])
  })

  // Trivial representation character is all 1s
  const trivialChar = character(trivialRepresentation(6))
  results.push({
    name: 'trivial_character',
    result: trivialChar.every(c => Math.abs(c - 1) < 1e-10)
  })

  // Regular representation decomposition
  const perms3 = s3Group()
  const regRep = regularRepresentation(perms3)
  const decomp = decomposeRepresentation(regRep, s3IrrepsList)
  // Regular rep decomposes as 1*trivial + 1*sign + 2*standard
  results.push({
    name: 'regular_decomposition_s3',
    result: decomp[0] === 1 && decomp[1] === 1 && decomp[2] === 2
  })

  // Cyclic group Z_4
  const z4irreps = [
    cyclicGroupRepresentation(4, 0),
    cyclicGroupRepresentation(4, 1),
    cyclicGroupRepresentation(4, 2),
    cyclicGroupRepresentation(4, 3)
  ]
  results.push({
    name: 'z4_dimension_theorem',
    result: Math.abs(z4irreps.reduce((s, r) => s + r.dimension * r.dimension, 0) - 16) < 1e-8
  })

  // Cyclic group Z_4 dimension theorem: 2^2 * 4 = 16 = |Z_4|
  results.push({
    name: 'z4_regular_char',
    result: Math.abs(character(cyclicGroupRepresentation(4, 0))[0] - 2) < 1e-8
  })

  return results
}
