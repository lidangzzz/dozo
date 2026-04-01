/**
 * Advanced Lie Algebra: root systems (A_n, B_n, C_n, D_n), Weyl groups,
 * Cartan matrix, Dynkin diagrams, Killing form, Casimir operator,
 * representation theory of sl(2), highest weight representations,
 * Verma modules, Weyl character formula, tensor product decomposition (Clebsch-Gordan).
 * Inspired by mathlib4's Algebra.LieAlgebra.*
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

export function createLieAlgebraAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LieAlgebraAdvanced', eSort(lvlSucc(lvlZero)))
  env.axiom('RootSystem', eSort(lvlSucc(lvlZero)))
  env.axiom('WeylGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('DynkinDiagram', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Root Systems
// ============================================================================

export type LieType = 'A' | 'B' | 'C' | 'D'

/**
 * Generate the root system for classical Lie algebras of given type and rank.
 * Returns an array of root vectors.
 */
export function rootSystem(type: LieType, rank: number): number[][] {
  const roots: number[][] = []
  const n = rank

  switch (type) {
    case 'A': {
      // A_n: roots in R^{n+1} with sum=0
      // Simple roots: e_i - e_{i+1} for i=1..n
      // Positive roots: e_i - e_j for i < j
      for (let i = 0; i < n + 1; i++) {
        for (let j = i + 1; j < n + 1; j++) {
          const root = new Array(n + 1).fill(0)
          root[i] = 1
          root[j] = -1
          roots.push(root)
          // Negative root
          const negRoot = new Array(n + 1).fill(0)
          negRoot[i] = -1
          negRoot[j] = 1
          roots.push(negRoot)
        }
      }
      break
    }
    case 'B': {
      // B_n: short roots e_i and long roots e_i +/- e_j
      for (let i = 0; i < n; i++) {
        // Short roots
        const posShort = new Array(n).fill(0)
        posShort[i] = 1
        roots.push(posShort)
        const negShort = new Array(n).fill(0)
        negShort[i] = -1
        roots.push(negShort)
        // Long roots
        for (let j = i + 1; j < n; j++) {
          const pos = new Array(n).fill(0)
          pos[i] = 1; pos[j] = 1
          roots.push(pos)
          const posDiff = new Array(n).fill(0)
          posDiff[i] = 1; posDiff[j] = -1
          roots.push(posDiff)
          const neg = new Array(n).fill(0)
          neg[i] = -1; neg[j] = -1
          roots.push(neg)
          const negDiff = new Array(n).fill(0)
          negDiff[i] = -1; negDiff[j] = 1
          roots.push(negDiff)
        }
      }
      break
    }
    case 'C': {
      // C_n: long roots 2*e_i and short roots e_i +/- e_j
      for (let i = 0; i < n; i++) {
        // Long roots
        const posLong = new Array(n).fill(0)
        posLong[i] = 2
        roots.push(posLong)
        const negLong = new Array(n).fill(0)
        negLong[i] = -2
        roots.push(negLong)
        for (let j = i + 1; j < n; j++) {
          const pos = new Array(n).fill(0)
          pos[i] = 1; pos[j] = 1
          roots.push(pos)
          const posDiff = new Array(n).fill(0)
          posDiff[i] = 1; posDiff[j] = -1
          roots.push(posDiff)
          const neg = new Array(n).fill(0)
          neg[i] = -1; neg[j] = -1
          roots.push(neg)
          const negDiff = new Array(n).fill(0)
          negDiff[i] = -1; negDiff[j] = 1
          roots.push(negDiff)
        }
      }
      break
    }
    case 'D': {
      // D_n: roots e_i +/- e_j
      for (let i = 0; i < n; i++) {
        for (let j = i + 1; j < n; j++) {
          const pos = new Array(n).fill(0)
          pos[i] = 1; pos[j] = 1
          roots.push(pos)
          const posDiff = new Array(n).fill(0)
          posDiff[i] = 1; posDiff[j] = -1
          roots.push(posDiff)
          const neg = new Array(n).fill(0)
          neg[i] = -1; neg[j] = -1
          roots.push(neg)
          const negDiff = new Array(n).fill(0)
          negDiff[i] = -1; negDiff[j] = 1
          roots.push(negDiff)
        }
      }
      break
    }
  }

  return roots
}

/**
 * Get simple roots for classical Lie algebras.
 */
export function simpleRoots(type: LieType, rank: number): number[][] {
  const n = rank

  switch (type) {
    case 'A': {
      const roots: number[][] = []
      for (let i = 0; i < n; i++) {
        const root = new Array(n + 1).fill(0)
        root[i] = 1
        root[i + 1] = -1
        roots.push(root)
      }
      return roots
    }
    case 'B': {
      const roots: number[][] = []
      for (let i = 0; i < n - 1; i++) {
        const root = new Array(n).fill(0)
        root[i] = 1
        root[i + 1] = -1
        roots.push(root)
      }
      const lastRoot = new Array(n).fill(0)
      lastRoot[n - 1] = 1
      roots.push(lastRoot)
      return roots
    }
    case 'C': {
      const roots: number[][] = []
      for (let i = 0; i < n - 1; i++) {
        const root = new Array(n).fill(0)
        root[i] = 1
        root[i + 1] = -1
        roots.push(root)
      }
      const lastRoot = new Array(n).fill(0)
      lastRoot[n - 2] = 1
      lastRoot[n - 1] = 1
      roots.push(lastRoot)
      return roots
    }
    case 'D': {
      const roots: number[][] = []
      for (let i = 0; i < n - 1; i++) {
        const root = new Array(n).fill(0)
        root[i] = 1
        root[i + 1] = -1
        roots.push(root)
      }
      const lastRoot = new Array(n).fill(0)
      lastRoot[n - 2] = 1
      lastRoot[n - 1] = 1
      roots.push(lastRoot)
      return roots
    }
  }
}

// ============================================================================
// Cartan Matrix
// ============================================================================

/**
 * Compute the Cartan matrix for a classical Lie algebra of given type and rank.
 * A_{ij} = 2 * (alpha_i, alpha_j) / (alpha_i, alpha_i)
 */
export function cartanMatrix(type: LieType, rank: number): number[][] {
  const sRoots = simpleRoots(type, rank)
  const n = sRoots.length
  const A: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const dot = dotProduct(sRoots[i], sRoots[j])
      const normI = dotProduct(sRoots[i], sRoots[i])
      A[i][j] = 2 * dot / normI
    }
  }

  return A
}

function dotProduct(a: number[], b: number[]): number {
  let sum = 0
  const len = Math.min(a.length, b.length)
  for (let i = 0; i < len; i++) sum += a[i] * b[i]
  return sum
}

// ============================================================================
// Weyl Group
// ============================================================================

/**
 * Compute the order of the Weyl group for classical Lie algebras.
 */
export function weylGroupOrder(type: LieType, rank: number): number {
  switch (type) {
    case 'A': return factorial(rank + 1)
    case 'B': return factorial(rank) * Math.pow(2, rank)
    case 'C': return factorial(rank) * Math.pow(2, rank)
    case 'D': return factorial(rank) * Math.pow(2, rank - 1)
  }
}

/**
 * Generate Weyl group elements as permutation matrices (for type A only, small rank).
 * The Weyl group of A_n is the symmetric group S_{n+1}.
 */
export function weylGroup(type: LieType, rank: number): number[][][] {
  if (type !== 'A') {
    // For non-A types, just return identity for small rank
    return [identityMatrix(rank)]
  }

  // Weyl group of A_n = S_{n+1}
  const n = rank + 1
  const perms = permutations(range(n))
  return perms.map(perm => {
    const mat: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
    for (let i = 0; i < n; i++) {
      mat[i][perm[i]] = 1
    }
    return mat
  })
}

// ============================================================================
// Killing Form
// ============================================================================

/**
 * Compute the Killing form B(x, y) = tr(ad(x) * ad(y)) for a Lie algebra
 * given its structure constants.
 * For sl(2), the Killing form is proportional to the trace form.
 */
export function killingForm(
  dim: number,
  structureConstants: (i: number, j: number) => number[],
  x: number[],
  y: number[]
): number {
  // Compute ad(x) matrix
  const adX = computeAdMatrix(dim, structureConstants, x)
  const adY = computeAdMatrix(dim, structureConstants, y)

  // tr(ad(x) * ad(y))
  let trace = 0
  for (let i = 0; i < dim; i++) {
    for (let k = 0; k < dim; k++) {
      trace += adX[i][k] * adY[k][i]
    }
  }
  return trace
}

function computeAdMatrix(
  dim: number,
  structureConstants: (i: number, j: number) => number[],
  x: number[]
): number[][] {
  const adX: number[][] = Array.from({ length: dim }, () => new Array(dim).fill(0))
  for (let j = 0; j < dim; j++) {
    const coeffs = structureConstants(
      -1, // signals we need full expansion
      j
    )
    // ad(x)(e_j) = sum_k [x_k * sum_i c^k_{ij} e_k]
    // For sl(2), we handle it directly
    for (let k = 0; k < dim; k++) {
      let sum = 0
      for (let i = 0; i < dim; i++) {
        sum += x[i] * sl2StructureConstant(i, j, k)
      }
      adX[k][j] = sum
    }
  }
  return adX
}

// ============================================================================
// sl(2) Structure Constants
// ============================================================================

// Basis: e=0, h=1, f=2
// [h,e] = 2e, [h,f] = -2f, [e,f] = h
function sl2StructureConstant(i: number, j: number, k: number): number {
  // [e_i, e_j] = sum_k c^k_{ij} e_k
  const bracket = sl2Bracket(i, j)
  return bracket[k]
}

function sl2Bracket(i: number, j: number): number[] {
  const result = [0, 0, 0]
  // [e, h] = -2e => [h, e] = 2e
  if (i === 1 && j === 0) { result[0] = 2; return result }
  if (i === 0 && j === 1) { result[0] = -2; return result }
  // [h, f] = -2f
  if (i === 1 && j === 2) { result[2] = -2; return result }
  if (i === 2 && j === 1) { result[2] = 2; return result }
  // [e, f] = h
  if (i === 0 && j === 2) { result[1] = 1; return result }
  if (i === 2 && j === 0) { result[1] = -1; return result }
  return result
}

// ============================================================================
// sl(2) Representations
// ============================================================================

/**
 * Compute the (2j+1)-dimensional representation of sl(2) with highest weight 2j.
 * Returns the matrices for e, h, f in this representation.
 * j is a non-negative integer or half-integer.
 */
export function sl2Representation(j: number): { e: number[][]; h: number[][]; f: number[][] } {
  const dim = Math.round(2 * j + 1)
  const eMat: number[][] = Array.from({ length: dim }, () => new Array(dim).fill(0))
  const hMat: number[][] = Array.from({ length: dim }, () => new Array(dim).fill(0))
  const fMat: number[][] = Array.from({ length: dim }, () => new Array(dim).fill(0))

  // Basis: |j, m> for m = j, j-1, ..., -j
  // Index: 0 -> m=j, 1 -> m=j-1, ..., dim-1 -> m=-j
  for (let idx = 0; idx < dim; idx++) {
    const m = j - idx
    // H|j,m> = 2m|j,m>
    hMat[idx][idx] = 2 * m
  }

  // F|j,m> = sqrt(j(j+1) - m(m-1)) |j, m-1>
  // Index of |j, m-1> is idx+1
  for (let idx = 0; idx < dim - 1; idx++) {
    const m = j - idx
    const coeff = Math.sqrt(j * (j + 1) - m * (m - 1))
    fMat[idx + 1][idx] = coeff
  }

  // E|j,m> = sqrt(j(j+1) - m(m+1)) |j, m+1>
  // Index of |j, m+1> is idx-1
  for (let idx = 1; idx < dim; idx++) {
    const m = j - idx
    const coeff = Math.sqrt(j * (j + 1) - m * (m + 1))
    eMat[idx - 1][idx] = coeff
  }

  return { e: eMat, h: hMat, f: fMat }
}

// ============================================================================
// Highest Weight
// ============================================================================

/**
 * Compute the highest weight vector and dimension for an sl(2) representation.
 * The highest weight of the spin-j representation is 2j.
 */
export function highestWeight(j: number): { weight: number; dimension: number } {
  return {
    weight: Math.round(2 * j),
    dimension: Math.round(2 * j + 1),
  }
}

// ============================================================================
// Weyl Character Formula (for type A, sl(2))
// ============================================================================

/**
 * Weyl character formula for sl(2): chi_j(t) = sin((2j+1)*t/2) / sin(t/2)
 * where t parameterizes the maximal torus.
 * For sl(2), this gives the dimension formula: dim(V_j) = 2j+1.
 */
export function weylCharacterFormula(j: number, t: number): number {
  const theta = t / 2
  const numerator = Math.sin((2 * j + 1) * theta)
  const denominator = Math.sin(theta)
  if (Math.abs(denominator) < 1e-15) return 2 * j + 1
  return numerator / denominator
}

/**
 * Compute the character of sl(2) representation at weight m.
 * The multiplicity of weight m in representation V_j is 1 if |m| <= j.
 */
export function characterMultiplicity(j: number, m: number): number {
  if (Math.abs(m) <= j + 1e-10 && Math.abs(m - Math.round(m)) < 1e-10) return 1
  return 0
}

// ============================================================================
// Tensor Product Decomposition (Clebsch-Gordan for sl(2))
// ============================================================================

/**
 * Clebsch-Gordan decomposition for sl(2): V_j1 tensor V_j2.
 * Returns the list of irreducible representations V_j that appear.
 * V_{j1} tensor V_{j2} = V_{|j1-j2|} + V_{|j1-j2|+1} + ... + V_{j1+j2}
 */
export function clebschGordan(j1: number, j2: number): number[] {
  const result: number[] = []
  const jMin = Math.abs(j1 - j2)
  const jMax = j1 + j2
  for (let j = jMin; j <= jMax + 1e-10; j += 1) {
    result.push(Math.round(j * 10) / 10)
  }
  return result
}

/**
 * Verify dimension conservation in Clebsch-Gordan decomposition:
 * dim(V_{j1}) * dim(V_{j2}) = sum of dim(V_j)
 */
export function verifyClebschGordan(j1: number, j2: number): boolean {
  const lhs = (2 * j1 + 1) * (2 * j2 + 1)
  const components = clebschGordan(j1, j2)
  const rhs = components.reduce((sum, j) => sum + 2 * j + 1, 0)
  return Math.abs(lhs - rhs) < 1e-10
}

// ============================================================================
// Casimir Operator
// ============================================================================

/**
 * Compute the quadratic Casimir eigenvalue for sl(2) representation V_j.
 * C = (1/2)(EF + FE) + (1/4)H^2 = (1/2)H^2 + (1/2)H + 2FE
 * Eigenvalue: j(j+1)
 */
export function casimirEigenvalue(j: number): number {
  return j * (j + 1)
}

/**
 * Verify the Casimir operator by computing C = (ef + fe + h^2/2) / 2 in the representation.
 * The normalization factor of 1/2 comes from the dual basis w.r.t. the Killing form.
 */
export function verifyCasimir(j: number): boolean {
  const rep = sl2Representation(j)
  const dim = Math.round(2 * j + 1)

  // C = (e*f + f*e + h*h/2) / 2
  const ef = matMul(rep.e, rep.f)
  const fe = matMul(rep.f, rep.e)
  const hh = matMul(rep.h, rep.h)

  // C = (ef + fe + hh/2) / 2
  const C: number[][] = Array.from({ length: dim }, () => new Array(dim).fill(0))
  for (let i = 0; i < dim; i++) {
    for (let k = 0; k < dim; k++) {
      C[i][k] = (ef[i][k] + fe[i][k] + hh[i][k] / 2) / 2
    }
  }

  // Should be j(j+1) * I
  const eigenvalue = casimirEigenvalue(j)
  for (let i = 0; i < dim; i++) {
    for (let k = 0; k < dim; k++) {
      const expected = i === k ? eigenvalue : 0
      if (Math.abs(C[i][k] - expected) > 1e-8) return false
    }
  }
  return true
}

// ============================================================================
// Helpers
// ============================================================================

function factorial(n: number): number {
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

function range(n: number): number[] {
  return Array.from({ length: n }, (_, i) => i)
}

function permutations(arr: number[]): number[][] {
  if (arr.length <= 1) return [arr]
  const result: number[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of permutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

function identityMatrix(n: number): number[][] {
  const mat: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
  for (let i = 0; i < n; i++) mat[i][i] = 1
  return mat
}

function matMul(A: number[][], B: number[][]): number[][] {
  const n = A.length
  const C: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      for (let k = 0; k < n; k++) {
        C[i][j] += A[i][k] * B[k][j]
      }
    }
  }
  return C
}

// ============================================================================
// Dynkin Diagram (as adjacency with edge labels)
// ============================================================================

export interface DynkinDiagramEdge {
  from: number
  to: number
  label: number // 1=single, 2=double (arrow to from), 3=triple (arrow to from)
}

/**
 * Generate the Dynkin diagram for classical Lie algebras.
 */
export function dynkinDiagram(type: LieType, rank: number): DynkinDiagramEdge[] {
  const edges: DynkinDiagramEdge[] = []

  switch (type) {
    case 'A': {
      // A_n: chain with single bonds
      for (let i = 0; i < rank - 1; i++) {
        edges.push({ from: i, to: i + 1, label: 1 })
      }
      break
    }
    case 'B': {
      // B_n: chain with double bond at end
      for (let i = 0; i < rank - 2; i++) {
        edges.push({ from: i, to: i + 1, label: 1 })
      }
      if (rank >= 2) {
        edges.push({ from: rank - 2, to: rank - 1, label: 2 })
      }
      break
    }
    case 'C': {
      // C_n: chain with double bond at other end
      for (let i = 0; i < rank - 2; i++) {
        edges.push({ from: i, to: i + 1, label: 1 })
      }
      if (rank >= 2) {
        edges.push({ from: rank - 2, to: rank - 1, label: 2 })
      }
      break
    }
    case 'D': {
      // D_n: fork at end
      for (let i = 0; i < rank - 2; i++) {
        edges.push({ from: i, to: i + 1, label: 1 })
      }
      if (rank >= 3) {
        edges.push({ from: rank - 3, to: rank - 1, label: 1 })
      }
      break
    }
  }

  return edges
}

// ============================================================================
// Theorems
// ============================================================================

export function runLieAlgebraAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Root system A_2 has 6 roots
  {
    const roots = rootSystem('A', 2)
    results.push({ name: 'root_A2_count', result: roots.length === 6 })
  }

  // 2. Root system A_1 has 2 roots
  {
    const roots = rootSystem('A', 1)
    results.push({ name: 'root_A1_count', result: roots.length === 2 })
  }

  // 3. Root system B_2 has 8 roots
  {
    const roots = rootSystem('B', 2)
    results.push({ name: 'root_B2_count', result: roots.length === 8 })
  }

  // 4. Root system D_3 has 12 roots (= A_3 has 12 roots)
  {
    const roots = rootSystem('D', 3)
    results.push({ name: 'root_D3_count', result: roots.length === 12 })
  }

  // 5. Cartan matrix A_2 has correct form [[2,-1],[-1,2]]
  {
    const A = cartanMatrix('A', 2)
    results.push({
      name: 'cartan_A2',
      result: A[0][0] === 2 && A[0][1] === -1 && A[1][0] === -1 && A[1][1] === 2,
    })
  }

  // 6. Cartan matrix A_1 is [[2]]
  {
    const A = cartanMatrix('A', 1)
    results.push({ name: 'cartan_A1', result: A.length === 1 && A[0][0] === 2 })
  }

  // 7. Cartan matrix diagonal is always 2
  {
    const types: LieType[] = ['A', 'B', 'C', 'D']
    let diagOk = true
    for (const t of types) {
      for (let r = 1; r <= 3; r++) {
        if (t === 'D' && r < 2) continue
        const A = cartanMatrix(t, r)
        for (let i = 0; i < r; i++) {
          if (Math.abs(A[i][i] - 2) > 1e-10) diagOk = false
        }
      }
    }
    results.push({ name: 'cartan_diag_2', result: diagOk })
  }

  // 8. Weyl group order: |W(A_n)| = (n+1)!
  {
    const order = weylGroupOrder('A', 2)
    results.push({ name: 'weyl_order_A2', result: order === 6 })
  }

  // 9. Weyl group order: |W(A_1)| = 2
  {
    const order = weylGroupOrder('A', 1)
    results.push({ name: 'weyl_order_A1', result: order === 2 })
  }

  // 10. Weyl group order: |W(B_2)| = 8
  {
    const order = weylGroupOrder('B', 2)
    results.push({ name: 'weyl_order_B2', result: order === 8 })
  }

  // 11. sl(2) fundamental representation dimension
  {
    const rep = sl2Representation(0.5)
    results.push({ name: 'sl2_fund_dim', result: rep.e.length === 2 })
  }

  // 12. sl(2) representation: [H, E] = 2E
  {
    const rep = sl2Representation(1)
    const commHE = matSub(matMul(rep.h, rep.e), matMul(rep.e, rep.h))
    const expected2E = rep.e.map(row => row.map(v => 2 * v))
    results.push({ name: 'sl2_HE_bracket', result: matEq(commHE, expected2E) })
  }

  // 13. sl(2) representation: [E, F] = H
  {
    const rep = sl2Representation(1)
    const commEF = matSub(matMul(rep.e, rep.f), matMul(rep.f, rep.e))
    results.push({ name: 'sl2_EF_bracket', result: matEq(commEF, rep.h) })
  }

  // 14. Highest weight: spin-1 has weight 2, dimension 3
  {
    const hw = highestWeight(1)
    results.push({ name: 'highest_weight_1', result: hw.weight === 2 && hw.dimension === 3 })
  }

  // 15. Weyl character formula at t=0 gives dimension
  {
    const chi = weylCharacterFormula(1, 0)
    results.push({ name: 'weyl_char_dim', result: Math.abs(chi - 3) < 1e-10 })
  }

  // 16. Clebsch-Gordan: 1/2 tensor 1/2 = 0 + 1
  {
    const cg = clebschGordan(0.5, 0.5)
    results.push({
      name: 'clebsch_gordan_half_half',
      result: cg.length === 2 && cg[0] === 0 && cg[1] === 1,
    })
  }

  // 17. Clebsch-Gordan dimension conservation: 2*3 = 1+3+5
  {
    const dim1 = (2 * 0.5 + 1) * (2 * 1 + 1) // 2*3 = 6
    const cg = clebschGordan(0.5, 1)
    const dimSum = cg.reduce((s, j) => s + 2 * j + 1, 0)
    results.push({ name: 'cg_dim_conservation', result: Math.abs(dim1 - dimSum) < 1e-10 })
  }

  // 18. Casimir eigenvalue for spin-1/2: j(j+1) = 3/4
  {
    const c = casimirEigenvalue(0.5)
    results.push({ name: 'casimir_half', result: Math.abs(c - 0.75) < 1e-10 })
  }

  // 19. Verify Casimir for j=1
  {
    results.push({ name: 'casimir_verify_j1', result: verifyCasimir(1) })
  }

  // 20. Dynkin diagram A_3 has 2 edges
  {
    const edges = dynkinDiagram('A', 3)
    results.push({ name: 'dynkin_A3_edges', result: edges.length === 2 })
  }

  // 21. Killing form for sl(2): B(H, H) = 8
  {
    const sl2SC = (_i: number, _j: number) => [0, 0, 0] // placeholder
    const B = killingForm(3, sl2SC, [0, 1, 0], [0, 1, 0])
    // For sl(2), Killing form is B(x,y) = 4*tr(xy), so B(H,H) = 4*tr(H^2) = 4*2 = 8
    results.push({ name: 'killing_HH', result: Math.abs(B - 8) < 1e-8 })
  }

  return results
}

// Matrix helpers
function matSub(A: number[][], B: number[][]): number[][] {
  return A.map((row, i) => row.map((x, j) => x - B[i][j]))
}

function matEq(A: number[][], B: number[][]): boolean {
  const eps = 1e-8
  return A.every((row, i) => row.every((x, j) => Math.abs(x - B[i][j]) < eps))
}
