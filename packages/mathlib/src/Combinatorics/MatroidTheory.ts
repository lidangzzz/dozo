/**
 * Combinatorics: Matroid Theory
 * Matroids, independent sets, circuits, rank, dual matroids, graphic matroids.
 * Inspired by mathlib4's Combinatorics.Matroid.*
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

export function createMatroidTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Matroid', eSort(lvlSucc(lvlZero)))
  env.axiom('IndependentSet', eSort(lvlSucc(lvlZero)))
  env.axiom('Circuit', eSort(lvlSucc(lvlZero)))
  env.axiom('RankFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('DualMatroid', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Matroid Interface
// ============================================================================

/**
 * A matroid M = (E, I) consists of:
 * - A finite ground set E
 * - A collection I of "independent" subsets of E satisfying:
 *   (I1) ∅ ∈ I
 *   (I2) Hereditary: if A ∈ I and B ⊆ A, then B ∈ I
 *   (I3) Augmentation: if A, B ∈ I and |A| < |B|, then ∃ e ∈ B\A such that A ∪ {e} ∈ I
 */
export interface Matroid {
  /** Ground set */
  groundSet: number[]
  /** Check if a subset is independent */
  isIndependent: (subset: number[]) => boolean
}

// ============================================================================
// Matroid from Independent Sets
// ============================================================================

/** Create a matroid from an explicit list of independent sets */
export function matroidFromIndependentSets(
  groundSet: number[],
  independentSets: number[][]
): Matroid {
  const indepSet = new Set(independentSets.map(s => [...s].sort().join(',')))

  return {
    groundSet,
    isIndependent: (subset: number[]) => {
      const key = [...subset].sort().join(',')
      return indepSet.has(key)
    },
  }
}

/** Create a uniform matroid U_{k,n}: all subsets of size ≤ k of {0,...,n-1} are independent */
export function uniformMatroid(k: number, n: number): Matroid {
  const groundSet = Array.from({ length: n }, (_, i) => i)
  return {
    groundSet,
    isIndependent: (subset) => subset.length <= k,
  }
}

/** Create a free matroid: every subset is independent */
export function freeMatroid(n: number): Matroid {
  return uniformMatroid(n, n)
}

/** Create a matroid from a rank function */
export function matroidFromRank(
  groundSet: number[],
  rankFn: (subset: number[]) => number
): Matroid {
  return {
    groundSet,
    isIndependent: (subset) => rankFn(subset) === subset.length,
  }
}

// ============================================================================
// Graphic Matroid
// ============================================================================

export interface Edge {
  u: number
  v: number
}

/** Create a graphic matroid from a graph (edges as ground set elements) */
export function graphicMatroid(numVertices: number, edges: Edge[]): Matroid {
  const groundSet = edges.map((_, i) => i)

  function hasCycle(edgeIndices: number[]): boolean {
    if (edgeIndices.length === 0) return false
    // Union-Find to detect cycles
    const parent: number[] = Array.from({ length: numVertices }, (_, i) => i)
    const rank: number[] = new Array(numVertices).fill(0)

    function find(x: number): number {
      if (parent[x] !== x) parent[x] = find(parent[x])
      return parent[x]
    }

    function union(x: number, y: number): boolean {
      const px = find(x)
      const py = find(y)
      if (px === py) return false // Cycle detected
      if (rank[px] < rank[py]) {
        parent[px] = py
      } else if (rank[px] > rank[py]) {
        parent[py] = px
      } else {
        parent[py] = px
        rank[px]++
      }
      return true
    }

    for (const idx of edgeIndices) {
      const e = edges[idx]
      if (!union(e.u, e.v)) return true
    }
    return false
  }

  return {
    groundSet,
    isIndependent: (subset) => !hasCycle(subset),
  }
}

// ============================================================================
// Matroid Properties
// ============================================================================

/** Compute the rank of a subset */
export function matroidRank(M: Matroid, subset: number[]): number {
  // Find the maximum size of an independent subset of the given set
  const setSet = new Set(subset)
  let maxRank = 0

  // Check all subsets of the given subset
  const n = subset.length
  for (let mask = 0; mask < (1 << n); mask++) {
    const subSubset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subSubset.push(subset[i])
    }
    if (M.isIndependent(subSubset) && subSubset.length > maxRank) {
      maxRank = subSubset.length
    }
  }
  return maxRank
}

/** Find all maximal independent subsets (bases) */
export function findBases(M: Matroid): number[][] {
  const bases: number[][] = []
  const n = M.groundSet.length
  let maxSize = 0

  for (let mask = 0; mask < (1 << n); mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(M.groundSet[i])
    }
    if (M.isIndependent(subset)) {
      if (subset.length > maxSize) {
        maxSize = subset.length
        bases.length = 0
        bases.push(subset)
      } else if (subset.length === maxSize) {
        bases.push(subset)
      }
    }
  }
  return bases
}

/** Find all circuits (minimal dependent sets) */
export function findCircuits(M: Matroid): number[][] {
  const circuits: number[][] = []
  const n = M.groundSet.length

  for (let mask = 1; mask < (1 << n); mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(M.groundSet[i])
    }
    if (!M.isIndependent(subset)) {
      // Check minimality: no proper subset is dependent
      let minimal = true
      for (let j = 0; j < subset.length; j++) {
        const proper = subset.filter((_, idx) => idx !== j)
        if (!M.isIndependent(proper)) {
          minimal = false
          break
        }
      }
      if (minimal) circuits.push(subset)
    }
  }
  return circuits
}

/** Find all independent sets */
export function findAllIndependentSets(M: Matroid): number[][] {
  const result: number[][] = []
  const n = M.groundSet.length

  for (let mask = 0; mask < (1 << n); mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(M.groundSet[i])
    }
    if (M.isIndependent(subset)) result.push(subset)
  }
  return result
}

/** Find all flats (closed sets) */
export function findFlats(M: Matroid): number[][] {
  const flats: number[][] = []
  const n = M.groundSet.length

  for (let mask = 0; mask < (1 << n); mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(M.groundSet[i])
    }
    // A flat is a set S such that adding any element increases the rank
    const rankS = matroidRank(M, subset)
    let isFlat = true
    for (const e of M.groundSet) {
      if (!subset.includes(e)) {
        const withE = [...subset, e]
        if (matroidRank(M, withE) === rankS) {
          isFlat = false
          break
        }
      }
    }
    if (isFlat) flats.push(subset)
  }
  return flats
}

/** Compute the closure of a subset */
export function closure(M: Matroid, subset: number[]): number[] {
  const rankS = matroidRank(M, subset)
  const result = [...subset]
  for (const e of M.groundSet) {
    if (!result.includes(e)) {
      if (matroidRank(M, [...result, e]) === rankS) {
        result.push(e)
      }
    }
  }
  return result.sort((a, b) => a - b)
}

// ============================================================================
// Dual Matroid
// ============================================================================

/** Compute the dual matroid M* */
export function dualMatroid(M: Matroid): Matroid {
  const n = M.groundSet.length
  const rankM = matroidRank(M, M.groundSet)

  return {
    groundSet: [...M.groundSet],
    isIndependent: (subset: number[]) => {
      // In the dual, a set S is independent iff r*(S) = |S|
      // r*(S) = |S| + r(E\S) - r(E)
      const complement = M.groundSet.filter(e => !subset.includes(e))
      const rankComplement = matroidRank(M, complement)
      const dualRank = subset.length + rankComplement - rankM
      return dualRank === subset.length
    },
  }
}

/** Compute the rank of the dual matroid */
export function dualRank(M: Matroid, subset: number[]): number {
  const complement = M.groundSet.filter(e => !subset.includes(e))
  return subset.length + matroidRank(M, complement) - matroidRank(M, M.groundSet)
}

// ============================================================================
// Matroid Axioms Verification
// ============================================================================

/** Verify the independence axioms (I1), (I2), (I3) */
export function verifyIndependenceAxioms(M: Matroid): boolean {
  // (I1) Empty set is independent
  if (!M.isIndependent([])) return false

  // (I2) Hereditary property: subsets of independent sets are independent
  const indepSets = findAllIndependentSets(M)
  for (const I of indepSets) {
    for (let mask = 0; mask < (1 << I.length); mask++) {
      const subset: number[] = []
      for (let i = 0; i < I.length; i++) {
        if (mask & (1 << i)) subset.push(I[i])
      }
      if (!M.isIndependent(subset)) return false
    }
  }

  // (I3) Augmentation property
  for (const A of indepSets) {
    for (const B of indepSets) {
      if (A.length < B.length) {
        let canAugment = false
        for (const e of B) {
          if (!A.includes(e) && M.isIndependent([...A, e])) {
            canAugment = true
            break
          }
        }
        if (!canAugment) return false
      }
    }
  }

  return true
}

/** Verify the basis exchange axiom */
export function verifyBasisExchange(M: Matroid): boolean {
  const bases = findBases(M)
  for (const B1 of bases) {
    for (const B2 of bases) {
      for (const e of B1) {
        if (!B2.includes(e)) {
          // There should exist f in B2 \ B1 such that (B1 \ {e}) ∪ {f} is a basis
          let found = false
          for (const f of B2) {
            if (!B1.includes(f)) {
              const newBasis = B1.filter(x => x !== e)
              newBasis.push(f)
              if (M.isIndependent(newBasis) && newBasis.length === B1.length) {
                found = true
                break
              }
            }
          }
          if (!found) return false
        }
      }
    }
  }
  return true
}

// ============================================================================
// Matroid Operations
// ============================================================================

/** Deletion: M \ T removes elements from the ground set */
export function matroidDeletion(M: Matroid, T: number[]): Matroid {
  const TSet = new Set(T)
  const newGround = M.groundSet.filter(e => !TSet.has(e))
  return {
    groundSet: newGround,
    isIndependent: (subset) => {
      if (subset.some(e => TSet.has(e))) return false
      return M.isIndependent(subset)
    },
  }
}

/** Contraction: M / T contracts elements */
export function matroidContraction(M: Matroid, T: number[]): Matroid {
  const TSet = new Set(T)
  const newGround = M.groundSet.filter(e => !TSet.has(e))
  const rankT = matroidRank(M, T)

  return {
    groundSet: newGround,
    isIndependent: (subset) => {
      return matroidRank(M, [...subset, ...T]) === subset.length + rankT
    },
  }
}

/** Direct sum of two matroids */
export function matroidDirectSum(M1: Matroid, M2: Matroid): Matroid {
  // Shift elements of M2 to avoid collision
  const offset = Math.max(...M1.groundSet, -1) + 1
  const shiftedGround2 = M2.groundSet.map(e => e + offset)

  return {
    groundSet: [...M1.groundSet, ...shiftedGround2],
    isIndependent: (subset) => {
      const part1 = subset.filter(e => M1.groundSet.includes(e))
      const part2 = subset.filter(e => shiftedGround2.includes(e)).map(e => e - offset)
      return M1.isIndependent(part1) && M2.isIndependent(part2)
    },
  }
}

// ============================================================================
// Greedy Algorithm
// ============================================================================

/**
 * The greedy algorithm for finding a maximum-weight independent set.
 * This works correctly if and only if (E, I) is a matroid.
 */
export function greedyAlgorithm(
  M: Matroid,
  weights: Map<number, number>
): { independentSet: number[]; totalWeight: number } {
  // Sort elements by decreasing weight
  const sorted = [...M.groundSet].sort((a, b) => (weights.get(b) ?? 0) - (weights.get(a) ?? 0))

  const independentSet: number[] = []
  let totalWeight = 0

  for (const e of sorted) {
    const candidate = [...independentSet, e]
    if (M.isIndependent(candidate)) {
      independentSet.push(e)
      totalWeight += weights.get(e) ?? 0
    }
  }

  return { independentSet, totalWeight }
}

// ============================================================================
// Connectivity
// ============================================================================

/** Check if a matroid is connected */
export function isConnected(M: Matroid): boolean {
  const circuits = findCircuits(M)
  if (circuits.length === 0) return M.groundSet.length <= 1

  // Build a graph where elements are connected if they share a circuit
  const adj = new Map<number, Set<number>>()
  for (const e of M.groundSet) adj.set(e, new Set())

  for (const circuit of circuits) {
    for (let i = 0; i < circuit.length; i++) {
      for (let j = i + 1; j < circuit.length; j++) {
        adj.get(circuit[i])!.add(circuit[j])
        adj.get(circuit[j])!.add(circuit[i])
      }
    }
  }

  // BFS to check connectivity
  const visited = new Set<number>()
  const queue = [M.groundSet[0]]
  visited.add(M.groundSet[0])

  while (queue.length > 0) {
    const current = queue.shift()!
    for (const neighbor of adj.get(current) ?? []) {
      if (!visited.has(neighbor)) {
        visited.add(neighbor)
        queue.push(neighbor)
      }
    }
  }

  return visited.size === M.groundSet.length
}

/** Compute connected components */
export function connectedComponents(M: Matroid): number[][] {
  const circuits = findCircuits(M)
  const adj = new Map<number, Set<number>>()
  for (const e of M.groundSet) adj.set(e, new Set())

  for (const circuit of circuits) {
    for (let i = 0; i < circuit.length; i++) {
      for (let j = i + 1; j < circuit.length; j++) {
        adj.get(circuit[i])!.add(circuit[j])
        adj.get(circuit[j])!.add(circuit[i])
      }
    }
  }

  const visited = new Set<number>()
  const components: number[][] = []

  for (const start of M.groundSet) {
    if (visited.has(start)) continue
    const component: number[] = []
    const queue = [start]
    visited.add(start)
    while (queue.length > 0) {
      const current = queue.shift()!
      component.push(current)
      for (const neighbor of adj.get(current) ?? []) {
        if (!visited.has(neighbor)) {
          visited.add(neighbor)
          queue.push(neighbor)
        }
      }
    }
    components.push(component)
  }

  return components
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runMatroidTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Uniform matroid U_{2,3}
  {
    const M = uniformMatroid(2, 3)
    results.push({
      name: 'uniform_matroid_U23',
      result: M.isIndependent([0, 1]) && M.isIndependent([0]) && !M.isIndependent([0, 1, 2])
    })
  }

  // 2. Free matroid
  {
    const M = freeMatroid(3)
    results.push({
      name: 'free_matroid',
      result: M.isIndependent([0, 1, 2]) && M.isIndependent([0, 1]) && verifyIndependenceAxioms(M)
    })
  }

  // 3. Uniform matroid axioms
  {
    const M = uniformMatroid(2, 4)
    results.push({
      name: 'uniform_matroid_axioms',
      result: verifyIndependenceAxioms(M)
    })
  }

  // 4. Rank function
  {
    const M = uniformMatroid(2, 4)
    results.push({
      name: 'rank_function',
      result: matroidRank(M, [0, 1]) === 2 && matroidRank(M, [0, 1, 2]) === 2 &&
              matroidRank(M, []) === 0
    })
  }

  // 5. Bases of U_{2,3}
  {
    const M = uniformMatroid(2, 3)
    const bases = findBases(M)
    results.push({
      name: 'bases_U23',
      result: bases.length === 3 && bases.every(b => b.length === 2)
    })
  }

  // 6. Circuits of U_{2,3}
  {
    const M = uniformMatroid(2, 3)
    const circuits = findCircuits(M)
    results.push({
      name: 'circuits_U23',
      result: circuits.length === 1 && circuits[0].length === 3
    })
  }

  // 7. Graphic matroid (triangle)
  {
    const M = graphicMatroid(3, [
      { u: 0, v: 1 },
      { u: 1, v: 2 },
      { u: 0, v: 2 },
    ])
    results.push({
      name: 'graphic_matroid_triangle',
      result: M.isIndependent([0, 1]) && M.isIndependent([0]) && !M.isIndependent([0, 1, 2])
    })
  }

  // 8. Graphic matroid axioms
  {
    const M = graphicMatroid(4, [
      { u: 0, v: 1 },
      { u: 1, v: 2 },
      { u: 2, v: 3 },
    ])
    results.push({
      name: 'graphic_matroid_axioms',
      result: verifyIndependenceAxioms(M)
    })
  }

  // 9. Dual matroid
  {
    const M = uniformMatroid(2, 4)
    const Mstar = dualMatroid(M)
    results.push({
      name: 'dual_matroid',
      result: matroidRank(Mstar, Mstar.groundSet) === 2 // rank of U_{2,4}* = U_{2,4}
    })
  }

  // 10. Closure
  {
    const M = uniformMatroid(2, 3)
    const cl = closure(M, [0])
    results.push({
      name: 'closure_single_element',
      result: cl.length === 1 // Single element doesn't close to anything more in U_{2,3}
    })
  }

  // 11. Basis exchange
  {
    const M = uniformMatroid(2, 4)
    results.push({
      name: 'basis_exchange',
      result: verifyBasisExchange(M)
    })
  }

  // 12. Flats
  {
    const M = uniformMatroid(2, 3)
    const flats = findFlats(M)
    results.push({
      name: 'flats_U23',
      result: flats.length > 0
    })
  }

  // 13. Deletion
  {
    const M = uniformMatroid(2, 4)
    const del = matroidDeletion(M, [3])
    results.push({
      name: 'deletion',
      result: del.groundSet.length === 3 && del.isIndependent([0, 1])
    })
  }

  // 14. Direct sum
  {
    const M1 = uniformMatroid(1, 2)
    const M2 = uniformMatroid(1, 2)
    const sum = matroidDirectSum(M1, M2)
    results.push({
      name: 'direct_sum',
      result: sum.groundSet.length === 4
    })
  }

  // 15. Greedy algorithm
  {
    const M = uniformMatroid(2, 4)
    const weights = new Map<number, number>()
    weights.set(0, 4)
    weights.set(1, 3)
    weights.set(2, 2)
    weights.set(3, 1)
    const result = greedyAlgorithm(M, weights)
    results.push({
      name: 'greedy_algorithm',
      result: result.independentSet.length === 2 && result.totalWeight === 7
    })
  }

  // 16. Connected components
  {
    const M = uniformMatroid(2, 3)
    const components = connectedComponents(M)
    results.push({
      name: 'connected_components_U23',
      result: components.length === 1
    })
  }

  // 17. Find all independent sets
  {
    const M = uniformMatroid(1, 3)
    const indep = findAllIndependentSets(M)
    // U_{1,3}: all subsets of size <= 1 from 3 elements
    // Independent sets: {}, {0}, {1}, {2} = 4 total
    results.push({
      name: 'all_independent_sets',
      result: indep.length === 4
    })
  }

  // 18. Contraction
  {
    const M = uniformMatroid(2, 4)
    const contracted = matroidContraction(M, [0])
    results.push({
      name: 'contraction',
      result: contracted.groundSet.length === 3
    })
  }

  // 19. Matroid from independent sets
  {
    const M = matroidFromIndependentSets(
      [0, 1, 2],
      [[], [0], [1], [2], [0, 1], [1, 2]]
    )
    results.push({
      name: 'matroid_from_indep_sets',
      result: M.isIndependent([0, 1]) && !M.isIndependent([0, 2])
    })
  }

  // 20. Dual rank
  {
    const M = uniformMatroid(2, 4)
    const dr = dualRank(M, [0, 1])
    results.push({
      name: 'dual_rank',
      result: dr === 2 // r*(S) = |S| + r(E\S) - r(E) = 2 + 2 - 2 = 2
    })
  }

  // 21. Is connected for disconnected matroid
  {
    const M1 = uniformMatroid(1, 2)
    const M2 = uniformMatroid(1, 2)
    const sum = matroidDirectSum(M1, M2)
    results.push({
      name: 'disconnected_matroid',
      result: !isConnected(sum)
    })
  }

  // 22. Environment check
  {
    const env = createMatroidTheoryEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('Matroid') && env.has('IndependentSet') && env.has('Circuit') && env.has('DualMatroid')
    })
  }

  return results
}
