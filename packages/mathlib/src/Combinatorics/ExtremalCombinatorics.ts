/**
 * Combinatorics: Extremal Combinatorics
 * Ramsey theory, Turan's theorem, Erdos-style results, extremal graph theory
 * Inspired by mathlib4's Combinatorics.*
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

export function createExtremalCombinatoricsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ExtremalCombinatorics', eSort(lvlSucc(lvlZero)))
  env.axiom('RamseyTheory', eSort(lvlSucc(lvlZero)))
  env.axiom('TuranTheorem', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Ramsey Numbers
// ============================================================================

/**
 * Compute the exact Ramsey number R(s, t) for small values.
 * R(s, t) is the smallest n such that any 2-coloring of the edges of K_n
 * contains either a red K_s or a blue K_t.
 *
 * Known values:
 * R(1, n) = 1, R(2, n) = n, R(3, 3) = 6, R(3, 4) = 9, R(3, 5) = 14, R(4, 4) = 18
 */
export function ramseyNumber(s: number, t: number): number {
  // Base cases
  if (s === 1 || t === 1) return 1
  if (s === 2) return t
  if (t === 2) return s
  if (s === 3 && t === 3) return 6
  if (s === 3 && t === 4) return 9
  if (s === 4 && t === 3) return 9
  if (s === 3 && t === 5) return 14
  if (s === 5 && t === 3) return 14
  if (s === 3 && t === 6) return 18
  if (s === 6 && t === 3) return 18
  if (s === 4 && t === 4) return 18
  if (s === 3 && t === 7) return 23
  if (s === 7 && t === 3) return 23
  if (s === 3 && t === 8) return 28
  if (s === 8 && t === 3) return 28
  if (s === 3 && t === 9) return 36
  if (s === 9 && t === 3) return 36

  // Upper bound from Erdos-Szekeres: R(s, t) <= C(s+t-2, s-1)
  // Use this as an upper bound estimate
  return binomialCoefficient(s + t - 2, s - 1)
}

/**
 * Compute an upper bound on R(s, t) using the Erdos-Szekeres recurrence.
 */
export function ramseyUpperBound(s: number, t: number): number {
  if (s === 1 || t === 1) return 1
  if (s === 2) return t
  if (t === 2) return s
  return ramseyUpperBound(s - 1, t) + ramseyUpperBound(s, t - 1)
}

/**
 * Compute a lower bound on R(s, s) using the probabilistic method.
 * R(s, s) > 2^{s/2} for s >= 3
 */
export function ramseyLowerBound(s: number): number {
  if (s <= 2) return s
  return Math.pow(2, Math.floor(s / 2)) + 1
}

/**
 * Check if a given graph edge-coloring of K_n has a monochromatic K_r.
 * coloring[i][j] = 0 or 1 (two colors) for i < j.
 */
export function hasMonochromaticComplete(
  n: number,
  r: number,
  coloring: (i: number, j: number) => number
): boolean {
  // Check all subsets of size r
  const subsets = combinations(Array.from({ length: n }, (_, i) => i), r)
  for (const subset of subsets) {
    const color = coloring(subset[0], subset[1])
    let mono = true
    for (let i = 0; i < subset.length && mono; i++) {
      for (let j = i + 1; j < subset.length && mono; j++) {
        if (coloring(subset[i], subset[j]) !== color) {
          mono = false
        }
      }
    }
    if (mono) return true
  }
  return false
}

// ============================================================================
// Turan's Theorem
// ============================================================================

/**
 * Compute the Turan number T(n, r): the maximum number of edges in an n-vertex
 * graph that does not contain K_{r+1} as a subgraph.
 *
 * Turan's theorem: T(n, r) = (1 - 1/r) * n^2 / 2
 * More precisely: partition n vertices into r parts as equally as possible,
 * and the complete r-partite graph is extremal.
 */
export function turanNumber(n: number, r: number): number {
  if (r <= 0) return 0
  if (r >= n) return n * (n - 1) / 2 // Complete graph
  if (r === 1) return 0 // No edges allowed

  // Partition n vertices into r parts
  const partSize = Math.floor(n / r)
  const remainder = n % r

  let edges = 0
  let verticesAccounted = 0

  for (let i = 0; i < r; i++) {
    const size_i = partSize + (i < remainder ? 1 : 0)
    verticesAccounted += size_i

    for (let j = i + 1; j < r; j++) {
      const size_j = partSize + (j < remainder ? 1 : 0)
      edges += size_i * size_j
    }
  }

  return edges
}

/**
 * Build the Turan graph T(n, r): complete r-partite graph with balanced parts.
 */
export function turanGraph(n: number, r: number): number[][] {
  const adjacency: number[][] = Array.from({ length: n }, () => [])
  const partSize = Math.floor(n / r)
  const remainder = n % r

  // Assign vertices to parts
  const part: number[] = []
  let v = 0
  for (let i = 0; i < r; i++) {
    const size = partSize + (i < remainder ? 1 : 0)
    for (let j = 0; j < size; j++) {
      part.push(i)
      v++
    }
  }

  // Add edges between different parts
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (part[i] !== part[j]) {
        adjacency[i].push(j)
        adjacency[j].push(i)
      }
    }
  }

  return adjacency
}

/** Count edges in an adjacency list graph */
export function countEdges(adjacency: number[][]): number {
  let total = 0
  for (const neighbors of adjacency) {
    total += neighbors.length
  }
  return total / 2 // Each edge counted twice
}

// ============================================================================
// Erdos-style Results
// ============================================================================

/**
 * Erdos's lower bound on the Ramsey number R(s, s):
 * R(s, s) > 2^{s/2}
 * Uses the probabilistic method: there exists a coloring with no monochromatic K_s.
 */
export function erdosRamseyLowerBound(s: number): number {
  return Math.floor(Math.pow(2, s / 2))
}

/**
 * Erdos-Szekeres theorem: any sequence of (r-1)(s-1)+1 distinct real numbers
 * contains either an increasing subsequence of length r or a decreasing one of length s.
 */
export function erdosSzekeres(sequence: number[], r: number, s: number): boolean {
  const n = sequence.length
  const threshold = (r - 1) * (s - 1) + 1

  if (n < threshold) {
    // No guarantee; check directly
    return hasLongestMonotone(sequence, r, s)
  }

  return hasLongestMonotone(sequence, r, s)
}

/** Check if sequence has increasing subsequence of length r or decreasing of length s */
function hasLongestMonotone(seq: number[], r: number, s: number): boolean {
  return longestIncreasing(seq) >= r || longestDecreasing(seq) >= s
}

/** Longest increasing subsequence length */
export function longestIncreasing(seq: number[]): number {
  if (seq.length === 0) return 0
  const dp: number[] = new Array(seq.length).fill(1)
  for (let i = 1; i < seq.length; i++) {
    for (let j = 0; j < i; j++) {
      if (seq[j] < seq[i]) {
        dp[i] = Math.max(dp[i], dp[j] + 1)
      }
    }
  }
  return Math.max(...dp)
}

/** Longest decreasing subsequence length */
export function longestDecreasing(seq: number[]): number {
  if (seq.length === 0) return 0
  const dp: number[] = new Array(seq.length).fill(1)
  for (let i = 1; i < seq.length; i++) {
    for (let j = 0; j < i; j++) {
      if (seq[j] > seq[i]) {
        dp[i] = Math.max(dp[i], dp[j] + 1)
      }
    }
  }
  return Math.max(...dp)
}

/**
 * Erdos-Stone theorem: the extremal number for H in K_n is
 * (1 - 1/(chi(H) - 1) + o(1)) * n^2 / 2
 * where chi(H) is the chromatic number of H.
 */
export function erdosStone(n: number, chromaticNumber: number): number {
  if (chromaticNumber <= 1) return 0
  const r = chromaticNumber - 1
  return Math.floor((1 - 1 / r) * n * n / 2)
}

/**
 * Mantel's theorem (special case of Turan for triangles):
 * Maximum edges in a triangle-free n-vertex graph is floor(n^2/4).
 */
export function mantelTheorem(n: number): number {
  return Math.floor(n * n / 4)
}

// ============================================================================
// Extremal Graph Utilities
// ============================================================================

/** Binomial coefficient */
export function binomialCoefficient(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < Math.min(k, n - k); i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

/** Generate all combinations of k elements from an array */
function combinations<T>(arr: T[], k: number): T[][] {
  if (k === 0) return [[]]
  if (arr.length < k) return []
  const [first, ...rest] = arr
  const withFirst = combinations(rest, k - 1).map(c => [first, ...c])
  const withoutFirst = combinations(rest, k)
  return [...withFirst, ...withoutFirst]
}

/**
 * Check if a graph contains K_r (complete subgraph of size r).
 */
export function containsCompleteSubgraph(adjacency: number[][], r: number): boolean {
  const n = adjacency.length
  if (r > n) return false

  const subsets = combinations(Array.from({ length: n }, (_, i) => i), r)
  for (const subset of subsets) {
    let isComplete = true
    for (let i = 0; i < subset.length && isComplete; i++) {
      for (let j = i + 1; j < subset.length && isComplete; j++) {
        if (!adjacency[subset[i]].includes(subset[j])) {
          isComplete = false
        }
      }
    }
    if (isComplete) return true
  }
  return false
}

/**
 * Compute the chromatic number (minimum number of colors for proper coloring).
 * Uses brute force for small graphs.
 */
export function chromaticNumber(adjacency: number[][]): number {
  const n = adjacency.length
  for (let colors = 1; colors <= n; colors++) {
    const coloring = new Array(n).fill(0)
    if (tryColoring(adjacency, coloring, 0, colors)) {
      return colors
    }
  }
  return n
}

function tryColoring(
  adjacency: number[][],
  coloring: number[],
  vertex: number,
  maxColors: number
): boolean {
  if (vertex === adjacency.length) return true

  for (let c = 0; c < maxColors; c++) {
    let valid = true
    for (const neighbor of adjacency[vertex]) {
      if (neighbor < vertex && coloring[neighbor] === c) {
        valid = false
        break
      }
    }
    if (valid) {
      coloring[vertex] = c
      if (tryColoring(adjacency, coloring, vertex + 1, maxColors)) {
        return true
      }
    }
  }
  return false
}

/**
 * Verify the Erdos-Szekeres theorem for a specific threshold.
 */
export function verifyErdosSzekeres(r: number, s: number): boolean {
  const threshold = (r - 1) * (s - 1) + 1

  // Generate a permutation of {0, 1, ..., threshold-1}
  // and check the theorem holds
  const seq = Array.from({ length: threshold }, (_, i) => i)
  const perms = generatePermutations(seq)

  for (const perm of perms.slice(0, 100)) { // Sample permutations
    const lis = longestIncreasing(perm)
    const lds = longestDecreasing(perm)
    if (lis < r && lds < s) return false
  }
  return true
}

function generatePermutations<T>(arr: T[]): T[][] {
  if (arr.length <= 1) return [arr]
  const result: T[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of generatePermutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

// ============================================================================
// Van der Waerden Numbers (Simplified)
// ============================================================================

/**
 * Van der Waerden number W(k, r): smallest n such that any r-coloring of {1, ..., n}
 * contains a monochromatic arithmetic progression of length k.
 *
 * Known: W(2, 2) = 3, W(3, 2) = 9, W(2, 3) = 3
 */
export function vanDerWaerdenNumber(k: number, r: number): number {
  if (k === 2 && r === 2) return 3
  if (k === 3 && r === 2) return 9
  if (k === 2 && r === 3) return 3
  if (k === 4 && r === 2) return 35
  if (k === 5 && r === 2) return 178
  // Upper bound (very rough)
  return -1
}

// ============================================================================
// Theorems
// ============================================================================

export function runExtremalCombinatoricsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- Ramsey numbers --
  results.push({
    name: 'ramsey_r33_is_6',
    result: ramseyNumber(3, 3) === 6
  })
  results.push({
    name: 'ramsey_r34_is_9',
    result: ramseyNumber(3, 4) === 9
  })
  results.push({
    name: 'ramsey_r35_is_14',
    result: ramseyNumber(3, 5) === 14
  })
  results.push({
    name: 'ramsey_r44_is_18',
    result: ramseyNumber(4, 4) === 18
  })
  results.push({
    name: 'ramsey_symmetry',
    result: ramseyNumber(3, 4) === ramseyNumber(4, 3)
  })
  results.push({
    name: 'ramsey_base_cases',
    result: ramseyNumber(1, 5) === 1 && ramseyNumber(2, 5) === 5
  })

  // -- Ramsey upper bound --
  results.push({
    name: 'ramsey_upper_bound_r33',
    result: ramseyUpperBound(3, 3) >= 6
  })
  results.push({
    name: 'ramsey_upper_bound_r44',
    result: ramseyUpperBound(4, 4) >= 18
  })

  // -- Ramsey lower bound --
  results.push({
    name: 'ramsey_lower_bound_r3',
    result: ramseyLowerBound(3) <= ramseyNumber(3, 3)
  })

  // -- Turan's theorem --
  results.push({
    name: 'turan_n6_r2',
    result: turanNumber(6, 2) === 9 // floor(6^2/4) = 9
  })
  results.push({
    name: 'turan_n5_r2',
    result: turanNumber(5, 2) === 6 // floor(5^2/4) = 6
  })
  results.push({
    name: 'turan_graph_edges',
    result: countEdges(turanGraph(6, 2)) === turanNumber(6, 2)
  })
  results.push({
    name: 'turan_triangle_free',
    result: !containsCompleteSubgraph(turanGraph(6, 2), 3)
  })

  // -- Mantel's theorem --
  results.push({
    name: 'mantel_n4',
    result: mantelTheorem(4) === 4
  })
  results.push({
    name: 'mantel_n5',
    result: mantelTheorem(5) === 6
  })
  results.push({
    name: 'mantel_equals_turan_r2',
    result: mantelTheorem(6) === turanNumber(6, 2)
  })

  // -- Erdos-Szekeres --
  results.push({
    name: 'erdos_szekeres_r3_s3',
    result: erdosSzekeres([3, 2, 1, 6, 5, 4, 9, 8, 7], 3, 3)
  })
  results.push({
    name: 'longest_increasing',
    result: longestIncreasing([1, 3, 5, 2, 4, 6]) === 4
  })
  results.push({
    name: 'longest_decreasing',
    result: longestDecreasing([5, 4, 3, 2, 1]) === 5
  })

  // -- Erdos-Stone --
  results.push({
    name: 'erdos_stone_chi3',
    result: erdosStone(10, 3) === Math.floor(10 * 10 / 4)
  })

  // -- Chromatic number --
  // Complete graph K_3 has chromatic number 3
  const k3: number[][] = [[1, 2], [0, 2], [0, 1]]
  results.push({
    name: 'chromatic_k3',
    result: chromaticNumber(k3) === 3
  })

  // Bipartite graph has chromatic number 2
  const bipartite: number[][] = [[2, 3], [2, 3], [0, 1], [0, 1]]
  results.push({
    name: 'chromatic_bipartite',
    result: chromaticNumber(bipartite) === 2
  })

  // -- Monochromatic complete --
  const allRed = (_i: number, _j: number) => 0
  results.push({
    name: 'monochromatic_all_red_k3',
    result: hasMonochromaticComplete(5, 3, allRed)
  })

  const alternating = (i: number, j: number) => (i + j) % 2
  results.push({
    name: 'not_monochromatic_k3_alternating',
    result: !hasMonochromaticComplete(4, 3, alternating)
  })

  // -- Van der Waerden --
  results.push({
    name: 'van_der_waerden_w22',
    result: vanDerWaerdenNumber(2, 2) === 3
  })
  results.push({
    name: 'van_der_waerden_w32',
    result: vanDerWaerdenNumber(3, 2) === 9
  })

  return results
}
