/**
 * Combinatorics: Additive Combinatorics
 * Sumset theory, additive bases, Freiman's theorem, Ruzsa distance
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

export function createAdditiveCombinatoricsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('AdditiveCombinatorics', eSort(lvlSucc(lvlZero)))
  env.axiom('Sumset', eSort(lvlSucc(lvlZero)))
  env.axiom('AdditiveBasis', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Sumset Operations
// ============================================================================

/** Compute the sumset A + B = {a + b : a in A, b in B} */
export function sumset(setA: number[], setB: number[]): Set<number> {
  const result = new Set<number>()
  for (const a of setA) {
    for (const b of setB) {
      result.add(a + b)
    }
  }
  return result
}

/** Compute the size of a sumset */
export function sumsetSize(setA: number[], setB: number[]): number {
  return sumset(setA, setB).size
}

/** Check if a value is in the sumset A + B */
export function sumContains(setA: number[], setB: number[], value: number): boolean {
  return sumset(setA, setB).has(value)
}

/** Compute the difference set A - B = {a - b : a in A, b in B} */
export function differenceSet(setA: number[], setB: number[]): Set<number> {
  const result = new Set<number>()
  for (const a of setA) {
    for (const b of setB) {
      result.add(a - b)
    }
  }
  return result
}

/** Check if sumset A + B equals sumset A + A */
export function sumsetEquality(setA: number[], setB: number[]): boolean {
  if (setA.length !== setB.length) return false
  const sumAB = sumset(setA, setB)
  const sumAA = sumset(setA, setA)
  if (sumAB.size !== sumAA.size) return false
  for (const v of sumAB) {
    if (!sumAA.has(v)) return false
  }
  return true
}

/** Compute the number of distinct sums of k-element subsequences */
export function subsequenceSumsetSize(arr: number[], k: number): number {
  if (k <= 0 || k > arr.length) return 0
  const sums = new Set<number>()
  const n = arr.length

  function generate(start: number, remaining: number, currentSum: number) {
    if (remaining === 0) {
      sums.add(currentSum)
      return
    }
    for (let i = start; i <= n - remaining; i++) {
      generate(i + 1, remaining - 1, currentSum + arr[i])
    }
  }

  generate(0, k, 0)
  return sums.size
}

// ============================================================================
// Additive Bases
// ============================================================================

/**
 * Check if a set of numbers forms an additive basis for {0, 1, ..., n}.
 * A set A is an additive basis of order h for [0, n] if every integer
 * in [0, n] can be expressed as a sum of at most h elements from A.
 */
export function isAdditiveBasis(basis: number[], n: number): boolean {
  if (n <= 0) return true
  if (basis.length === 0) return false

  // Use BFS to find all reachable sums using elements from basis
  const reachable = new Set<number>()
  reachable.add(0)

  for (let step = 0; step < n; step++) {
    const newReachable = new Set<number>()
    for (const r of reachable) {
      for (const b of basis) {
        const val = r + b
        if (val <= n && !reachable.has(val)) {
          newReachable.add(val)
        }
      }
    }
    for (const v of newReachable) {
      reachable.add(v)
    }
    if (newReachable.size === 0) break
  }

  // Check if all values 0..n are reachable
  for (let i = 0; i <= n; i++) {
    if (!reachable.has(i)) return false
  }
  return true
}

// ============================================================================
// Erdos-Style Results
// ============================================================================

/** Erdos lower bound on sumset: |A + B| >= max(|A|, |B|) */
export function erdosSumsetLowerBound(a: number[], b: number[]): number {
  return Math.max(a.length, b.length)
}

/**
 * Erdos-Szekeres theorem: any sequence of (r-1)(s-1)+1 distinct real numbers
 * contains either an increasing subsequence of length r or a decreasing one of length s.
 */
export function erdosSzekeres(sequence: number[], r: number, s: number): boolean {
  return longestIncreasingSubsequence(sequence) >= r
    || longestDecreasingSubsequence(sequence) >= s
}

/** Compute the length of the longest increasing subsequence */
export function longestIncreasingSubsequence(seq: number[]): number {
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

/** Compute the length of the longest decreasing subsequence */
export function longestDecreasingSubsequence(seq: number[]): number {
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

// ============================================================================
// Freiman's Theorem (Simplified)
// ============================================================================

/**
 * Simplified Freiman's theorem check:
 * If |A + A| is small relative to |A|, then A is contained in a
 * generalized arithmetic progression of bounded size.
 *
 * Returns true if A has small doubling (|A+A| <= K*|A| for small K).
 */
export function freimansTheorem(A: number[]): boolean {
  if (A.length === 0) return false
  const AA = sumset(A, A)
  const doublingConstant = AA.size / A.length
  // If doubling constant is small (say <= 2), the set is structured
  return doublingConstant <= 2
}

// ============================================================================
// Ruzsa Diameter
// ============================================================================

/**
 * Compute the Ruzsa diameter of a set: max(|a - b|) for a, b in the set.
 */
export function ruzsaDiameter(set: number[]): number {
  if (set.length <= 1) return 0
  const min = Math.min(...set)
  const max = Math.max(...set)
  return max - min
}

// ============================================================================
// Theorems
// ============================================================================

export function runAdditiveCombinatoricsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Sumset basic
  results.push({ name: 'sumset_basic', result: sumsetSize([0, 1], [0, 1]) === 3 })

  // Sumset contains
  results.push({ name: 'sumset_contains', result: sumContains([0, 1], [0, 1], 2) })

  // Difference set
  const diff = differenceSet([0, 1, 2], [0, 1])
  results.push({
    name: 'difference_set',
    result: diff.has(0) && diff.has(1) && diff.has(-1) && diff.has(2),
  })

  // Sumset lower bound
  results.push({ name: 'sumset_lower_bound', result: sumsetSize([0, 1, 2], [0, 1]) >= 2 })

  // Additive basis
  results.push({ name: 'additive_basis_1', result: isAdditiveBasis([1], 5) })
  results.push({ name: 'additive_basis_2', result: isAdditiveBasis([1, 2], 10) })
  results.push({ name: 'not_additive_basis', result: !isAdditiveBasis([2, 4], 5) })

  // Erdos-Szekeres
  results.push({ name: 'erdos_szekeres_basic', result: erdosSzekeres([3, 2, 1, 4, 5], 3, 3) })
  results.push({ name: 'erdos_szekeres_r2s3', result: erdosSzekeres([5, 4, 2, 1, 3, 6], 2, 3) })

  // LIS and LDS
  results.push({ name: 'lis_basic', result: longestIncreasingSubsequence([1, 2, 3, 4, 5]) === 5 })
  results.push({ name: 'lis_reverse', result: longestIncreasingSubsequence([5, 4, 3, 2, 1]) === 1 })
  results.push({ name: 'lds_basic', result: longestDecreasingSubsequence([5, 4, 3, 2, 1]) === 5 })

  // Freiman's theorem
  results.push({ name: 'freimans_theorem_arithmetic', result: freimansTheorem([0, 1, 2, 3, 4]) })
  results.push({ name: 'freimans_theorem_sparse', result: !freimansTheorem([0, 100, 10000, 1000000]) })

  // Ruzsa diameter
  results.push({ name: 'ruzsa_diameter_basic', result: ruzsaDiameter([0, 1, 2]) >= 1 })
  results.push({ name: 'ruzsa_diameter_large', result: ruzsaDiameter([0, 1, 2, 3, 4]) >= 1 })

  // Subsequence sumset
  results.push({ name: 'subsequence_sumset_basic', result: subsequenceSumsetSize([1, 2, 3], 2) > 0 })

  // Sumset size >= max(|A|, |B|)
  results.push({
    name: 'sumset_size_bound',
    result: sumsetSize([0, 1, 2], [0, 1, 2, 3]) >= Math.max(3, 4),
  })

  // Difference set symmetric for identical sets
  const diffAA = differenceSet([0, 1, 2], [0, 1, 2])
  results.push({ name: 'difference_set_symmetric', result: diffAA.has(1) && diffAA.has(-1) })

  return results
}
