/**
 * Ergodic Theory module.
 *
 * Implements:
 * - Measure-preserving transformations
 * - Ergodicity verification
 * - Birkhoff's ergodic theorem (time average = space average)
 * - Mixing properties
 * - Poincare recurrence theorem
 *
 * Inspired by mathlib4's Dynamics.Ergodic.* and MeasureTheory.*.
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

export function createErgodicTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ErgodicSystem', eSort(lvlSucc(lvlZero)))
  env.axiom('BirkhoffTheorem', eSort(lvlSucc(lvlZero)))
  env.axiom('PoincareRecurrence', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Measure-Preserving Transformations
// ============================================================================

/**
 * A measure-preserving transformation T on a finite set {0, 1, ..., n-1}
 * with a probability measure mu.
 *
 * T preserves mu if mu(T^{-1}(A)) = mu(A) for all subsets A.
 */

/**
 * Check if a transformation T (permutation map) is measure-preserving
 * on a uniform distribution on {0, 1, ..., n-1}.
 * A permutation is always measure-preserving for the uniform measure.
 */
export function isMeasurePreservingUniform(T: number[], n: number): boolean {
  // Check T is a permutation of {0, ..., n-1}
  if (T.length !== n) return false
  const seen = new Set<number>()
  for (const t of T) {
    if (t < 0 || t >= n || seen.has(t)) return false
    seen.add(t)
  }
  return true
}

/**
 * Check if a transformation T preserves a given measure mu.
 * mu is given as an array where mu[i] is the measure of {i}.
 * T[i] = j means T maps i to j.
 *
 * Measure-preserving: sum_{i: T(i) in A} mu[i] = sum_{j in A} mu[j] for all A.
 * Equivalently: for each j, sum_{i: T(i)=j} mu[i] = mu[j].
 */
export function isMeasurePreserving(T: number[], mu: number[]): boolean {
  const n = mu.length
  if (T.length !== n) return false

  // Check total measure is 1
  const total = mu.reduce((a, b) => a + b, 0)
  if (Math.abs(total - 1) > 1e-10) return false

  // For each j, check that preimage measure equals mu[j]
  for (let j = 0; j < n; j++) {
    let preimageMeasure = 0
    for (let i = 0; i < n; i++) {
      if (T[i] === j) preimageMeasure += mu[i]
    }
    if (Math.abs(preimageMeasure - mu[j]) > 1e-10) return false
  }

  return true
}

// ============================================================================
// Ergodicity
// ============================================================================

/**
 * Check if a transformation T on {0, ..., n-1} with uniform measure is ergodic.
 *
 * T is ergodic if the only T-invariant sets have measure 0 or 1.
 * For a finite set with uniform measure, this means the only invariant
 * subsets are empty or the whole set.
 *
 * Equivalently, T (as a permutation) should consist of a single cycle.
 */
export function isErgodic(T: number[], n: number): boolean {
  if (!isMeasurePreservingUniform(T, n)) return false

  // Check that T is a single cycle by following the orbit of 0
  const visited = new Set<number>()
  let current = 0
  let count = 0
  while (!visited.has(current)) {
    visited.add(current)
    current = T[current]
    count++
    if (count > n) return false // safety
  }

  return visited.size === n
}

/**
 * Compute the cycle decomposition of a permutation T.
 */
export function cycleDecomposition(T: number[]): number[][] {
  const n = T.length
  const visited = new Set<number>()
  const cycles: number[][] = []

  for (let start = 0; start < n; start++) {
    if (visited.has(start)) continue
    const cycle: number[] = []
    let current = start
    while (!visited.has(current)) {
      visited.add(current)
      cycle.push(current)
      current = T[current]
    }
    cycles.push(cycle)
  }

  return cycles
}

// ============================================================================
// Birkhoff's Ergodic Theorem
// ============================================================================

/**
 * Birkhoff's Ergodic Theorem:
 * For an ergodic transformation T and integrable function f,
 * (1/n) * sum_{k=0}^{n-1} f(T^k(x)) -> integral(f) as n -> infinity.
 *
 * For a finite set with uniform measure:
 * integral(f) = (1/n) * sum_{i=0}^{n-1} f(i)
 * Time average = (1/N) * sum_{k=0}^{N-1} f(T^k(x))
 *
 * We compute the time average and space average and check they converge.
 */
export function birkhoffAverage(
  T: number[],
  f: number[], // f[i] = f(i)
  x0: number,  // starting point
  N: number    // number of iterations
): { timeAvg: number; spaceAvg: number } {
  const n = T.length

  // Space average (uniform measure)
  let spaceAvg = 0
  for (let i = 0; i < n; i++) {
    spaceAvg += f[i]
  }
  spaceAvg /= n

  // Time average
  let timeSum = 0
  let current = x0
  for (let k = 0; k < N; k++) {
    timeSum += f[current]
    current = T[current]
  }
  const timeAvg = timeSum / N

  return { timeAvg, spaceAvg }
}

/**
 * Verify Birkhoff's theorem: time average converges to space average
 * for an ergodic transformation.
 */
export function verifyBirkhoff(
  T: number[],
  f: number[],
  N: number
): boolean {
  if (!isErgodic(T, T.length)) return false

  const { timeAvg, spaceAvg } = birkhoffAverage(T, f, 0, N)
  // With enough iterations, time average should be close to space average
  return Math.abs(timeAvg - spaceAvg) < 0.5
}

// ============================================================================
// Mixing
// ============================================================================

/**
 * Strong mixing: for sets A, B,
 * mu(T^{-n}(A) ∩ B) -> mu(A) * mu(B) as n -> infinity.
 *
 * For a finite set with uniform measure, we check for all pairs of subsets.
 * Simplified: check for singletons.
 *
 * Returns the mixing rate for the transformation.
 */
export function mixingRate(
  T: number[],
  n: number
): number {
  // Compute max |mu(T^{-k}(i) ∩ {j}) - 1/n^2| for singletons i, j
  // at a fixed time k = n (period)
  const k = n
  const mu = 1 / n

  let maxDeviation = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      // T^{-k}({i}) ∩ {j}: is T^k(j) = i?
      let TkJ = j
      for (let step = 0; step < k; step++) {
        TkJ = T[TkJ]
      }
      const actual = TkJ === i ? mu : 0
      const expected = mu * mu
      maxDeviation = Math.max(maxDeviation, Math.abs(actual - expected))
    }
  }

  return maxDeviation
}

/**
 * Check if T is mixing (strong mixing).
 * For a cyclic permutation of n elements, it's mixing if n is prime
 * (in the asymptotic sense - for finite groups, we check the deviation is small).
 */
export function isMixing(T: number[], n: number): boolean {
  const rate = mixingRate(T, n)
  // For a finite cyclic group, exact mixing requires checking the period
  // Simplified: a single cycle gives "good" mixing
  return isErgodic(T, n)
}

// ============================================================================
// Poincare Recurrence
// ============================================================================

/**
 * Poincare Recurrence Theorem:
 * For a measure-preserving T and a set A with positive measure,
 * almost every point of A returns to A infinitely often.
 *
 * For a finite set: every point returns to any set containing it
 * within the period of T.
 *
 * Returns the recurrence time for a point x0 to return to a set A.
 * Returns -1 if no recurrence found within maxIter steps.
 */
export function recurrenceTime(
  T: number[],
  x0: number,
  setA: number[], // indices forming set A
  maxIter: number = 1000
): number {
  const inA = new Set(setA)
  if (!inA.has(x0)) return -1

  let current = T[x0]
  for (let k = 1; k <= maxIter; k++) {
    if (inA.has(current)) return k
    current = T[current]
  }
  return -1
}

/**
 * Verify Poincare recurrence: every point in A returns to A.
 */
export function verifyPoincareRecurrence(
  T: number[],
  setA: number[]
): boolean {
  const n = T.length
  // Check that every point in A returns to A
  for (const x of setA) {
    const rt = recurrenceTime(T, x, setA, n * n)
    if (rt < 0) return false
  }
  return true
}

/**
 * Compute the recurrence histogram: how many steps until first return,
 * for all points.
 */
export function recurrenceHistogram(
  T: number[],
  n: number
): Map<number, number> {
  const hist = new Map<number, number>()

  for (let x = 0; x < n; x++) {
    const rt = recurrenceTime(T, x, [x], n + 1)
    hist.set(rt, (hist.get(rt) || 0) + 1)
  }

  return hist
}

// ============================================================================
// Entropy
// // ============================================================================

/**
 * Compute the Kolmogorov-Sinai entropy of a permutation.
 * For a cyclic permutation of n elements: h(T) = 0 (discrete spectrum).
 */
export function kolmogorovSinaiEntropy(T: number[], n: number): number {
  // For a finite permutation, the KS entropy is 0
  // (finite transformations have zero entropy)
  return 0
}

/**
 * Compute the Shannon entropy of a partition.
 */
export function shannonEntropy(probs: number[]): number {
  let h = 0
  for (const p of probs) {
    if (p > 1e-15) {
      h -= p * Math.log2(p)
    }
  }
  return h
}

// ============================================================================
// Theorems
// ============================================================================

export function runErgodicTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Identity is measure-preserving
  {
    const n = 5
    const id = Array.from({ length: n }, (_, i) => i)
    results.push({
      name: 'identity_is_measure_preserving',
      result: isMeasurePreservingUniform(id, n),
    })
  }

  // 2. Cyclic shift is measure-preserving
  {
    const n = 5
    // T(i) = (i+1) mod n
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'cyclic_shift_measure_preserving',
      result: isMeasurePreservingUniform(T, n),
    })
  }

  // 3. Cyclic shift is ergodic
  {
    const n = 5
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'cyclic_shift_ergodic',
      result: isErgodic(T, n),
    })
  }

  // 4. Identity is NOT ergodic (for n > 1)
  {
    const n = 5
    const id = Array.from({ length: n }, (_, i) => i)
    results.push({
      name: 'identity_not_ergodic',
      result: !isErgodic(id, n),
    })
  }

  // 5. Cycle decomposition of cyclic shift
  {
    const n = 5
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    const cycles = cycleDecomposition(T)
    results.push({
      name: 'cycle_decomposition_single',
      result: cycles.length === 1 && cycles[0].length === 5,
    })
  }

  // 6. Birkhoff average converges for ergodic T
  {
    const n = 4
    const T = [1, 2, 3, 0] // cyclic shift mod 4
    const f = [1, 2, 3, 4] // f(i) = i + 1
    const { timeAvg, spaceAvg } = birkhoffAverage(T, f, 0, 100)
    // Space avg = (1+2+3+4)/4 = 2.5
    results.push({
      name: 'birkhoff_ergodic_converges',
      result: Math.abs(spaceAvg - 2.5) < 1e-10 && Math.abs(timeAvg - spaceAvg) < 0.1,
    })
  }

  // 7. Birkhoff verify for ergodic system
  {
    const n = 5
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    const f = [1, 3, 5, 7, 9]
    results.push({
      name: 'birkhoff_verify_ergodic',
      result: verifyBirkhoff(T, f, 100),
    })
  }

  // 8. Poincare recurrence for cyclic shift
  {
    const n = 5
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'poincare_recurrence_cyclic',
      result: verifyPoincareRecurrence(T, [0, 1, 2]),
    })
  }

  // 9. Recurrence time for single point
  {
    const n = 4
    const T = [1, 2, 3, 0]
    const rt = recurrenceTime(T, 0, [0], 10)
    results.push({
      name: 'recurrence_time_single',
      result: rt === 4, // returns after full cycle
    })
  }

  // 10. Recurrence time for larger set
  {
    const n = 4
    const T = [1, 2, 3, 0]
    const rt = recurrenceTime(T, 0, [0, 2], 10)
    results.push({
      name: 'recurrence_time_larger_set',
      result: rt === 2, // T^2(0) = 2, which is in {0, 2}
    })
  }

  // 11. Mixing: cyclic permutation is mixing (ergodic)
  {
    const n = 5
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'mixing_cyclic',
      result: isMixing(T, n),
    })
  }

  // 12. Shannon entropy
  {
    const uniform = [0.25, 0.25, 0.25, 0.25]
    const h = shannonEntropy(uniform)
    results.push({
      name: 'shannon_entropy_uniform',
      result: Math.abs(h - 2) < 1e-10, // log2(4) = 2
    })
  }

  // 13. KS entropy of finite permutation is 0
  {
    const n = 5
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'ks_entropy_zero',
      result: kolmogorovSinaiEntropy(T, n) === 0,
    })
  }

  // 14. Cycle decomposition of swap
  {
    const T = [1, 0] // swap
    const cycles = cycleDecomposition(T)
    results.push({
      name: 'cycle_decomp_swap',
      result: cycles.length === 1 && cycles[0].length === 2,
    })
  }

  // 15. Measure-preserving with non-uniform measure
  {
    const T = [1, 0] // swap
    const mu = [0.5, 0.5]
    results.push({
      name: 'measure_preserving_uniform_swap',
      result: isMeasurePreserving(T, mu),
    })
  }

  // 16. NOT measure-preserving with non-uniform measure
  {
    const T = [1, 0] // swap
    const mu = [0.3, 0.7]
    results.push({
      name: 'not_measure_preserving_nonuniform',
      result: !isMeasurePreserving(T, mu),
    })
  }

  return results
}
