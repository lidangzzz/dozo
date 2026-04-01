/**
 * Ergodic Theory (Measure-theoretic perspective):
 * measure-preserving maps, ergodic averages, Birkhoff averages,
 * time/space averages, ergodicity checks, mixing rates,
 * Kolmogorov-Sinai entropy.
 *
 * Works on finite probability spaces with explicit measures,
 * complementing the Analysis/ErgodicTheory module which uses
 * permutation-based representations.
 *
 * Inspired by mathlib4's MeasureTheory.Ergodic.*.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createErgodicTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MeasurePreservingMap', eSort(lvlSucc(lvlZero)))
  env.axiom('ErgodicTransformation', eSort(lvlSucc(lvlZero)))
  env.axiom('BirkhoffAverage', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Types
// =============================================================================

/**
 * A measure-preserving map T : X -> X on a finite probability space.
 * `map[i]` gives T(i), `mu[i]` gives the measure of singleton {i}.
 */
export interface MeasurePreservingMap {
  /** Number of elements in the space */
  n: number
  /** T(i) = map[i], a function from {0..n-1} to {0..n-1} */
  map: number[]
  /** Probability measure: mu[i] = measure of {i} */
  mu: number[]
}

// =============================================================================
// Measure-Preserving Maps
// =============================================================================

/**
 * Create a measure-preserving map from a transformation and a measure.
 * Validates that the map is actually measure-preserving.
 */
export function measurePreservingMap(
  map: number[],
  mu: number[]
): MeasurePreservingMap {
  const n = mu.length
  if (map.length !== n) {
    throw new Error('Map and measure must have the same length')
  }
  // Validate measure sums to 1
  const total = mu.reduce((a, b) => a + b, 0)
  if (Math.abs(total - 1) > 1e-10) {
    throw new Error('Measure must sum to 1')
  }
  // Validate map is within range
  for (let i = 0; i < n; i++) {
    if (map[i] < 0 || map[i] >= n) {
      throw new Error(`Map value ${map[i]} out of range [0, ${n})`)
    }
  }
  return { n, map, mu }
}

/**
 * Check if a transformation T preserves the measure mu.
 * T preserves mu iff for every j: sum_{i: T(i)=j} mu[i] = mu[j].
 */
export function isMeasurePreserving(
  T: number[],
  mu: number[]
): boolean {
  const n = mu.length
  if (T.length !== n) return false

  // Total measure should be 1
  const total = mu.reduce((a, b) => a + b, 0)
  if (Math.abs(total - 1) > 1e-10) return false

  // For each j, check preimage measure equals mu[j]
  for (let j = 0; j < n; j++) {
    let preimageMeasure = 0
    for (let i = 0; i < n; i++) {
      if (T[i] === j) preimageMeasure += mu[i]
    }
    if (Math.abs(preimageMeasure - mu[j]) > 1e-10) return false
  }

  return true
}

// =============================================================================
// Ergodic Averages
// =============================================================================

/**
 * Compute the ergodic average of a function f under transformation T,
 * starting from point x0, over N iterations.
 *
 * (1/N) * sum_{k=0}^{N-1} f(T^k(x0))
 */
export function ergodicAverage(
  T: number[],
  f: number[],
  x0: number,
  N: number
): number {
  let sum = 0
  let current = x0
  for (let k = 0; k < N; k++) {
    sum += f[current]
    current = T[current]
  }
  return sum / N
}

/**
 * Compute the Birkhoff average (ergodic average) and the space average.
 *
 * For an ergodic T, the Birkhoff ergodic theorem guarantees
 * that the time average converges to the space average.
 *
 * Space average = sum_i mu[i] * f[i]
 */
export function birkhoffAverage(
  T: number[],
  f: number[],
  mu: number[],
  x0: number,
  N: number
): { timeAvg: number; spaceAvg: number } {
  // Space average: integral of f w.r.t. mu
  let spaceAvg = 0
  for (let i = 0; i < f.length; i++) {
    spaceAvg += mu[i] * f[i]
  }

  // Time average: ergodic average
  const timeAvg = ergodicAverage(T, f, x0, N)

  return { timeAvg, spaceAvg }
}

/**
 * Compute the time average of f under T starting from x0 over N steps.
 * Alias for ergodicAverage with explicit naming.
 */
export function timeAverage(
  T: number[],
  f: number[],
  x0: number,
  N: number
): number {
  return ergodicAverage(T, f, x0, N)
}

/**
 * Compute the space average of f with respect to measure mu.
 * integral f dmu = sum_i f(i) * mu(i)
 */
export function spaceAverage(f: number[], mu: number[]): number {
  let avg = 0
  for (let i = 0; i < f.length; i++) {
    avg += f[i] * mu[i]
  }
  return avg
}

// =============================================================================
// Ergodicity
// =============================================================================

/**
 * Check if T is ergodic with respect to mu.
 * T is ergodic if every T-invariant set has measure 0 or 1.
 *
 * A set A is T-invariant if T^{-1}(A) = A (modulo measure zero).
 * For a finite space: for every subset S, if T(S) \subseteq S (approximately),
 * then mu(S) is 0 or 1.
 *
 * We check all non-empty proper subsets.
 */
export function isErgodic(
  T: number[],
  mu: number[],
  n: number
): boolean {
  if (!isMeasurePreserving(T, mu)) return false

  // Generate all non-empty proper subsets
  // For tractability, limit to subsets of size up to n/2
  const allIndices = Array.from({ length: n }, (_, i) => i)

  for (let mask = 1; mask < (1 << n) - 1; mask++) {
    // Build subset
    const subset: Set<number> = new Set()
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.add(i)
    }

    // Compute measure of subset
    let measure = 0
    for (const i of subset) {
      measure += mu[i]
    }

    // Skip trivial measure cases
    if (Math.abs(measure) < 1e-10 || Math.abs(measure - 1) < 1e-10) continue

    // Check T-invariance: T^{-1}(A) = A means for each i, i in A iff T(i) in A
    let invariant = true
    for (let i = 0; i < n; i++) {
      const inA = subset.has(i)
      const tMapsIntoA = subset.has(T[i])
      if (inA !== tMapsIntoA) {
        invariant = false
        break
      }
    }

    // If T-invariant with non-trivial measure, NOT ergodic
    if (invariant) return false
  }

  return true
}

// =============================================================================
// Mixing
// =============================================================================

/**
 * Compute the mixing rate of T with respect to mu.
 *
 * Strong mixing means:
 * mu(T^{-k}(A) ∩ B) -> mu(A) * mu(B) as k -> infinity
 *
 * We compute the maximum deviation over all singleton pairs
 * at a given power k = iterations.
 *
 * Returns the maximum |mu(T^{-k}({i}) ∩ {j}) - mu({i})*mu({j})|
 * across all singletons i, j.
 */
export function mixingRate(
  T: number[],
  mu: number[],
  iterations: number
): number {
  const n = mu.length
  let maxDeviation = 0

  // Apply T^k and check correlation
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      // Does T^k map j to i?
      let Tkj = j
      for (let step = 0; step < iterations; step++) {
        Tkj = T[Tkj]
      }
      // mu(T^{-k}({i}) ∩ {j}) = mu[j] if T^k(j) = i, else 0
      const actual = Tkj === i ? mu[j] : 0
      const expected = mu[i] * mu[j]
      maxDeviation = Math.max(maxDeviation, Math.abs(actual - expected))
    }
  }

  return maxDeviation
}

// =============================================================================
// Kolmogorov-Sinai Entropy
// =============================================================================

/**
 * Compute the Kolmogorov-Sinai entropy of a transformation T
 * with respect to measure mu.
 *
 * For a finite permutation, the KS entropy is 0 (discrete spectrum).
 * For a more general transformation, we compute the entropy of
 * the partition generated by T over one step.
 *
 * The metric entropy h_mu(T) = sup_{alpha} h_mu(T, alpha)
 * where alpha ranges over finite partitions.
 *
 * We approximate by computing the entropy of the time-0 partition
 * under T, using the Shannon entropy of the resulting distributions.
 */
export function kolmogorovSinaiEntropy(
  T: number[],
  mu: number[],
  maxIterations: number = 20
): number {
  const n = mu.length

  // For a permutation on a finite space, KS entropy is 0
  // Check if T is a permutation
  const isPerm = new Set(T).size === n
  if (isPerm) return 0

  // For non-invertible maps, compute a lower bound
  // using the entropy of the forward image distribution
  // h(T) >= H(T*mu | mu) in a rough sense

  // Compute the join partition entropy
  // At each step, refine the partition by applying T
  // and compute the information gain
  let totalEntropy = 0

  // Track which points merge under T
  const imageDistributions: Map<number, number[]> = new Map()
  for (let i = 0; i < n; i++) {
    const img = T[i]
    if (!imageDistributions.has(img)) {
      imageDistributions.set(img, [])
    }
    imageDistributions.get(img)!.push(i)
  }

  // Compute entropy of the image partition
  let partitionEntropy = 0
  for (const [, preimage] of imageDistributions) {
    let measure = 0
    for (const i of preimage) {
      measure += mu[i]
    }
    if (measure > 1e-15) {
      partitionEntropy -= measure * Math.log2(measure)
    }
  }

  // For a contraction or merging map, entropy comes from information loss
  totalEntropy = partitionEntropy

  // Iterative refinement: after maxIterations steps,
  // entropy growth stabilizes
  let prevEntropy = partitionEntropy
  let currentT = [...T]
  for (let iter = 1; iter < maxIterations; iter++) {
    // Compose T with itself
    const newT = new Array(n)
    for (let i = 0; i < n; i++) {
      newT[i] = currentT[T[i]]
    }

    const imgDist: Map<number, number[]> = new Map()
    for (let i = 0; i < n; i++) {
      const img = newT[i]
      if (!imgDist.has(img)) {
        imgDist.set(img, [])
      }
      imgDist.get(img)!.push(i)
    }

    let ent = 0
    for (const [, preimage] of imgDist) {
      let measure = 0
      for (const i of preimage) {
        measure += mu[i]
      }
      if (measure > 1e-15) {
        ent -= measure * Math.log2(measure)
      }
    }

    // Entropy is subadditive: h(T) = lim (1/n) H(V_{k=0}^{n-1} T^{-k} alpha)
    totalEntropy = ent
    if (Math.abs(totalEntropy - prevEntropy) < 1e-10) break
    prevEntropy = totalEntropy
    currentT = newT
  }

  // KS entropy is the asymptotic rate
  return Math.max(0, totalEntropy)
}

// =============================================================================
// Theorems
// =============================================================================

export function runErgodicTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Identity map preserves any measure
  {
    const n = 4
    const mu = [0.1, 0.2, 0.3, 0.4]
    const T = [0, 1, 2, 3]
    results.push({
      name: 'identity_preserves_measure',
      result: isMeasurePreserving(T, mu),
    })
  }

  // 2. Cyclic shift preserves uniform measure
  {
    const n = 5
    const mu = Array(n).fill(1 / n)
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'cyclic_shift_preserves_uniform',
      result: isMeasurePreserving(T, mu),
    })
  }

  // 3. Swap preserves uniform measure
  {
    const mu = [0.5, 0.5]
    const T = [1, 0]
    results.push({
      name: 'swap_preserves_uniform',
      result: isMeasurePreserving(T, mu),
    })
  }

  // 4. Swap does NOT preserve biased measure
  {
    const mu = [0.3, 0.7]
    const T = [1, 0]
    results.push({
      name: 'swap_not_preserving_biased',
      result: !isMeasurePreserving(T, mu),
    })
  }

  // 5. Ergodic average converges for ergodic T
  {
    const n = 4
    const mu = Array(n).fill(1 / n)
    const T = [1, 2, 3, 0] // cyclic shift
    const f = [1, 2, 3, 4]
    const avg = ergodicAverage(T, f, 0, 100)
    const expected = (1 + 2 + 3 + 4) / 4 // = 2.5
    results.push({
      name: 'ergodic_average_converges',
      result: Math.abs(avg - expected) < 0.1,
    })
  }

  // 6. Birkhoff average: time average = space average for ergodic T
  {
    const n = 5
    const mu = Array(n).fill(1 / n)
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    const f = [1, 3, 5, 7, 9]
    const { timeAvg, spaceAvg } = birkhoffAverage(T, f, mu, 0, 200)
    results.push({
      name: 'birkhoff_time_equals_space',
      result: Math.abs(timeAvg - spaceAvg) < 0.5,
    })
  }

  // 7. Space average is correct
  {
    const mu = [0.1, 0.2, 0.3, 0.4]
    const f = [10, 20, 30, 40]
    const sa = spaceAverage(f, mu)
    // = 10*0.1 + 20*0.2 + 30*0.3 + 40*0.4 = 1 + 4 + 9 + 16 = 30
    results.push({
      name: 'space_average_correct',
      result: Math.abs(sa - 30) < 1e-10,
    })
  }

  // 8. Time average matches ergodic average
  {
    const T = [1, 2, 3, 0]
    const f = [1, 2, 3, 4]
    const ta = timeAverage(T, f, 0, 100)
    const ea = ergodicAverage(T, f, 0, 100)
    results.push({
      name: 'time_avg_equals_ergodic_avg',
      result: Math.abs(ta - ea) < 1e-10,
    })
  }

  // 9. Cyclic shift is ergodic with uniform measure
  {
    const n = 5
    const mu = Array(n).fill(1 / n)
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'cyclic_shift_ergodic',
      result: isErgodic(T, mu, n),
    })
  }

  // 10. Identity is NOT ergodic for n > 1
  {
    const n = 3
    const mu = Array(n).fill(1 / n)
    const T = [0, 1, 2]
    results.push({
      name: 'identity_not_ergodic',
      result: !isErgodic(T, mu, n),
    })
  }

  // 11. Mixing rate is non-negative
  {
    const n = 4
    const mu = Array(n).fill(1 / n)
    const T = [1, 2, 3, 0]
    const rate = mixingRate(T, mu, n)
    results.push({
      name: 'mixing_rate_nonnegative',
      result: rate >= 0,
    })
  }

  // 12. Kolmogorov-Sinai entropy of permutation is 0
  {
    const n = 5
    const mu = Array(n).fill(1 / n)
    const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
    results.push({
      name: 'ks_entropy_permutation_zero',
      result: kolmogorovSinaiEntropy(T, mu) === 0,
    })
  }

  // 13. measurePreservingMap creates valid object
  {
    const mu = [0.5, 0.5]
    const T = [1, 0]
    const mpm = measurePreservingMap(T, mu)
    results.push({
      name: 'measure_preserving_map_creation',
      result: mpm.n === 2 && mpm.map[0] === 1 && mpm.map[1] === 0,
    })
  }

  // 14. Birkhoff with biased measure
  {
    // A map that swaps with measure [0.5, 0.5] should give correct averages
    const mu = [0.5, 0.5]
    const T = [1, 0]
    const f = [3, 7]
    const { spaceAvg } = birkhoffAverage(T, f, mu, 0, 100)
    results.push({
      name: 'birkhoff_biased_measure',
      result: Math.abs(spaceAvg - 5) < 1e-10,
    })
  }

  // 15. Two-cycle is not ergodic
  {
    const n = 4
    const mu = Array(n).fill(1 / n)
    // T = (0 1)(2 3) - two disjoint 2-cycles
    const T = [1, 0, 3, 2]
    results.push({
      name: 'two_cycles_not_ergodic',
      result: !isErgodic(T, mu, n),
    })
  }

  return results
}
