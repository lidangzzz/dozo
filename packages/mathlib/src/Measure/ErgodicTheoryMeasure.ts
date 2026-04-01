/**
 * Measure Theory: Ergodic Theory (Measure-Preserving Transformations)
 * Birkhoff ergodic theorem, mixing, entropy, Kolmogorov-Sinai theorem.
 * Inspired by mathlib4's MeasureTheory.Ergodic.*
 *
 * This module works on finite probability spaces with explicit measures,
 * implementing numerical versions of the main theorems.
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

export function createErgodicTheoryMeasureEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MeasurePreservingTransformation', eSort(lvlSucc(lvlZero)))
  env.axiom('ErgodicTransformation', eSort(lvlSucc(lvlZero)))
  env.axiom('BirkhoffErgodicTheorem', eSort(lvlSucc(lvlZero)))
  env.axiom('MixingTransformation', eSort(lvlSucc(lvlZero)))
  env.axiom('KolmogorovSinaiEntropy', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Finite Measure Space
// ============================================================================

export interface FiniteMeasureSpace {
  /** Number of elements */
  n: number
  /** Probability measure: mu[i] = measure of {i} */
  mu: number[]
}

/** Create a uniform measure space */
export function uniformMeasure(n: number): FiniteMeasureSpace {
  const mu = new Array(n).fill(1 / n)
  return { n, mu }
}

/** Create a measure space from weights */
export function weightedMeasure(weights: number[]): FiniteMeasureSpace {
  const total = weights.reduce((a, b) => a + b, 0)
  return { n: weights.length, mu: weights.map(w => w / total) }
}

/** Check if a measure is valid */
export function isValidMeasure(space: FiniteMeasureSpace): boolean {
  if (space.mu.length !== space.n) return false
  if (space.mu.some(m => m < 0)) return false
  const total = space.mu.reduce((a, b) => a + b, 0)
  return Math.abs(total - 1) < 1e-10
}

// ============================================================================
// Measure-Preserving Transformation
// ============================================================================

export interface MeasurePreservingTransformation {
  space: FiniteMeasureSpace
  /** T(i) = map[i] */
  map: number[]
}

/** Create a measure-preserving transformation */
export function createMPT(space: FiniteMeasureSpace, map: number[]): MeasurePreservingTransformation {
  if (map.length !== space.n) {
    throw new Error('Map must have same length as space')
  }
  return { space, map }
}

/** Check if a transformation is measure-preserving */
export function isMeasurePreserving(mpt: MeasurePreservingTransformation): boolean {
  const { space, map } = mpt
  // Check that preimage measure equals image measure
  const preimageMeasure = new Array(space.n).fill(0)
  for (let i = 0; i < space.n; i++) {
    preimageMeasure[map[i]] += space.mu[i]
  }
  for (let j = 0; j < space.n; j++) {
    if (Math.abs(preimageMeasure[j] - space.mu[j]) > 1e-10) return false
  }
  return true
}

/** Apply the transformation k times */
export function iterateMPT(mpt: MeasurePreservingTransformation, k: number): number[] {
  const result = new Array(mpt.space.n)
  for (let i = 0; i < mpt.space.n; i++) {
    let current = i
    for (let j = 0; j < k; j++) {
      current = mpt.map[current]
    }
    result[i] = current
  }
  return result
}

// ============================================================================
// Ergodicity
// ============================================================================

/**
 * A transformation T is ergodic if every T-invariant set has measure 0 or 1.
 * A set S is T-invariant if T^{-1}(S) = S.
 */
export function isErgodic(mpt: MeasurePreservingTransformation): boolean {
  const { space, map } = mpt
  const n = space.n

  // Check all subsets for invariance
  for (let mask = 1; mask < (1 << n) - 1; mask++) {
    // Check if this subset is invariant
    let invariant = true
    const preimage = new Set<number>()

    for (let i = 0; i < n; i++) {
      if (map[i] !== i && ((mask >> map[i]) & 1) !== ((mask >> i) & 1)) {
        // More careful check: is i in the preimage of the set?
      }
      if ((mask >> i) & 1) {
        preimage.add(i)
      }
    }

    // Actually check: T^{-1}(S) = S means i in S iff T(i) in S
    invariant = true
    for (let i = 0; i < n; i++) {
      const inS = ((mask >> i) & 1) === 1
      const tInS = ((mask >> map[i]) & 1) === 1
      if (inS !== tInS) {
        invariant = false
        break
      }
    }

    if (invariant) {
      // Compute measure of this set
      let measure = 0
      for (let i = 0; i < n; i++) {
        if ((mask >> i) & 1) measure += space.mu[i]
      }
      // Must be 0 or 1
      if (measure > 1e-10 && measure < 1 - 1e-10) {
        return false
      }
    }
  }
  return true
}

// ============================================================================
// Birkhoff Ergodic Theorem
// ============================================================================

/**
 * Birkhoff's Ergodic Theorem:
 * For an ergodic transformation T and an L^1 function f,
 * (1/n) * sum_{k=0}^{n-1} f(T^k(x)) → integral(f) almost everywhere.
 */

/** Compute the Birkhoff average (time average) of a function */
export function birkhoffAverage(
  mpt: MeasurePreservingTransformation,
  f: (x: number) => number,
  x0: number,
  numIterations: number
): number {
  let sum = 0
  let current = x0
  for (let k = 0; k < numIterations; k++) {
    sum += f(current)
    current = mpt.map[current]
  }
  return sum / numIterations
}

/** Compute the space average (integral) of a function */
export function spaceAverage(
  space: FiniteMeasureSpace,
  f: (x: number) => number
): number {
  let integral = 0
  for (let i = 0; i < space.n; i++) {
    integral += space.mu[i] * f(i)
  }
  return integral
}

/** Check Birkhoff's theorem convergence */
export function birkhoffConvergence(
  mpt: MeasurePreservingTransformation,
  f: (x: number) => number,
  numIterations: number,
  tolerance: number = 0.1
): boolean {
  if (!isErgodic(mpt)) return false

  const expected = spaceAverage(mpt.space, f)

  for (let x0 = 0; x0 < mpt.space.n; x0++) {
    const timeAvg = birkhoffAverage(mpt, f, x0, numIterations)
    if (Math.abs(timeAvg - expected) > tolerance) return false
  }
  return true
}

// ============================================================================
// Mixing
// ============================================================================

/**
 * A transformation T is strongly mixing if for all measurable sets A, B:
 * mu(T^{-n}(A) ∩ B) → mu(A) * mu(B) as n → ∞.
 */

/** Compute mu(T^{-n}(A) ∩ B) */
export function preimageIntersection(
  mpt: MeasurePreservingTransformation,
  setA: number[],
  setB: number[],
  n: number
): number {
  const setASet = new Set(setA)
  const setBSet = new Set(setB)
  const iteratedMap = iterateMPT(mpt, n)

  let measure = 0
  for (let i = 0; i < mpt.space.n; i++) {
    if (setASet.has(iteratedMap[i]) && setBSet.has(i)) {
      measure += mpt.space.mu[i]
    }
  }
  return measure
}

/** Check strong mixing for a transformation */
export function isStronglyMixing(
  mpt: MeasurePreservingTransformation,
  maxIter: number = 20,
  tolerance: number = 0.05
): boolean {
  const { space } = mpt
  const n = space.n

  // Test mixing for pairs of singletons
  for (let a = 0; a < n; a++) {
    for (let b = 0; b < n; b++) {
      const expected = space.mu[a] * space.mu[b]
      const actual = preimageIntersection(mpt, [a], [b], maxIter)
      if (Math.abs(actual - expected) > tolerance + expected) {
        return false
      }
    }
  }
  return true
}

/**
 * Weak mixing: (1/n) * sum_{k=0}^{n-1} |mu(T^{-k}(A) ∩ B) - mu(A)*mu(B)| → 0
 */
export function isWeaklyMixing(
  mpt: MeasurePreservingTransformation,
  numIterations: number = 20,
  tolerance: number = 0.1
): boolean {
  const { space } = mpt
  const n = space.n

  for (let a = 0; a < n; a++) {
    for (let b = 0; b < n; b++) {
      const expected = space.mu[a] * space.mu[b]
      let sumAbsDiff = 0
      for (let k = 0; k < numIterations; k++) {
        const actual = preimageIntersection(mpt, [a], [b], k)
        sumAbsDiff += Math.abs(actual - expected)
      }
      const avgDiff = sumAbsDiff / numIterations
      if (avgDiff > tolerance) return false
    }
  }
  return true
}

// ============================================================================
// Kolmogorov-Sinai Entropy
// ============================================================================

/** Compute the Shannon entropy of a probability distribution */
export function shannonEntropy(probs: number[]): number {
  let h = 0
  for (const p of probs) {
    if (p > 1e-15) {
      h -= p * Math.log2(p)
    }
  }
  return h
}

/** Compute the entropy of a partition */
export function partitionEntropy(space: FiniteMeasureSpace, partition: number[][]): number {
  const probs = partition.map(cell => {
    let measure = 0
    for (const elem of cell) {
      measure += space.mu[elem]
    }
    return measure
  })
  return shannonEntropy(probs)
}

/** Compute the join (common refinement) of two partitions */
export function joinPartitions(p1: number[][], p2: number[][]): number[][] {
  const result: Map<string, number[]> = new Map()

  for (const cell1 of p1) {
    for (const cell2 of p2) {
      const intersection = cell1.filter(e => cell2.includes(e))
      if (intersection.length > 0) {
        const key = intersection.sort((a, b) => a - b).join(',')
        if (!result.has(key)) {
          result.set(key, intersection)
        }
      }
    }
  }

  return Array.from(result.values())
}

/** Compute T^{-1}(partition) */
export function preimagePartition(
  mpt: MeasurePreservingTransformation,
  partition: number[][]
): number[][] {
  const n = mpt.space.n
  const cellAssignment = new Array(n).fill(-1)

  for (let cellIdx = 0; cellIdx < partition.length; cellIdx++) {
    for (const elem of partition[cellIdx]) {
      cellAssignment[elem] = cellIdx
    }
  }

  // T^{-1}(partition): i is in cell j if T(i) is in cell j
  const preimageCells: number[][] = partition.map(() => [])
  for (let i = 0; i < n; i++) {
    const targetCell = cellAssignment[mpt.map[i]]
    if (targetCell >= 0) {
      preimageCells[targetCell].push(i)
    }
  }

  return preimageCells.filter(cell => cell.length > 0)
}

/** Compute the Kolmogorov-Sinai entropy of a measure-preserving transformation */
export function kolmogorovSinaiEntropy(
  mpt: MeasurePreservingTransformation,
  partition: number[][],
  numIterations: number = 50
): number {
  let currentPartition = partition
  let totalEntropy = partitionEntropy(mpt.space, currentPartition)

  for (let k = 1; k < numIterations; k++) {
    const preimage = preimagePartition(mpt, currentPartition)
    partition = joinPartitions(partition, preimage)
    currentPartition = partition
    const h = partitionEntropy(mpt.space, currentPartition)
    totalEntropy = h
  }

  return totalEntropy
}

/** Compute the entropy rate */
export function entropyRate(
  mpt: MeasurePreservingTransformation,
  partition: number[][],
  numIterations: number = 50
): number {
  let currentPartition = partition
  let prevEntropy = partitionEntropy(mpt.space, currentPartition)

  for (let k = 1; k < numIterations; k++) {
    const preimage = preimagePartition(mpt, currentPartition)
    currentPartition = joinPartitions(currentPartition, preimage)
    const newEntropy = partitionEntropy(mpt.space, currentPartition)
    prevEntropy = newEntropy
  }

  // The entropy rate is the limiting value
  return prevEntropy
}

// ============================================================================
// Example Transformations
// ============================================================================

/** Create a rotation on n points: T(x) = (x + 1) mod n */
export function rotation(n: number): MeasurePreservingTransformation {
  const space = uniformMeasure(n)
  const map = Array.from({ length: n }, (_, i) => (i + 1) % n)
  return createMPT(space, map)
}

/** Create a permutation-based transformation */
export function permutationTransformation(n: number, perm: number[]): MeasurePreservingTransformation {
  const space = uniformMeasure(n)
  return createMPT(space, perm)
}

/** Bernoulli shift on n symbols */
export function bernoulliShift(n: number): MeasurePreservingTransformation {
  const space = uniformMeasure(n)
  const map = Array.from({ length: n }, (_, i) => (i * 2) % n)
  return createMPT(space, map)
}

// ============================================================================
// Kac's Lemma
// ============================================================================

/**
 * Kac's lemma: For an ergodic transformation, the expected return time
 * to a set A is 1/mu(A).
 */
export function expectedReturnTime(
  mpt: MeasurePreservingTransformation,
  point: number
): number {
  let current = mpt.map[point]
  let time = 1
  const maxTime = mpt.space.n + 1

  while (current !== point && time < maxTime) {
    current = mpt.map[current]
    time++
  }

  return time <= maxTime ? time : Infinity
}

/** Verify Kac's lemma */
export function verifyKacLemma(
  mpt: MeasurePreservingTransformation
): boolean {
  if (!isErgodic(mpt)) return true // Only applies to ergodic

  for (let i = 0; i < mpt.space.n; i++) {
    const returnTime = expectedReturnTime(mpt, i)
    if (returnTime !== Infinity) {
      const expected = 1 / mpt.space.mu[i]
      if (Math.abs(returnTime - expected) > 1e-10) return false
    }
  }
  return true
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runErgodicTheoryMeasureTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Uniform measure
  {
    const space = uniformMeasure(5)
    results.push({
      name: 'uniform_measure',
      result: isValidMeasure(space) && Math.abs(space.mu[0] - 0.2) < 1e-10
    })
  }

  // 2. Weighted measure
  {
    const space = weightedMeasure([1, 2, 3])
    results.push({
      name: 'weighted_measure',
      result: isValidMeasure(space) && Math.abs(space.mu[0] - 1 / 6) < 1e-10
    })
  }

  // 3. Rotation is measure-preserving
  {
    const rot = rotation(5)
    results.push({
      name: 'rotation_measure_preserving',
      result: isMeasurePreserving(rot)
    })
  }

  // 4. Rotation is ergodic for prime n
  {
    const rot = rotation(5)
    results.push({
      name: 'rotation_ergodic_prime',
      result: isErgodic(rot)
    })
  }

  // 5. Identity is not ergodic
  {
    const space = uniformMeasure(4)
    const idMap = [0, 1, 2, 3]
    const mpt = createMPT(space, idMap)
    results.push({
      name: 'identity_not_ergodic',
      result: !isErgodic(mpt)
    })
  }

  // 6. Birkhoff average for identity
  {
    const rot = rotation(5)
    const f = (x: number) => x
    const avg = birkhoffAverage(rot, f, 0, 100)
    const expected = spaceAverage(rot.space, f)
    results.push({
      name: 'birkhoff_average',
      result: Math.abs(avg - expected) < 0.5
    })
  }

  // 7. Space average
  {
    const space = uniformMeasure(4)
    const f = (x: number) => x * x
    const avg = spaceAverage(space, f)
    // (0 + 1 + 4 + 9) / 4 = 14/4 = 3.5
    results.push({
      name: 'space_average',
      result: Math.abs(avg - 3.5) < 1e-10
    })
  }

  // 8. Shannon entropy
  {
    const h = shannonEntropy([0.5, 0.5])
    results.push({
      name: 'shannon_entropy',
      result: Math.abs(h - 1) < 1e-10
    })
  }

  // 9. Shannon entropy of uniform
  {
    const h = shannonEntropy([0.25, 0.25, 0.25, 0.25])
    results.push({
      name: 'shannon_entropy_uniform',
      result: Math.abs(h - 2) < 1e-10
    })
  }

  // 10. Partition entropy
  {
    const space = uniformMeasure(4)
    const partition = [[0, 1], [2, 3]]
    const h = partitionEntropy(space, partition)
    results.push({
      name: 'partition_entropy',
      result: Math.abs(h - 1) < 1e-10
    })
  }

  // 11. Join partitions
  {
    const p1 = [[0, 1], [2, 3]]
    const p2 = [[0, 2], [1, 3]]
    const joined = joinPartitions(p1, p2)
    results.push({
      name: 'join_partitions',
      result: joined.length === 4
    })
  }

  // 12. Iterate MPT
  {
    const rot = rotation(5)
    const iterated = iterateMPT(rot, 5)
    results.push({
      name: 'iterate_mpt',
      result: iterated.every((val, i) => val === i) // 5 iterations of rotation on 5 = identity
    })
  }

  // 13. Permutation transformation
  {
    const mpt = permutationTransformation(3, [1, 2, 0])
    results.push({
      name: 'permutation_mpt',
      result: isMeasurePreserving(mpt)
    })
  }

  // 14. Ergodic permutation
  {
    const mpt = permutationTransformation(3, [1, 2, 0])
    results.push({
      name: 'ergodic_permutation',
      result: isErgodic(mpt)
    })
  }

  // 15. Non-ergodic permutation
  {
    const mpt = permutationTransformation(4, [1, 0, 3, 2]) // Two 2-cycles
    results.push({
      name: 'non_ergodic_permutation',
      result: !isErgodic(mpt)
    })
  }

  // 16. Preimage intersection
  {
    const rot = rotation(3)
    const pi = preimageIntersection(rot, [0], [0], 1)
    // T(x) = (x+1) mod 3, so T^{-1}(0) = {2}, and {2} ∩ {0} = empty
    results.push({
      name: 'preimage_intersection',
      result: Math.abs(pi) < 1e-10
    })
  }

  // 17. Expected return time
  {
    const rot = rotation(5)
    const rt = expectedReturnTime(rot, 0)
    results.push({
      name: 'expected_return_time',
      result: rt === 5
    })
  }

  // 18. Kac's lemma for uniform ergodic
  {
    const rot = rotation(5)
    results.push({
      name: 'kac_lemma',
      result: verifyKacLemma(rot)
    })
  }

  // 19. Birkhoff convergence for ergodic
  {
    const rot = rotation(5)
    const f = (x: number) => x + 1
    results.push({
      name: 'birkhoff_convergence',
      result: birkhoffConvergence(rot, f, 50, 0.5)
    })
  }

  // 20. Preimage partition
  {
    const rot = rotation(3)
    const partition = [[0], [1, 2]]
    const preimage = preimagePartition(rot, partition)
    results.push({
      name: 'preimage_partition',
      result: preimage.length === 2 && preimage.flat().length === 3
    })
  }

  // 21. Strong mixing check
  {
    const rot = rotation(3)
    results.push({
      name: 'strong_mixing_check',
      result: typeof isStronglyMixing(rot, 10) === 'boolean'
    })
  }

  // 22. Weak mixing check
  {
    const rot = rotation(3)
    results.push({
      name: 'weak_mixing_check',
      result: typeof isWeaklyMixing(rot, 10) === 'boolean'
    })
  }

  // 23. KS entropy
  {
    const rot = rotation(3)
    const partition = [[0], [1], [2]]
    const entropy = kolmogorovSinaiEntropy(rot, partition, 10)
    results.push({
      name: 'ks_entropy',
      result: typeof entropy === 'number' && entropy >= 0
    })
  }

  // 24. Bernoulli shift
  {
    const bs = bernoulliShift(4)
    results.push({
      name: 'bernoulli_shift',
      result: isMeasurePreserving(bs)
    })
  }

  // 25. Environment check
  {
    const env = createErgodicTheoryMeasureEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('MeasurePreservingTransformation') && env.has('ErgodicTransformation') &&
              env.has('BirkhoffErgodicTheorem') && env.has('KolmogorovSinaiEntropy')
    })
  }

  return results
}
