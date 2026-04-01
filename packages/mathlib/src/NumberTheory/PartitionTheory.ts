/**
 * Partition Theory: integer partitions, partition function p(n),
 * Ferrers diagrams, conjugate partitions, restricted partitions,
 * Euler's pentagonal theorem, generating functions,
 * Hardy-Ramanujan asymptotic formula, Durfee squares.
 * Inspired by mathlib4's NumberTheory.PartitionTheory
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createPartitionTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Partition', eSort(lvlSucc(lvlZero)))
  env.axiom('PartitionFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('FerrersDiagram', eSort(lvlSucc(lvlZero)))
  env.axiom('PentagonalTheorem', eSort(lvlSucc(lvlZero)))
  env.axiom('DurfeeSquare', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/** A partition of n represented as a non-increasing array of positive parts. */
export type Partition = number[]

/** A Ferrers diagram represented as rows of dots. */
export type FerrersDiagram = number[]

// ---------------------------------------------------------------------------
// Partition function p(n): number of partitions of n
// Uses dynamic programming / pentagonal number theorem recurrence.
// ---------------------------------------------------------------------------

// Cache for partition numbers
const pCache: Map<number, bigint> = new Map()
pCache.set(0, 1n)

/**
 * Compute the partition number p(n) using Euler's pentagonal theorem recurrence:
 *   p(n) = sum_{k != 0} (-1)^(k+1) * p(n - k(3k-1)/2)
 */
export function partitionNumber(n: number): bigint {
  if (n < 0) return 0n
  if (pCache.has(n)) return pCache.get(n)!

  let sum = 0n
  let k = 1
  while (true) {
    // Generalized pentagonal number: g_k = k(3k-1)/2
    const gk = k * (3 * k - 1) / 2
    if (gk > n) break
    const sign = k % 2 === 1 ? 1n : -1n
    sum += sign * partitionNumber(n - gk)

    // Also k(3k+1)/2
    const gk2 = k * (3 * k + 1) / 2
    if (gk2 > n) {
      k++
      continue
    }
    sum += sign * partitionNumber(n - gk2)

    k++
  }

  pCache.set(n, sum)
  return sum
}

/**
 * Compute p(n) as a Number (for small n where it fits).
 */
export function partitionCount(n: number): number {
  return Number(partitionNumber(n))
}

// ---------------------------------------------------------------------------
// Generate all partitions of n
// ---------------------------------------------------------------------------

/**
 * Generate all partitions of n in non-increasing order.
 */
export function partitions(n: number): Partition[] {
  if (n === 0) return [[]]
  if (n < 0) return []
  const result: Partition[] = []
  generatePartitions(n, n, [], result)
  return result
}

function generatePartitions(remaining: number, maxPart: number, current: Partition, result: Partition[]): void {
  if (remaining === 0) {
    result.push([...current])
    return
  }
  for (let part = Math.min(maxPart, remaining); part >= 1; part--) {
    current.push(part)
    generatePartitions(remaining - part, part, current, result)
    current.pop()
  }
}

// ---------------------------------------------------------------------------
// Ferrers diagram: represent a partition as rows of dots
// ---------------------------------------------------------------------------

/**
 * Convert a partition to its Ferrers diagram (array of row lengths).
 */
export function toFerrersDiagram(p: Partition): FerrersDiagram {
  return [...p]
}

/**
 * Conjugate (transpose) a Ferrers diagram.
 * The conjugate partition is obtained by reading columns of the Ferrers diagram.
 */
export function conjugatePartition(p: Partition): Partition {
  if (p.length === 0) return []
  const result: number[] = []
  for (let col = 1; col <= p[0]; col++) {
    let count = 0
    for (const part of p) {
      if (part >= col) count++
    }
    result.push(count)
  }
  return result
}

/**
 * Self-conjugate partition check: partition equals its conjugate.
 */
export function isSelfConjugate(p: Partition): boolean {
  const conj = conjugatePartition(p)
  if (conj.length !== p.length) return false
  for (let i = 0; i < p.length; i++) {
    if (p[i] !== conj[i]) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Restricted partitions
// ---------------------------------------------------------------------------

/**
 * Number of partitions of n into exactly k parts.
 * Uses the recurrence: p(n, k) = p(n-1, k-1) + p(n-k, k)
 */
export function partitionsWithKParts(n: number, k: number): number {
  if (k === 0) return n === 0 ? 1 : 0
  if (k > n) return 0
  if (k === n) return 1
  if (k === 1) return 1

  // Dynamic programming
  const dp: number[][] = Array.from({ length: n + 1 }, () => Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = dp[i - 1][j - 1] + (i >= j ? dp[i - j][j] : 0)
    }
  }
  return dp[n][k]
}

/**
 * Number of partitions of n into at most k parts.
 */
export function partitionsAtMostKParts(n: number, k: number): number {
  let total = 0
  for (let j = 0; j <= Math.min(k, n); j++) {
    total += partitionsWithKParts(n, j)
  }
  return total
}

/**
 * Number of partitions of n into parts of size at most k.
 * (Equals partitions into at most k parts by conjugation.)
 */
export function partitionsWithMaxPart(n: number, maxPart: number): number {
  if (n === 0) return 1
  if (maxPart <= 0) return 0

  // Dynamic programming
  const dp: number[] = Array(n + 1).fill(0)
  dp[0] = 1
  for (let part = 1; part <= maxPart; part++) {
    for (let i = part; i <= n; i++) {
      dp[i] += dp[i - part]
    }
  }
  return dp[n]
}

/**
 * Number of partitions of n into distinct parts.
 */
export function partitionsDistinct(n: number): number {
  if (n === 0) return 1
  // DP: partitionsDistinct(n) = partitions of n into distinct parts
  const dp: number[] = Array(n + 1).fill(0)
  dp[0] = 1
  for (let part = 1; part <= n; part++) {
    for (let i = n; i >= part; i--) {
      dp[i] += dp[i - part]
    }
  }
  return dp[n]
}

/**
 * Number of partitions of n into odd parts.
 */
export function partitionsOddParts(n: number): number {
  if (n === 0) return 1
  const dp: number[] = Array(n + 1).fill(0)
  dp[0] = 1
  for (let part = 1; part <= n; part += 2) {
    for (let i = part; i <= n; i++) {
      dp[i] += dp[i - part]
    }
  }
  return dp[n]
}

// ---------------------------------------------------------------------------
// Euler's pentagonal theorem
// The product (1-x)(1-x^2)(1-x^3)... = sum_{k=-inf}^{inf} (-1)^k x^{k(3k-1)/2}
// ---------------------------------------------------------------------------

/**
 * Generate generalized pentagonal numbers up to a limit.
 * Pentagonal numbers: k(3k-1)/2 for k = 1, -1, 2, -2, 3, -3, ...
 */
export function generalizedPentagonalNumbers(limit: number): number[] {
  const result: number[] = []
  const seen = new Set<number>()
  for (let k = 1; ; k++) {
    const g1 = k * (3 * k - 1) / 2
    const g2 = k * (3 * k + 1) / 2
    if (g1 > limit && g2 > limit) break
    if (g1 <= limit && !seen.has(g1)) {
      result.push(g1)
      seen.add(g1)
    }
    if (g2 <= limit && !seen.has(g2)) {
      result.push(g2)
      seen.add(g2)
    }
  }
  return result.sort((a, b) => a - b)
}

/**
 * Compute the Euler function (Euler's pentagonal theorem product):
 * Product_{k=1}^{infinity} (1 - x^k) as a polynomial truncated to degree n.
 * Returns coefficients: result[i] = coefficient of x^i.
 */
export function eulerPentagonalProduct(degree: number): number[] {
  const poly: number[] = Array(degree + 1).fill(0)
  poly[0] = 1
  for (let k = 1; k <= degree; k++) {
    // Multiply by (1 - x^k)
    for (let i = degree; i >= k; i--) {
      poly[i] -= poly[i - k]
    }
  }
  return poly
}

/**
 * Verify Euler's pentagonal theorem: the product (1-x)(1-x^2)...
 * has coefficients given by (-1)^k at pentagonal number positions.
 */
export function verifyPentagonalTheorem(degree: number): boolean {
  const poly = eulerPentagonalProduct(degree)
  for (let i = 0; i <= degree; i++) {
    const pentCoeff = pentagonalCoefficient(i)
    if (poly[i] !== pentCoeff) return false
  }
  return true
}

/**
 * Coefficient of x^n in the infinite product (1-x)(1-x^2)(1-x^3)...
 * By Euler's pentagonal theorem, this is:
 *   0 except at generalized pentagonal numbers g_k, where it is (-1)^k.
 */
export function pentagonalCoefficient(n: number): number {
  if (n === 0) return 1
  for (let k = 1; ; k++) {
    const g1 = k * (3 * k - 1) / 2
    const g2 = k * (3 * k + 1) / 2
    if (g1 === n) return k % 2 === 1 ? -1 : 1
    if (g2 === n) return k % 2 === 1 ? -1 : 1
    if (g1 > n) return 0
  }
}

// ---------------------------------------------------------------------------
// Hardy-Ramanujan asymptotic formula:
// p(n) ~ (1 / (4n*sqrt(3))) * exp(pi * sqrt(2n/3))
// ---------------------------------------------------------------------------

/**
 * Hardy-Ramanujan asymptotic approximation to p(n).
 */
export function hardyRamanujanApprox(n: number): number {
  if (n === 0) return 1
  const sqrtN = Math.sqrt(n)
  const exponent = Math.PI * Math.sqrt(2 * n / 3)
  return (1 / (4 * n * Math.sqrt(3))) * Math.exp(exponent)
}

/**
 * Hardy-Ramanujan-Rademacher approximation (more accurate).
 * Uses the first term of the Rademacher series.
 */
export function rademacherApprox(n: number): number {
  if (n === 0) return 1
  const sqrtN = Math.sqrt(n)
  const exponent = Math.PI * Math.sqrt(2 * n / 3)
  return Math.round((1 / (Math.PI * Math.sqrt(2))) *
    (Math.PI / Math.sqrt(6 * n)) * Math.exp(exponent) * 0.5)
}

// ---------------------------------------------------------------------------
// Durfee square: the largest d x d square that fits in the Ferrers diagram
// ---------------------------------------------------------------------------

/**
 * Compute the Durfee square size of a partition.
 */
export function durfeeSquare(p: Partition): number {
  if (p.length === 0) return 0
  let d = 0
  for (let i = 0; i < p.length; i++) {
    if (p[i] >= i + 1) {
      d = i + 1
    } else {
      break
    }
  }
  return d
}

/**
 * Number of partitions of n with Durfee square of size d.
 */
export function partitionsWithDurfee(n: number, d: number): number {
  // A partition with Durfee square d has:
  //   - first d parts >= d
  //   - remaining parts <= d
  // This equals the number of pairs (lambda1, lambda2) where:
  //   lambda1 is a partition of n1 into at most d parts, each >= d
  //   lambda2 is a partition of n2 into parts <= d
  //   n1 + n2 + d^2 = n
  let count = 0
  const dSq = d * d
  for (let n1 = 0; n1 <= n - dSq; n1++) {
    const n2 = n - dSq - n1
    // lambda1: partition of n1 into at most d parts with each part >= d
    // = partition of n1 - d*d = partitions of n1 into at most d parts (no constraint)
    // Wait, we need: first d rows have at least d cells each
    // So after removing the d x d square, we have n - d^2 remaining cells
    // distributed as: a partition with at most d parts (below the square)
    // and a partition with parts at most d (to the right of the square)
    const below = partitionsAtMostKParts(n1, d)
    const right = partitionsWithMaxPart(n2, d)
    count += below * right
  }
  return count
}

// ---------------------------------------------------------------------------
// Partition generating function (polynomial)
// Product_{k=1}^{maxK} 1/(1-x^k) as a polynomial truncated to degree n.
// Returns coefficients.
// ---------------------------------------------------------------------------

export function partitionGeneratingFunction(degree: number, maxK: number): number[] {
  const poly: number[] = Array(degree + 1).fill(0)
  poly[0] = 1
  for (let k = 1; k <= maxK; k++) {
    // Divide by (1 - x^k) = multiply by 1 + x^k + x^{2k} + ...
    for (let i = k; i <= degree; i++) {
      poly[i] += poly[i - k]
    }
  }
  return poly
}

// ---------------------------------------------------------------------------
// Rank of a partition: largest part minus number of parts
// ---------------------------------------------------------------------------

export function partitionRank(p: Partition): number {
  if (p.length === 0) return 0
  return p[0] - p.length
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runPartitionTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. p(0) = 1
  results.push({ name: 'p_0', result: partitionCount(0) === 1 })

  // 2. p(1) = 1
  results.push({ name: 'p_1', result: partitionCount(1) === 1 })

  // 3. p(2) = 2: [2], [1,1]
  results.push({ name: 'p_2', result: partitionCount(2) === 2 })

  // 4. p(3) = 3: [3], [2,1], [1,1,1]
  results.push({ name: 'p_3', result: partitionCount(3) === 3 })

  // 5. p(4) = 5: [4], [3,1], [2,2], [2,1,1], [1,1,1,1]
  results.push({ name: 'p_4', result: partitionCount(4) === 5 })

  // 6. p(5) = 7
  results.push({ name: 'p_5', result: partitionCount(5) === 7 })

  // 7. p(6) = 11
  results.push({ name: 'p_6', result: partitionCount(6) === 11 })

  // 8. p(7) = 15
  results.push({ name: 'p_7', result: partitionCount(7) === 15 })

  // 9. p(10) = 42
  results.push({ name: 'p_10', result: partitionCount(10) === 42 })

  // 10. p(20) = 627
  results.push({ name: 'p_20', result: partitionCount(20) === 627 })

  // 11. p(50) = 204226
  results.push({ name: 'p_50', result: partitionCount(50) === 204226 })

  // 12. p(100) = 190569292
  results.push({ name: 'p_100', result: partitionCount(100) === 190569292 })

  // 13. p(n) equals number of generated partitions
  for (const n of [0, 1, 2, 3, 4, 5, 6, 7, 8]) {
    results.push({
      name: `p_equals_generated_${n}`,
      result: partitionCount(n) === partitions(n).length,
    })
  }

  // 14. Conjugate of conjugate is identity
  for (const n of [4, 5, 6, 7]) {
    const allParts = partitions(n)
    let allConjId = true
    for (const p of allParts) {
      const conj = conjugatePartition(p)
      const conjConj = conjugatePartition(conj)
      if (conjConj.length !== p.length) { allConjId = false; break }
      for (let i = 0; i < p.length; i++) {
        if (conjConj[i] !== p[i]) { allConjId = false; break }
      }
    }
    results.push({
      name: `conjugate_involution_n${n}`,
      result: allConjId,
    })
  }

  // 15. Partitions into distinct parts = partitions into odd parts (Euler's theorem)
  for (const n of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20]) {
    results.push({
      name: `distinct_equals_odd_parts_n${n}`,
      result: partitionsDistinct(n) === partitionsOddParts(n),
    })
  }

  // 16. Partitions into at most k parts = partitions with max part k
  // (conjugation bijection)
  for (const n of [5, 6, 7, 8, 10]) {
    for (const k of [2, 3, 4]) {
      results.push({
        name: `conjugation_bijection_n${n}_k${k}`,
        result: partitionsAtMostKParts(n, k) === partitionsWithMaxPart(n, k),
      })
    }
  }

  // 17. Euler's pentagonal theorem verification
  results.push({
    name: 'pentagonal_theorem_degree_50',
    result: verifyPentagonalTheorem(50),
  })
  results.push({
    name: 'pentagonal_theorem_degree_100',
    result: verifyPentagonalTheorem(100),
  })

  // 18. Generalized pentagonal numbers
  const pentNums = generalizedPentagonalNumbers(100)
  results.push({
    name: 'pentagonal_numbers_start',
    result: pentNums[0] === 1 && pentNums[1] === 2 && pentNums[2] === 5,
  })

  // 19. Hardy-Ramanujan approximation is reasonably close
  for (const n of [10, 20, 50, 100]) {
    const exact = partitionCount(n)
    const approx = hardyRamanujanApprox(n)
    const relativeError = Math.abs(approx - exact) / exact
    results.push({
      name: `hardy_ramanujan_approx_n${n}`,
      result: relativeError < 0.1, // within 10%
    })
  }

  // 20. Durfee square sizes
  // For partition [5,3,1], Durfee square = 1 (5 >= 1, 3 < 2)
  results.push({
    name: 'durfee_531',
    result: durfeeSquare([5, 3, 1]) === 1,
  })
  // For partition [4,3,2,1], Durfee square = 2
  results.push({
    name: 'durfee_4321',
    result: durfeeSquare([4, 3, 2, 1]) === 2,
  })
  // For partition [3,3,3], Durfee square = 3
  results.push({
    name: 'durfee_333',
    result: durfeeSquare([3, 3, 3]) === 3,
  })
  // For partition [], Durfee square = 0
  results.push({
    name: 'durfee_empty',
    result: durfeeSquare([]) === 0,
  })

  // 21. Self-conjugate partitions of n
  results.push({
    name: 'self_conjugate_5',
    result: isSelfConjugate([3, 1, 1]) === false,
  })
  results.push({
    name: 'self_conjugate_4',
    result: isSelfConjugate([2, 2]) === true,
  })
  results.push({
    name: 'self_conjugate_9',
    result: isSelfConjugate([3, 3, 3]) === true,
  })

  // 22. partitionsWithKParts: p(n, k)
  results.push({
    name: 'pk_5_1',
    result: partitionsWithKParts(5, 1) === 1, // [5]
  })
  results.push({
    name: 'pk_5_2',
    result: partitionsWithKParts(5, 2) === 2, // [4,1], [3,2]
  })
  results.push({
    name: 'pk_5_3',
    result: partitionsWithKParts(5, 3) === 2, // [3,1,1], [2,2,1]
  })

  // 23. Partition generating function matches p(n)
  const genFunc = partitionGeneratingFunction(15, 15)
  for (const n of [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) {
    results.push({
      name: `gen_func_matches_p_${n}`,
      result: genFunc[n] === partitionCount(n),
    })
  }

  // 24. Sum of p(n,k) over k equals p(n)
  for (const n of [5, 6, 7, 8, 10]) {
    let sum = 0
    for (let k = 0; k <= n; k++) {
      sum += partitionsWithKParts(n, k)
    }
    results.push({
      name: `sum_pk_equals_p_n${n}`,
      result: sum === partitionCount(n),
    })
  }

  // 25. Partition rank properties
  results.push({
    name: 'rank_5',
    result: partitionRank([5]) === 4,
  })
  results.push({
    name: 'rank_11111',
    result: partitionRank([1, 1, 1, 1, 1]) === -4,
  })
  results.push({
    name: 'rank_41',
    result: partitionRank([4, 1]) === 2,
  })

  return results
}
