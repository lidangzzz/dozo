/**
 * Set Theory: Cardinal Arithmetic for finite sets, Cantor's diagonal argument,
 * Schroder-Bernstein theorem, Stirling numbers, Bell numbers, partitions,
 * binomial coefficients and identities.
 * Inspired by mathlib4's SetTheory.Cardinal and Combinatorics.*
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

export function createCardinalArithmeticEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CardinalArithmetic', eSort(lvlSucc(lvlZero)))
  env.axiom('CountableSet', eSort(lvlSucc(lvlZero)))
  env.axiom('Bijection', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Finite set cardinality
// ============================================================================

/**
 * Compute the size (cardinality) of a finite set represented as an array.
 */
export function setSize<T>(set: T[]): number {
  return new Set(set).size
}

/**
 * Compute the size of the Cartesian product of two finite sets.
 */
export function cartesianProductSize(a: number, b: number): number {
  return a * b
}

/**
 * Compute the size of the power set of a finite set of size n.
 */
export function powerSetSize(n: number): number {
  return 1 << n
}

// ============================================================================
// Countable / uncountable distinction
// ============================================================================

/**
 * Check whether a finite set of the given size is "countable" (finite or countably infinite).
 * All finite sets are countable.
 */
export function isCountable(size: number): boolean {
  return Number.isFinite(size) && size >= 0
}

// ============================================================================
// Cantor's diagonal argument
// ============================================================================

/**
 * Demonstrate Cantor's diagonal argument: given a purported surjection
 * f: {0,..,n-1} -> P({0,..,n-1}), construct a set D not in the range of f.
 *
 * Each f(i) is represented as a boolean array of length n (the characteristic
 * vector of the subset). The diagonal set D has D[j] = !f(j)[j].
 *
 * Returns the diagonal set as a boolean array, proving no surjection exists.
 */
export function cantorDiagonal(f: boolean[][]): boolean[] {
  const n = f.length
  const D: boolean[] = new Array(n)
  for (let j = 0; j < n; j++) {
    const subset = f[j]
    D[j] = subset.length > j ? !subset[j] : true
  }
  return D
}

// ============================================================================
// Schroder-Bernstein theorem verification
// ============================================================================

/**
 * Verify the Schroder-Bernstein theorem for constructed injections.
 * Given two injections f: A -> B and g: B -> A (both represented as arrays
 * where f[i] is the image of element i), verify that |A| = |B|.
 */
export function schroederBernstein(
  aSize: number,
  bSize: number,
  f: number[],
  g: number[],
): boolean {
  // Check f is an injection from {0..aSize-1} to {0..bSize-1}
  const fSet = new Set(f)
  if (fSet.size !== f.length) return false
  if (!f.every(v => v >= 0 && v < bSize)) return false

  // Check g is an injection from {0..bSize-1} to {0..aSize-1}
  const gSet = new Set(g)
  if (gSet.size !== g.length) return false
  if (!g.every(v => v >= 0 && v < aSize)) return false

  // By Schroder-Bernstein, |A| = |B|
  return aSize === bSize
}

// ============================================================================
// Cardinal exponentiation
// ============================================================================

/**
 * Compute cardinal exponentiation: n^k for finite cardinals.
 */
export function cardinalExponentiation(n: number, k: number): number {
  return Math.pow(n, k)
}

// ============================================================================
// Stirling numbers of the first kind (unsigned)
// ============================================================================

/**
 * Compute the unsigned Stirling numbers of the first kind c(n, k):
 * the number of permutations of n elements with exactly k disjoint cycles.
 *
 * Recurrence: c(n, k) = (n-1) * c(n-1, k) + c(n-1, k-1)
 */
export function stirlingFirst(n: number, k: number): number {
  if (n === 0 && k === 0) return 1
  if (n === 0 || k === 0) return 0
  if (k > n) return 0
  const dp: number[][] = Array(n + 1).fill(null).map(() => Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = (i - 1) * dp[i - 1][j] + dp[i - 1][j - 1]
    }
  }
  return dp[n][k]
}

// ============================================================================
// Stirling numbers of the second kind
// ============================================================================

/**
 * Compute Stirling numbers of the second kind S(n, k):
 * the number of partitions of n elements into exactly k nonempty subsets.
 *
 * Recurrence: S(n, k) = k * S(n-1, k) + S(n-1, k-1)
 */
export function stirlingSecond(n: number, k: number): number {
  if (n === 0 && k === 0) return 1
  if (n === 0 || k === 0) return 0
  if (k > n) return 0
  const dp: number[][] = Array(n + 1).fill(null).map(() => Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = j * dp[i - 1][j] + dp[i - 1][j - 1]
    }
  }
  return dp[n][k]
}

// ============================================================================
// Bell numbers
// ============================================================================

/**
 * Compute the Bell number B(n): the total number of partitions of a set of n elements.
 * B(n) = sum_{k=0}^{n} S(n, k)
 */
export function bellNumber(n: number): number {
  let total = 0
  for (let k = 0; k <= n; k++) {
    total += stirlingSecond(n, k)
  }
  return total
}

// ============================================================================
// Partition counting (integer partitions)
// ============================================================================

/**
 * Count the number of integer partitions of n.
 * Uses dynamic programming: p(n) = sum_{k != 0} (-1)^{k+1} * p(n - k(3k-1)/2)
 * Simplified: uses the standard recurrence p(i, j) = p(i, j-1) + p(i-j, j).
 */
export function partitionCount(n: number): number {
  if (n < 0) return 0
  if (n === 0) return 1
  // dp[i] = number of partitions of i
  const dp: number[] = new Array(n + 1).fill(0)
  dp[0] = 1
  for (let k = 1; k <= n; k++) {
    for (let i = k; i <= n; i++) {
      dp[i] += dp[i - k]
    }
  }
  return dp[n]
}

// ============================================================================
// Binomial coefficient
// ============================================================================

/**
 * Compute the binomial coefficient C(n, k) = n! / (k! * (n-k)!)
 */
export function binomialCoefficient(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < Math.min(k, n - k); i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

// ============================================================================
// Binomial identities
// ============================================================================

/**
 * Verify binomial identities. Returns an object with results of several identities.
 * All should be true.
 */
export function binomialIdentity(n: number): {
  symmetry: boolean        // C(n,k) = C(n, n-k)
  pascalRow: boolean       // sum C(n,k) = 2^n
  hockeyStick: boolean     // sum C(k,r) = C(n+1,r+1) for k=r..n
  vandermonde: boolean     // sum C(m,k)*C(n,r-k) = C(m+n,r)
} {
  // Symmetry: C(n,k) = C(n,n-k)
  let symmetry = true
  for (let k = 0; k <= n; k++) {
    if (binomialCoefficient(n, k) !== binomialCoefficient(n, n - k)) {
      symmetry = false
      break
    }
  }

  // Pascal row sum: sum_{k=0}^n C(n,k) = 2^n
  let rowSum = 0
  for (let k = 0; k <= n; k++) rowSum += binomialCoefficient(n, k)
  const pascalRow = rowSum === Math.pow(2, n)

  // Hockey stick: sum_{k=r}^{n} C(k,r) = C(n+1,r+1) for r = floor(n/3)
  const r = Math.floor(n / 3)
  let stickSum = 0
  for (let k = r; k <= n; k++) stickSum += binomialCoefficient(k, r)
  const hockeyStick = stickSum === binomialCoefficient(n + 1, r + 1)

  // Vandermonde: C(m+n,r) = sum_{k=0}^{r} C(m,k)*C(n,r-k)
  const m = Math.floor(n / 2)
  const rr = Math.floor(n / 3)
  let vsum = 0
  for (let k = 0; k <= rr; k++) {
    vsum += binomialCoefficient(m, k) * binomialCoefficient(n - m, rr - k)
  }
  const vandermonde = vsum === binomialCoefficient(n, rr)

  return { symmetry, pascalRow, hockeyStick, vandermonde }
}

// ============================================================================
// Konig's theorem for finite cases
// ============================================================================

/**
 * Verify Konig's theorem for finite cardinals:
 * For two sequences of cardinals a_i, b_i with a_i < b_i for all i,
 * sum a_i < product b_i.
 *
 * We check this for a specific case.
 */
export function konigsTheorem(aSeq: number[], bSeq: number[]): boolean {
  // Verify a_i < b_i for all i
  if (aSeq.length !== bSeq.length) return false
  for (let i = 0; i < aSeq.length; i++) {
    if (aSeq[i] >= bSeq[i]) return false
  }
  // sum a_i < product b_i
  const sumA = aSeq.reduce((s, v) => s + v, 0)
  const prodB = bSeq.reduce((p, v) => p * v, 1)
  return sumA < prodB
}

// ============================================================================
// Finite set bijection counting
// ============================================================================

/**
 * Count the number of bijections between two finite sets of size n.
 * This is n! (the number of permutations).
 */
export function bijectionCount(n: number): number {
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

// ============================================================================
// Set operations with sizes
// ============================================================================

/**
 * Compute |A union B| given |A|, |B|, and |A intersect B|.
 */
export function unionSize(a: number, b: number, intersection: number): number {
  return a + b - intersection
}

/**
 * Compute |A intersect B| given |A|, |B|, and |A union B|.
 */
export function intersectionSize(a: number, b: number, union: number): number {
  return a + b - union
}

// ============================================================================
// Theorems
// ============================================================================

function theoremCantorDiagonal(): boolean {
  // For a 3-element universe, construct a purported surjection to P(3).
  // f(0)=[t,f,f], f(1)=[f,t,f], f(2)=[f,f,t] (identity mapping)
  const f: boolean[][] = [
    [true, false, false],
    [false, true, false],
    [false, false, true],
  ]
  const D = cantorDiagonal(f)
  // D should be [false, false, false] since we flip each diagonal entry
  // D = [!true, !true, !true] = [false, false, false]
  if (D[0] !== false || D[1] !== false || D[2] !== false) return false
  // D should not equal any f(i)
  for (let i = 0; i < f.length; i++) {
    if (arraysEqual(f[i], D)) return false
  }
  return true
}

function arraysEqual(a: boolean[], b: boolean[]): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false
  }
  return true
}

function theoremSchroederBernstein(): boolean {
  // A = {0,1,2}, B = {0,1,2}
  // f = identity, g = identity
  const result = schroederBernstein(3, 3, [0, 1, 2], [0, 1, 2])
  if (!result) return false

  // A = {0,1}, B = {0,1,2} -- injections exist but sizes differ => false
  const result2 = schroederBernstein(2, 3, [0, 1], [0, 1])
  // f is injection A->B but g maps 0,1 to A. g has 2 elements for B size 3,
  // which is not an injection from B to A. So schroederBernstein returns false.
  return result && !result2
}

function theoremStirlingFirstKnown(): boolean {
  // c(0,0)=1, c(1,1)=1, c(2,1)=1, c(2,2)=1, c(3,1)=2, c(3,2)=3, c(3,3)=1, c(4,1)=6, c(4,2)=11, c(4,3)=6, c(4,4)=1, c(5,1)=24, c(5,5)=1
  return (
    stirlingFirst(0, 0) === 1 &&
    stirlingFirst(1, 1) === 1 &&
    stirlingFirst(2, 1) === 1 &&
    stirlingFirst(2, 2) === 1 &&
    stirlingFirst(3, 1) === 2 &&
    stirlingFirst(3, 2) === 3 &&
    stirlingFirst(3, 3) === 1 &&
    stirlingFirst(4, 1) === 6 &&
    stirlingFirst(4, 2) === 11 &&
    stirlingFirst(4, 3) === 6 &&
    stirlingFirst(4, 4) === 1 &&
    stirlingFirst(5, 1) === 24 &&
    stirlingFirst(5, 5) === 1
  )
}

function theoremStirlingSecondKnown(): boolean {
  // S(0,0)=1, S(1,1)=1, S(2,1)=1, S(2,2)=1, S(3,1)=1, S(3,2)=3, S(3,3)=1, S(4,1)=1, S(4,2)=7, S(4,3)=6, S(4,4)=1, S(5,1)=1, S(5,2)=15, S(5,3)=25
  return (
    stirlingSecond(0, 0) === 1 &&
    stirlingSecond(1, 1) === 1 &&
    stirlingSecond(2, 1) === 1 &&
    stirlingSecond(2, 2) === 1 &&
    stirlingSecond(3, 1) === 1 &&
    stirlingSecond(3, 2) === 3 &&
    stirlingSecond(3, 3) === 1 &&
    stirlingSecond(4, 1) === 1 &&
    stirlingSecond(4, 2) === 7 &&
    stirlingSecond(4, 3) === 6 &&
    stirlingSecond(4, 4) === 1 &&
    stirlingSecond(5, 1) === 1 &&
    stirlingSecond(5, 2) === 15 &&
    stirlingSecond(5, 3) === 25
  )
}

function theoremBellNumbers(): boolean {
  // B(0)=1, B(1)=1, B(2)=2, B(3)=5, B(4)=15, B(5)=52, B(6)=203
  return (
    bellNumber(0) === 1 &&
    bellNumber(1) === 1 &&
    bellNumber(2) === 2 &&
    bellNumber(3) === 5 &&
    bellNumber(4) === 15 &&
    bellNumber(5) === 52 &&
    bellNumber(6) === 203
  )
}

function theoremBellSumStirling(): boolean {
  // B(n) = sum_{k=0}^n S(n,k)
  for (let n = 0; n <= 10; n++) {
    let sum = 0
    for (let k = 0; k <= n; k++) sum += stirlingSecond(n, k)
    if (sum !== bellNumber(n)) return false
  }
  return true
}

function theoremPartitionCount(): boolean {
  // p(0)=1, p(1)=1, p(2)=2, p(3)=3, p(4)=5, p(5)=7, p(6)=11, p(7)=15, p(8)=22, p(10)=42
  return (
    partitionCount(0) === 1 &&
    partitionCount(1) === 1 &&
    partitionCount(2) === 2 &&
    partitionCount(3) === 3 &&
    partitionCount(4) === 5 &&
    partitionCount(5) === 7 &&
    partitionCount(6) === 11 &&
    partitionCount(7) === 15 &&
    partitionCount(8) === 22 &&
    partitionCount(10) === 42
  )
}

function theoremBinomialCoefficientKnown(): boolean {
  return (
    binomialCoefficient(0, 0) === 1 &&
    binomialCoefficient(5, 0) === 1 &&
    binomialCoefficient(5, 1) === 5 &&
    binomialCoefficient(5, 2) === 10 &&
    binomialCoefficient(5, 3) === 10 &&
    binomialCoefficient(5, 5) === 1 &&
    binomialCoefficient(10, 3) === 120 &&
    binomialCoefficient(10, 5) === 252
  )
}

function theoremBinomialIdentities(): boolean {
  const ids = binomialIdentity(10)
  return ids.symmetry && ids.pascalRow && ids.hockeyStick && ids.vandermonde
}

function theoremKonigsTheorem(): boolean {
  // a = [1,2,3], b = [3,4,5]: 1+2+3=6 < 3*4*5=60
  if (!konigsTheorem([1, 2, 3], [3, 4, 5])) return false
  // a = [1,1], b = [2,2]: 1+1=2 < 2*2=4
  if (!konigsTheorem([1, 1], [2, 2])) return false
  return true
}

function theoremCantorsTheoremFinite(): boolean {
  // For all finite n: 2^n > n
  for (let n = 0; n <= 20; n++) {
    if (powerSetSize(n) <= n) return false
  }
  return true
}

function theoremBijectionsCount(): boolean {
  // n! bijections for n elements
  return (
    bijectionCount(0) === 1 &&
    bijectionCount(1) === 1 &&
    bijectionCount(2) === 2 &&
    bijectionCount(3) === 6 &&
    bijectionCount(4) === 24 &&
    bijectionCount(5) === 120
  )
}

function theoremStirlingRecurrence(): boolean {
  // S(n,k) = k*S(n-1,k) + S(n-1,k-1)
  for (let n = 2; n <= 8; n++) {
    for (let k = 1; k <= n; k++) {
      const lhs = stirlingSecond(n, k)
      const rhs = k * stirlingSecond(n - 1, k) + stirlingSecond(n - 1, k - 1)
      if (lhs !== rhs) return false
    }
  }
  return true
}

function theoremStirlingFirstRecurrence(): boolean {
  // c(n,k) = (n-1)*c(n-1,k) + c(n-1,k-1)
  for (let n = 2; n <= 8; n++) {
    for (let k = 1; k <= n; k++) {
      const lhs = stirlingFirst(n, k)
      const rhs = (n - 1) * stirlingFirst(n - 1, k) + stirlingFirst(n - 1, k - 1)
      if (lhs !== rhs) return false
    }
  }
  return true
}

function theoremCardinalExponentiation(): boolean {
  return (
    cardinalExponentiation(2, 0) === 1 &&
    cardinalExponentiation(2, 3) === 8 &&
    cardinalExponentiation(3, 4) === 81 &&
    cardinalExponentiation(0, 0) === 1 &&
    cardinalExponentiation(5, 1) === 5
  )
}

function theoremUnionIntersectionSize(): boolean {
  // |A| = 5, |B| = 7, |A ∩ B| = 3 => |A ∪ B| = 9
  const u = unionSize(5, 7, 3)
  if (u !== 9) return false
  // Reverse: |A ∩ B| = 5 + 7 - 9 = 3
  const i = intersectionSize(5, 7, 9)
  if (i !== 3) return false
  return true
}

function theoremSetSizeArray(): boolean {
  // Test setSize with actual arrays
  if (setSize([1, 2, 3]) !== 3) return false
  if (setSize([1, 1, 2]) !== 2) return false
  if (setSize([]) !== 0) return false
  if (setSize(['a', 'b', 'c']) !== 3) return false
  return true
}

function theoremPartitionPentagonal(): boolean {
  // p(15) = 176
  if (partitionCount(15) !== 176) return false
  // p(20) = 627
  if (partitionCount(20) !== 627) return false
  return true
}

export function runCardinalArithmeticTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'cantor_diagonal', result: theoremCantorDiagonal() },
    { name: 'schroeder_bernstein', result: theoremSchroederBernstein() },
    { name: 'stirling_first_known', result: theoremStirlingFirstKnown() },
    { name: 'stirling_second_known', result: theoremStirlingSecondKnown() },
    { name: 'bell_numbers', result: theoremBellNumbers() },
    { name: 'bell_sum_stirling', result: theoremBellSumStirling() },
    { name: 'partition_count', result: theoremPartitionCount() },
    { name: 'partition_pentagonal', result: theoremPartitionPentagonal() },
    { name: 'binomial_coefficient_known', result: theoremBinomialCoefficientKnown() },
    { name: 'binomial_identities', result: theoremBinomialIdentities() },
    { name: 'konigs_theorem', result: theoremKonigsTheorem() },
    { name: 'cantors_theorem_finite', result: theoremCantorsTheoremFinite() },
    { name: 'bijections_count', result: theoremBijectionsCount() },
    { name: 'stirling_recurrence', result: theoremStirlingRecurrence() },
    { name: 'stirling_first_recurrence', result: theoremStirlingFirstRecurrence() },
    { name: 'cardinal_exponentiation', result: theoremCardinalExponentiation() },
    { name: 'union_intersection_size', result: theoremUnionIntersectionSize() },
    { name: 'set_size_array', result: theoremSetSizeArray() },
  ]
}
