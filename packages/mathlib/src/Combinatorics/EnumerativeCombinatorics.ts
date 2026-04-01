/**
 * Enumerative Combinatorics: generating functions, Stirling numbers,
 * Bell numbers, partition functions, Catalan numbers, Eulerian numbers
 * Inspired by mathlib4's Combinatorics.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createEnumerativeCombinatoricsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('StirlingNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('BellNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('PartitionFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('CatalanNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('GeneratingFunction', eSort(lvlSucc(lvlZero)))
  return env
}

/**
 * Factorial: n!
 */
export function factorial(n: number): number {
  if (n < 0) throw new Error('Negative factorial')
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

/**
 * Unsigned Stirling numbers of the first kind: c(n, k).
 * Number of permutations of n elements with k disjoint cycles.
 * Recurrence: c(n, k) = c(n-1, k-1) + (n-1) * c(n-1, k)
 */
export function stirlingFirst(n: number, k: number): number {
  if (n === 0 && k === 0) return 1
  if (n === 0 || k === 0) return 0
  if (k > n) return 0
  if (k === n) return 1

  // Use DP
  const dp: number[][] = Array(n + 1).fill(null).map(() => Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = dp[i - 1][j - 1] + (i - 1) * dp[i - 1][j]
    }
  }
  return dp[n][k]
}

/**
 * Stirling numbers of the second kind: S(n, k).
 * Number of ways to partition n elements into k non-empty subsets.
 * Recurrence: S(n, k) = S(n-1, k-1) + k * S(n-1, k)
 */
export function stirlingSecond(n: number, k: number): number {
  if (n === 0 && k === 0) return 1
  if (n === 0 || k === 0) return 0
  if (k > n) return 0

  const dp: number[][] = Array(n + 1).fill(null).map(() => Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = dp[i - 1][j - 1] + j * dp[i - 1][j]
    }
  }
  return dp[n][k]
}

/**
 * Bell number B(n): total number of partitions of an n-element set.
 * B(n) = sum_{k=0}^{n} S(n, k)
 */
export function bellNumber(n: number): number {
  let total = 0
  for (let k = 0; k <= n; k++) total += stirlingSecond(n, k)
  return total
}

/**
 * Integer partition function p(n): number of ways to write n as a sum of positive integers.
 * Uses the recurrence based on pentagonal numbers.
 */
export function partitionFunction(n: number): number {
  if (n < 0) return 0
  if (n === 0) return 1

  const p: number[] = new Array(n + 1).fill(0)
  p[0] = 1

  for (let i = 1; i <= n; i++) {
    for (let k = 1; k <= i; k++) {
      // Generalized pentagonal numbers: k*(3k-1)/2 and k*(3k+1)/2
      const pent1 = k * (3 * k - 1) / 2
      const pent2 = k * (3 * k + 1) / 2

      if (pent1 <= i) {
        p[i] += (k % 2 === 0 ? -1 : 1) * p[i - pent1]
      }
      if (pent2 <= i) {
        p[i] += (k % 2 === 0 ? -1 : 1) * p[i - pent2]
      }
    }
  }

  return p[n]
}

/**
 * Catalan number C(n) = (2n)! / ((n+1)! * n!) = binom(2n, n) / (n+1)
 */
export function catalanNumber(n: number): number {
  return binomialCoefficient(2 * n, n) / (n + 1)
}

/**
 * Eulerian number A(n, k): number of permutations of {1, ..., n}
 * with exactly k ascents.
 * Recurrence: A(n, k) = (k+1) * A(n-1, k) + (n-k) * A(n-1, k-1)
 */
export function eulerianNumber(n: number, k: number): number {
  if (n === 0 && k === 0) return 1
  if (n === 0 || k < 0 || k >= n) return 0

  const dp: number[][] = Array(n + 1).fill(null).map(() => Array(n).fill(0))
  dp[0][0] = 1

  for (let i = 1; i <= n; i++) {
    for (let j = 0; j < i; j++) {
      if (j === 0) {
        dp[i][j] = 1
      } else {
        dp[i][j] = (j + 1) * dp[i - 1][j] + (i - j) * dp[i - 1][j - 1]
      }
    }
  }

  return dp[n][k]
}

/**
 * Binomial coefficient C(n, k) = n! / (k! * (n-k)!)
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

/**
 * Evaluate a generating function at a point x.
 * The generating function is sum_{n=0}^{inf} a_n * x^n,
 * approximated by the finite sum of the given coefficients.
 */
export function generatingFunctionEvaluate(coeffs: number[], x: number): number {
  let result = 0
  let xPow = 1
  for (const c of coeffs) {
    result += c * xPow
    xPow *= x
  }
  return result
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runEnumerativeCombinatoricsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Factorial values
  {
    results.push({
      name: 'factorial_basic',
      result: factorial(0) === 1 && factorial(1) === 1 && factorial(5) === 120 && factorial(10) === 3628800,
    })
  }

  // 2. Stirling first kind: c(n, 1) = (n-1)!
  {
    results.push({
      name: 'stirling_first_cycle',
      result: stirlingFirst(5, 1) === factorial(4) && stirlingFirst(4, 1) === factorial(3),
    })
  }

  // 3. Stirling first kind: c(n, n) = 1
  {
    results.push({
      name: 'stirling_first_n_n',
      result: stirlingFirst(5, 5) === 1 && stirlingFirst(3, 3) === 1,
    })
  }

  // 4. Stirling first kind: sum c(n,k) = n!
  {
    let sum = 0
    for (let k = 1; k <= 5; k++) sum += stirlingFirst(5, k)
    results.push({
      name: 'stirling_first_sum_factorial',
      result: sum === factorial(5),
    })
  }

  // 5. Stirling second kind: S(n, 1) = 1
  {
    results.push({
      name: 'stirling_second_one_set',
      result: stirlingSecond(5, 1) === 1 && stirlingSecond(3, 1) === 1,
    })
  }

  // 6. Stirling second kind: S(n, n) = 1
  {
    results.push({
      name: 'stirling_second_n_n',
      result: stirlingSecond(5, 5) === 1 && stirlingSecond(3, 3) === 1,
    })
  }

  // 7. Bell number: sum of Stirling second kind
  {
    let sum = 0
    for (let k = 0; k <= 5; k++) sum += stirlingSecond(5, k)
    results.push({
      name: 'bell_stirling_sum',
      result: sum === bellNumber(5),
    })
  }

  // 8. Bell numbers known values
  {
    // B(0)=1, B(1)=1, B(2)=2, B(3)=5, B(4)=15, B(5)=52
    results.push({
      name: 'bell_known_values',
      result: bellNumber(0) === 1 && bellNumber(1) === 1 && bellNumber(2) === 2 &&
              bellNumber(3) === 5 && bellNumber(4) === 15 && bellNumber(5) === 52,
    })
  }

  // 9. Partition function known values
  {
    // p(0)=1, p(1)=1, p(2)=2, p(3)=3, p(4)=5, p(5)=7, p(10)=42
    results.push({
      name: 'partition_known_values',
      result: partitionFunction(0) === 1 && partitionFunction(1) === 1 &&
              partitionFunction(2) === 2 && partitionFunction(3) === 3 &&
              partitionFunction(4) === 5 && partitionFunction(5) === 7 &&
              partitionFunction(10) === 42,
    })
  }

  // 10. Catalan numbers known values
  {
    // C(0)=1, C(1)=1, C(2)=2, C(3)=5, C(4)=14, C(5)=42
    results.push({
      name: 'catalan_known_values',
      result: catalanNumber(0) === 1 && catalanNumber(1) === 1 &&
              catalanNumber(2) === 2 && catalanNumber(3) === 5 &&
              catalanNumber(4) === 14 && catalanNumber(5) === 42,
    })
  }

  // 11. Catalan recurrence: C(n+1) = sum_{i=0}^{n} C(i)*C(n-i)
  {
    let sum = 0
    for (let i = 0; i < 5; i++) sum += catalanNumber(i) * catalanNumber(4 - i)
    results.push({
      name: 'catalan_recurrence',
      result: sum === catalanNumber(5),
    })
  }

  // 12. Eulerian number: A(n, 0) = 1
  {
    results.push({
      name: 'eulerian_zero_ascent',
      result: eulerianNumber(4, 0) === 1 && eulerianNumber(3, 0) === 1,
    })
  }

  // 13. Eulerian number: A(n, n-1) = 1
  {
    results.push({
      name: 'eulerian_max_ascent',
      result: eulerianNumber(4, 3) === 1 && eulerianNumber(3, 2) === 1,
    })
  }

  // 14. Eulerian number: sum A(n, k) = n!
  {
    let sum = 0
    for (let k = 0; k < 5; k++) sum += eulerianNumber(5, k)
    results.push({
      name: 'eulerian_sum_factorial',
      result: sum === factorial(5),
    })
  }

  // 15. Eulerian known values: A(4, 1) = 11, A(4, 2) = 11
  {
    results.push({
      name: 'eulerian_known_values',
      result: eulerianNumber(4, 1) === 11 && eulerianNumber(4, 2) === 11,
    })
  }

  // 16. Binomial coefficient: Pascal's identity
  {
    results.push({
      name: 'binomial_pascal',
      result: binomialCoefficient(10, 4) === binomialCoefficient(9, 3) + binomialCoefficient(9, 4),
    })
  }

  // 17. Binomial coefficient: row sum = 2^n
  {
    let sum = 0
    for (let k = 0; k <= 8; k++) sum += binomialCoefficient(8, k)
    results.push({
      name: 'binomial_row_sum',
      result: sum === 256,
    })
  }

  // 18. Generating function for sequence of ones: 1/(1-x) at x=0.5 = 2
  {
    const ones = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    const val = generatingFunctionEvaluate(ones, 0.5)
    results.push({
      name: 'gen_func_ones',
      result: Math.abs(val - (1 - Math.pow(0.5, 10)) / 0.5) < 1e-8,
    })
  }

  // 19. Generating function for natural numbers: x/(1-x)^2 at x=0.5
  {
    const nat = Array(20).fill(0).map((_, i) => i)
    const val = generatingFunctionEvaluate(nat, 0.5)
    // Partial sum of n*0.5^n for n=0..19
    results.push({
      name: 'gen_func_naturals',
      result: Math.abs(val - 1.9999847412109375) < 0.001,
    })
  }

  return results
}
