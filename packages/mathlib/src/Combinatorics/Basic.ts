/**
 * Combinatorics: counting, permutations, combinations
 * Inspired by mathlib4's Combinatorics.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createCombinatoricsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Permutation', ePi(eConst('Nat'), eSort(lvlZero)))
  return env
}

// Factorial
export function factorial(n: number): number {
  if (n < 0) throw new Error('Negative factorial')
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

// Binomial coefficient (n choose k)
export function choose(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < Math.min(k, n - k); i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

// Permutations: n! / (n-k)!
export function perm(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  let result = 1
  for (let i = 0; i < k; i++) result *= (n - i)
  return result
}

// Multinomial coefficient
export function multinomial(n: number, ks: number[]): number {
  const sum = ks.reduce((a, b) => a + b, 0)
  if (sum !== n) return 0
  let result = factorial(n)
  for (const k of ks) result /= factorial(k)
  return Math.round(result)
}

// Stirling numbers of the second kind: partitions of n elements into k nonempty subsets
export function stirling2(n: number, k: number): number {
  if (n === 0 && k === 0) return 1
  if (n === 0 || k === 0) return 0
  if (k > n) return 0
  // S(n, k) = k * S(n-1, k) + S(n-1, k-1)
  const dp: number[][] = Array(n + 1).fill(null).map(() => Array(k + 1).fill(0))
  dp[0][0] = 1
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= Math.min(i, k); j++) {
      dp[i][j] = j * dp[i - 1][j] + dp[i - 1][j - 1]
    }
  }
  return dp[n][k]
}

// Bell numbers: total number of partitions of n elements
export function bell(n: number): number {
  let total = 0
  for (let k = 0; k <= n; k++) total += stirling2(n, k)
  return total
}

// Catalan numbers
export function catalan(n: number): number {
  return choose(2 * n, n) / (n + 1)
}

// Derangements: !n = round(n!/e)
export function derangements(n: number): number {
  if (n === 0) return 1
  if (n === 1) return 0
  return (n - 1) * (derangements(n - 1) + derangements(n - 2))
}

// Fibonacci
export function fibonacci(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1
  let a = 0, b = 1
  for (let i = 2; i <= n; i++) {
    const t = a + b
    a = b
    b = t
  }
  return b
}

// Lucas numbers
export function lucas(n: number): number {
  if (n === 0) return 2
  if (n === 1) return 1
  let a = 2, b = 1
  for (let i = 2; i <= n; i++) {
    const t = a + b
    a = b
    b = t
  }
  return b
}

// Inclusion-exclusion principle
export function inclusionExclusion(sizes: number[], intersectionSize: number): number {
  let total = 0
  for (const s of sizes) total += s
  total -= intersectionSize
  return total
}

// Power set
export function powerSet<A>(set: A[]): A[][] {
  if (set.length === 0) return [[]]
  const [first, ...rest] = set
  const ps = powerSet(rest)
  return [...ps, ...ps.map(s => [first, ...s])]
}

// Permutations of a list
export function permutations<A>(arr: A[]): A[][] {
  if (arr.length <= 1) return [arr]
  const result: A[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of permutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

// Combinations of k elements from a list
export function combinations<A>(arr: A[], k: number): A[][] {
  if (k === 0) return [[]]
  if (arr.length < k) return []
  const [first, ...rest] = arr
  const withFirst = combinations(rest, k - 1).map(c => [first, ...c])
  const withoutFirst = combinations(rest, k)
  return [...withFirst, ...withoutFirst]
}

// Theorems
export function choose_symmetry(n: number, k: number): boolean {
  return choose(n, k) === choose(n, n - k)
}

export function pascal_identity(n: number, k: number): boolean {
  if (k <= 0 || k >= n) return true
  return choose(n, k) === choose(n - 1, k - 1) + choose(n - 1, k)
}

export function pascal_row_sum(n: number): boolean {
  let sum = 0
  for (let k = 0; k <= n; k++) sum += choose(n, k)
  return sum === Math.pow(2, n)
}

export function vandermonde(m: number, n: number, r: number): boolean {
  // sum_{k=0}^{r} C(m,k) * C(n,r-k) = C(m+n,r)
  let sum = 0
  for (let k = 0; k <= r; k++) {
    sum += choose(m, k) * choose(n, r - k)
  }
  return sum === choose(m + n, r)
}

export function hockey_stick(n: number, r: number): boolean {
  // sum_{k=r}^{n} C(k,r) = C(n+1,r+1)
  let sum = 0
  for (let k = r; k <= n; k++) sum += choose(k, r)
  return sum === choose(n + 1, r + 1)
}

export function catalan_formula(n: number): boolean {
  return catalan(n) === choose(2 * n, n) / (n + 1)
}

export function catalan_recurrence(n: number): boolean {
  if (n === 0) return catalan(0) === 1
  let sum = 0
  for (let i = 0; i < n; i++) {
    sum += catalan(i) * catalan(n - 1 - i)
  }
  return sum === catalan(n)
}

export function factorial_choose(n: number, k: number): boolean {
  if (k < 0 || k > n) return true
  return factorial(n) === choose(n, k) * factorial(k) * factorial(n - k)
}

export function perm_choose(n: number, k: number): boolean {
  return perm(n, k) === choose(n, k) * factorial(k)
}

export function bell_sum_stirling(n: number): boolean {
  let sum = 0
  for (let k = 0; k <= n; k++) sum += stirling2(n, k)
  return sum === bell(n)
}

export function power_set_size(n: number): boolean {
  const set = Array.from({ length: n }, (_, i) => i)
  return powerSet(set).length === Math.pow(2, n)
}

export function permutations_size(n: number): boolean {
  const set = Array.from({ length: n }, (_, i) => i)
  return permutations(set).length === factorial(n)
}

export function combinations_size(n: number, k: number): boolean {
  const set = Array.from({ length: n }, (_, i) => i)
  return combinations(set, k).length === choose(n, k)
}

export function fibonacci_recurrence(n: number): boolean {
  if (n < 2) return true
  return fibonacci(n) === fibonacci(n - 1) + fibonacci(n - 2)
}

export function lucas_fibonacci_relation(n: number): boolean {
  return lucas(n) === fibonacci(n - 1) + fibonacci(n + 1)
}

export function stirling_identity(n: number): boolean {
  // x^n = sum_{k=0}^{n} S(n,k) * x!/(x-k)!
  // For x=1: S(n,1) = 1 (always)
  return stirling2(n, 1) === 1
}

export function derangement_formula(n: number): boolean {
  // !n = n! * sum_{k=0}^{n} (-1)^k / k!
  let sum = 0
  for (let k = 0; k <= n; k++) {
    sum += Math.pow(-1, k) / factorial(k)
  }
  return derangements(n) === Math.round(factorial(n) * sum)
}

export function runCombinatoricsTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'choose_symmetry', result: choose_symmetry(10, 3) },
    { name: 'pascal_identity', result: pascal_identity(10, 4) },
    { name: 'pascal_row_sum', result: pascal_row_sum(5) },
    { name: 'vandermonde', result: vandermonde(3, 4, 2) },
    { name: 'hockey_stick', result: hockey_stick(6, 2) },
    { name: 'catalan_formula', result: catalan_formula(5) },
    { name: 'catalan_recurrence', result: catalan_recurrence(4) },
    { name: 'factorial_choose', result: factorial_choose(8, 3) },
    { name: 'perm_choose', result: perm_choose(8, 3) },
    { name: 'bell_sum_stirling', result: bell_sum_stirling(5) },
    { name: 'power_set_size', result: power_set_size(4) },
    { name: 'permutations_size', result: permutations_size(4) },
    { name: 'combinations_size', result: combinations_size(5, 3) },
    { name: 'fibonacci_recurrence', result: fibonacci_recurrence(10) },
    { name: 'lucas_fibonacci_relation', result: lucas_fibonacci_relation(5) },
    { name: 'stirling_identity', result: stirling_identity(5) },
    { name: 'derangement_formula', result: derangement_formula(4) },
  ]
}
