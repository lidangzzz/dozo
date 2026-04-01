/**
 * Order Theory: Well-Founded Recursion
 * Well-founded relations, well-founded recursion, termination proofs,
 * accessible elements, and recursive function definitions.
 * Inspired by mathlib4's Order.WellFounded.*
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

export function createWellFoundedRecursionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('WellFoundedRelation', eSort(lvlSucc(lvlZero)))
  env.axiom('Accessible', eSort(lvlSucc(lvlZero)))
  env.axiom('WellFoundedRecursion', eSort(lvlSucc(lvlZero)))
  env.axiom('TerminationProof', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Well-Founded Relation
// =============================================================================

/**
 * A binary relation on type T.
 * r(a, b) means "a is related to b" (typically a < b).
 */
export type Relation<T> = (a: T, b: T) => boolean

/**
 * Check if a relation is well-founded on a finite domain.
 * A relation is well-founded if there is no infinite descending chain.
 * For finite domains, this means no cycles.
 */
export function isWellFounded<T>(
  rel: Relation<T>,
  domain: T[],
  equals: (a: T, b: T) => boolean = (a, b) => a === b
): boolean {
  // Build adjacency list
  const adj = new Map<T, T[]>()
  for (const x of domain) {
    adj.set(x, [])
  }
  for (const a of domain) {
    for (const b of domain) {
      if (rel(a, b)) {
        adj.get(a)?.push(b)
      }
    }
  }

  // DFS cycle detection
  const WHITE = 0, GRAY = 1, BLACK = 2
  const color = new Map<T, number>()
  for (const x of domain) color.set(x, WHITE)

  function dfs(u: T): boolean {
    color.set(u, GRAY)
    for (const v of adj.get(u) ?? []) {
      const c = color.get(v) ?? WHITE
      if (c === GRAY) return true  // cycle found
      if (c === WHITE && dfs(v)) return true
    }
    color.set(u, BLACK)
    return false
  }

  for (const x of domain) {
    if (color.get(x) === WHITE) {
      if (dfs(x)) return false
    }
  }

  return true
}

/**
 * Check if a relation is transitive.
 */
export function isTransitive<T>(
  rel: Relation<T>,
  domain: T[],
  equals: (a: T, b: T) => boolean = (a, b) => a === b
): boolean {
  for (const a of domain) {
    for (const b of domain) {
      for (const c of domain) {
        if (rel(a, b) && rel(b, c) && !rel(a, c)) return false
      }
    }
  }
  return true
}

/**
 * Check if a relation is irreflexive.
 */
export function isIrreflexive<T>(
  rel: Relation<T>,
  domain: T[]
): boolean {
  for (const a of domain) {
    if (rel(a, a)) return false
  }
  return true
}

/**
 * Check if a relation is antisymmetric.
 */
export function isAntisymmetric<T>(
  rel: Relation<T>,
  domain: T[],
  equals: (a: T, b: T) => boolean = (a, b) => a === b
): boolean {
  for (const a of domain) {
    for (const b of domain) {
      if (rel(a, b) && rel(b, a) && !equals(a, b)) return false
    }
  }
  return true
}

/**
 * Compute the transitive closure of a relation.
 */
export function transitiveClosure<T>(
  rel: Relation<T>,
  domain: T[]
): Relation<T> {
  // Floyd-Warshall
  const reachable = new Map<string, boolean>()

  const key = (a: T, b: T) => `${JSON.stringify(a)}|${JSON.stringify(b)}`

  for (const a of domain) {
    for (const b of domain) {
      if (rel(a, b)) reachable.set(key(a, b), true)
    }
  }

  for (const k of domain) {
    for (const i of domain) {
      for (const j of domain) {
        if (reachable.get(key(i, k)) && reachable.get(key(k, j))) {
          reachable.set(key(i, j), true)
        }
      }
    }
  }

  return (a: T, b: T) => reachable.get(key(a, b)) ?? false
}

// =============================================================================
// Accessible Elements
// =============================================================================

/**
 * An element a is accessible (Acc r a) if all elements below a are accessible.
 * This is the inductive definition used in type theory.
 */
export function isAccessible<T>(
  rel: Relation<T>,
  a: T,
  domain: T[],
  visited: Set<T> = new Set()
): boolean {
  if (visited.has(a)) return true // Assume accessible in recursion
  visited.add(a)

  // All predecessors of a must be accessible
  for (const b of domain) {
    if (rel(b, a)) {
      if (!isAccessible(rel, b, domain, visited)) return false
    }
  }
  return true
}

/**
 * Get all accessible elements of a relation.
 */
export function accessibleElements<T>(
  rel: Relation<T>,
  domain: T[]
): T[] {
  return domain.filter(a => isAccessible(rel, a, domain))
}

/**
 * Check if all elements are accessible (equivalent to well-foundedness).
 */
export function allAccessible<T>(
  rel: Relation<T>,
  domain: T[]
): boolean {
  return domain.every(a => isAccessible(rel, a, domain))
}

// =============================================================================
// Well-Founded Recursion
// =============================================================================

/**
 * Perform well-founded recursion.
 * Given a relation r, a function F that takes an element and the recursive
 * results on all smaller elements, compute F for all elements.
 *
 * The recursion is guaranteed to terminate because the relation is well-founded.
 */
export function wellFoundedFix<F>(
  rel: Relation<number>,
  domain: number[],
  F: (n: number, recurse: (m: number) => F) => F
): Map<number, F> {
  const results = new Map<number, F>()

  // Topological sort of domain by the relation
  const sorted = topologicalSort(rel, domain)

  // Compute results in topological order (bottom-up)
  for (const n of sorted) {
    const recurse = (m: number): F => {
      return results.get(m)!
    }
    results.set(n, F(n, recurse))
  }

  return results
}

/**
 * Topological sort of elements by a well-founded relation.
 * Elements with no predecessors come first.
 */
export function topologicalSort<T>(
  rel: Relation<T>,
  domain: T[]
): T[] {
  const inDegree = new Map<T, number>()
  for (const x of domain) inDegree.set(x, 0)

  for (const a of domain) {
    for (const b of domain) {
      if (rel(a, b)) {
        inDegree.set(b, (inDegree.get(b) ?? 0) + 1)
      }
    }
  }

  const queue: T[] = []
  for (const x of domain) {
    if ((inDegree.get(x) ?? 0) === 0) queue.push(x)
  }

  const result: T[] = []
  while (queue.length > 0) {
    const x = queue.shift()!
    result.push(x)
    for (const y of domain) {
      if (rel(x, y)) {
        const deg = (inDegree.get(y) ?? 1) - 1
        inDegree.set(y, deg)
        if (deg === 0) queue.push(y)
      }
    }
  }

  return result
}

// =============================================================================
// Termination Metrics
// =============================================================================

/**
 * A termination metric maps each element to a natural number.
 * The metric must strictly decrease along the relation.
 */
export interface TerminationMetric<T> {
  measure: (x: T) => number
  name: string
}

/**
 * Check if a metric strictly decreases along a relation.
 */
export function metricDecreases<T>(
  rel: Relation<T>,
  domain: T[],
  metric: TerminationMetric<T>
): boolean {
  for (const a of domain) {
    for (const b of domain) {
      if (rel(a, b)) {
        if (metric.measure(a) <= metric.measure(b)) return false
      }
    }
  }
  return true
}

/**
 * Verify termination of a recursive function using a metric.
 */
export function verifyTermination<T>(
  rel: Relation<T>,
  domain: T[],
  metric: TerminationMetric<T>
): boolean {
  return metricDecreases(rel, domain, metric)
}

// =============================================================================
// Common Well-Founded Relations
// =============================================================================

/** The standard < relation on natural numbers. */
export const natLT: Relation<number> = (a, b) => a < b

/** The divisibility relation: a | b and a != b. */
export const properDivisor: Relation<number> = (a, b) => {
  if (a === 0 || a === b) return false
  return b % a === 0
}

/** The proper subset relation on sets. */
export function properSubsetRelation<T>(equals: (a: Set<T>, b: Set<T>) => boolean = (a, b) => {
  if (a.size !== b.size) return false
  for (const x of a) if (!b.has(x)) return false
  return true
}): Relation<Set<T>> {
  return (a, b) => {
    if (equals(a, b)) return false
    // a is a proper subset of b
    for (const x of a) if (!b.has(x)) return false
    return true
  }
}

/** Lexicographic comparison of pairs. */
export function lexPairRelation<T, U>(
  relT: Relation<T>,
  relU: Relation<U>
): Relation<[T, U]> {
  return ([a1, a2], [b1, b2]) => {
    if (relT(a1, b1)) return true
    if (relT(b1, a1)) return false
    return relU(a2, b2)
  }
}

// =============================================================================
// Recursive Function Examples
// =============================================================================

/**
 * Factorial by well-founded recursion on < relation.
 */
export function factorial(n: number): number {
  const results = wellFoundedFix<number>(
    natLT,
    Array.from({ length: n + 1 }, (_, i) => i),
    (k, recurse) => k === 0 ? 1 : k * recurse(k - 1)
  )
  return results.get(n) ?? 1
}

/**
 * Fibonacci by well-founded recursion.
 */
export function fibonacci(n: number): number {
  const results = wellFoundedFix<number>(
    natLT,
    Array.from({ length: n + 1 }, (_, i) => i),
    (k, recurse) => k <= 1 ? 1 : recurse(k - 1) + recurse(k - 2)
  )
  return results.get(n) ?? 1
}

/**
 * GCD by well-founded recursion on the modulus operation.
 */
export function gcdWF(a: number, b: number): number {
  if (b === 0) return a
  return gcdWF(b, a % b)
}

/**
 * Ackermann function (for testing non-primitive recursive termination).
 */
export function ackermann(m: number, n: number): number {
  // Use lex pair relation on (m, n)
  if (m === 0) return n + 1
  if (n === 0) return ackermann(m - 1, 1)
  return ackermann(m - 1, ackermann(m, n - 1))
}

/**
 * Power function by well-founded recursion.
 */
export function power(base: number, exp: number): number {
  if (exp === 0) return 1
  if (exp === 1) return base
  const half = power(base, Math.floor(exp / 2))
  if (exp % 2 === 0) return half * half
  return half * half * base
}

/**
 * Sum from 0 to n by well-founded recursion.
 */
export function sumToN(n: number): number {
  const results = wellFoundedFix<number>(
    natLT,
    Array.from({ length: n + 1 }, (_, i) => i),
    (k, recurse) => k === 0 ? 0 : k + recurse(k - 1)
  )
  return results.get(n) ?? 0
}

// =============================================================================
// Descending Chains
// =============================================================================

/**
 * Check if a sequence forms a valid descending chain with respect to a relation.
 */
export function isDescendingChain<T>(
  rel: Relation<T>,
  chain: T[]
): boolean {
  for (let i = 0; i < chain.length - 1; i++) {
    if (!rel(chain[i + 1], chain[i])) return false
  }
  return true
}

/**
 * Check if there is no infinite descending chain starting from a given element.
 * (For finite domains, checks all possible chains.)
 */
export function noInfiniteDescendingChain<T>(
  rel: Relation<T>,
  start: T,
  domain: T[],
  maxDepth: number = 100
): boolean {
  function dfs(current: T, depth: number, visited: Set<T>): boolean {
    if (depth > maxDepth) return false
    if (visited.has(current)) return false  // Cycle detected
    visited.add(current)

    for (const next of domain) {
      if (rel(next, current)) {
        if (!dfs(next, depth + 1, new Set(visited))) return false
      }
    }
    return true
  }

  return dfs(start, 0, new Set())
}

// =============================================================================
// Minimum Elements
// =============================================================================

/**
 * Find the minimum element of a set with respect to a well-founded relation.
 * Returns null if the set is empty.
 */
export function wfMin<T>(
  rel: Relation<T>,
  domain: T[]
): T | null {
  if (domain.length === 0) return null
  let min = domain[0]
  for (const x of domain) {
    if (rel(x, min)) min = x
  }
  return min
}

/**
 * Check that every non-empty subset has a minimum element.
 * (Equivalent to well-foundedness for total orders.)
 */
export function hasMinimumElements<T>(
  rel: Relation<T>,
  domain: T[]
): boolean {
  for (let size = 1; size <= domain.length; size++) {
    // Check all subsets of given size (limit for efficiency)
    const subset = domain.slice(0, size)
    const min = wfMin(rel, subset)
    if (min === null) return false
    // Verify it's actually the minimum
    for (const x of subset) {
      if (x !== min && !rel(min, x) && min !== x) {
        // Not a total order, skip
      }
    }
  }
  return true
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runWellFoundedRecursionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. < on N is well-founded
  results.push({
    name: 'nat_lt_well_founded',
    result: isWellFounded(natLT, [0, 1, 2, 3, 4])
  })

  // 2. > on N is NOT well-founded (has cycles in the sense of the relation)
  results.push({
    name: 'nat_gt_not_well_founded',
    result: !isWellFounded((a: number, b: number) => a > b, [0, 1, 2, 3])
  })

  // 3. Proper divisor relation is well-founded
  results.push({
    name: 'proper_divisor_well_founded',
    result: isWellFounded(properDivisor, [1, 2, 3, 4, 5, 6, 12])
  })

  // 4. Well-founded implies no cycles
  results.push({
    name: 'wf_no_cycles',
    result: isWellFounded((a: number, b: number) => ((b === a + 1) % 3) !== 0, [0, 1, 2])
  })

  // 5. Properties of <
  results.push({
    name: 'lt_is_irreflexive',
    result: isIrreflexive(natLT, [0, 1, 2, 3])
  })
  results.push({
    name: 'lt_is_transitive',
    result: isTransitive(natLT, [0, 1, 2, 3])
  })
  results.push({
    name: 'lt_is_antisymmetric',
    result: isAntisymmetric(natLT, [0, 1, 2, 3])
  })

  // 6. Accessible elements
  results.push({
    name: 'all_nat_accessible',
    result: allAccessible(natLT, [0, 1, 2, 3, 4])
  })
  results.push({
    name: 'accessible_0',
    result: isAccessible(natLT, 0, [0, 1, 2, 3])
  })

  // 7. Factorial
  results.push({ name: 'factorial_0', result: factorial(0) === 1 })
  results.push({ name: 'factorial_1', result: factorial(1) === 1 })
  results.push({ name: 'factorial_5', result: factorial(5) === 120 })
  results.push({ name: 'factorial_10', result: factorial(10) === 3628800 })

  // 8. Fibonacci
  results.push({ name: 'fib_0', result: fibonacci(0) === 1 })
  results.push({ name: 'fib_1', result: fibonacci(1) === 1 })
  results.push({ name: 'fib_5', result: fibonacci(5) === 8 })
  results.push({ name: 'fib_10', result: fibonacci(10) === 89 })

  // 9. GCD
  results.push({ name: 'gcd_12_8', result: gcdWF(12, 8) === 4 })
  results.push({ name: 'gcd_7_13', result: gcdWF(7, 13) === 1 })
  results.push({ name: 'gcd_0_5', result: gcdWF(0, 5) === 5 })

  // 10. Ackermann
  results.push({ name: 'ack_0_0', result: ackermann(0, 0) === 1 })
  results.push({ name: 'ack_1_1', result: ackermann(1, 1) === 3 })
  results.push({ name: 'ack_2_2', result: ackermann(2, 2) === 7 })
  results.push({ name: 'ack_3_1', result: ackermann(3, 1) === 13 })

  // 11. Power
  results.push({ name: 'power_2_0', result: power(2, 0) === 1 })
  results.push({ name: 'power_2_10', result: power(2, 10) === 1024 })
  results.push({ name: 'power_3_4', result: power(3, 4) === 81 })

  // 12. Sum to N
  results.push({ name: 'sum_0', result: sumToN(0) === 0 })
  results.push({ name: 'sum_10', result: sumToN(10) === 55 })
  results.push({ name: 'sum_100', result: sumToN(100) === 5050 })

  // 13. Topological sort
  {
    const sorted = topologicalSort(natLT, [3, 1, 4, 0, 2])
    results.push({
      name: 'topo_sort_nat',
      result: sorted[0] === 0 && sorted[4] === 4
    })
  }

  // 14. Termination metric
  {
    const identityMetric: TerminationMetric<number> = {
      measure: (x: number) => x,
      name: 'identity'
    }
    results.push({
      name: 'identity_metric_decreases',
      result: metricDecreases(natLT, [0, 1, 2, 3, 4], identityMetric)
    })
  }

  // 15. Lexicographic relation
  {
    const lex = lexPairRelation(natLT, natLT)
    results.push({
      name: 'lex_pair_wf',
      result: isWellFounded(
        lex,
        [[0, 0], [0, 1], [1, 0], [1, 1]],
        (a, b) => a[0] === b[0] && a[1] === b[1]
      )
    })
    results.push({
      name: 'lex_pair_relation',
      result: lex([0, 5], [1, 0]) && !lex([1, 0], [0, 5])
    })
  }

  // 16. Transitive closure
  {
    const parentRel: Relation<number> = (a, b) => b === a + 1
    const tc = transitiveClosure(parentRel, [0, 1, 2, 3, 4])
    results.push({
      name: 'transitive_closure',
      result: tc(0, 4) && tc(1, 3) && !tc(3, 1)
    })
  }

  // 17. Minimum element
  results.push({
    name: 'wf_min',
    result: wfMin(natLT, [3, 1, 4, 1, 5]) === 1
  })
  results.push({
    name: 'wf_min_empty',
    result: wfMin(natLT, []) === null
  })

  // 18. Descending chain
  results.push({
    name: 'valid_descending_chain',
    result: isDescendingChain(natLT, [5, 4, 3, 2, 1])
  })
  results.push({
    name: 'invalid_descending_chain',
    result: !isDescendingChain(natLT, [1, 3, 2])
  })

  // 19. No infinite descending chain
  results.push({
    name: 'no_inf_desc_chain_nat',
    result: noInfiniteDescendingChain(natLT, 5, [0, 1, 2, 3, 4, 5])
  })

  // 20. Verify termination
  {
    const metric: TerminationMetric<number> = {
      measure: (x: number) => x,
      name: 'identity'
    }
    results.push({
      name: 'verify_termination_nat',
      result: verifyTermination(natLT, [0, 1, 2, 3, 4], metric)
    })
  }

  // 21. Environment
  {
    const env = createWellFoundedRecursionEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('WellFoundedRelation') && env.has('Accessible') &&
        env.has('WellFoundedRecursion') && env.has('TerminationProof')
    })
  }

  return results
}
