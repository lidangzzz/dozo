/**
 * Order Theory: partial orders, total orders, well-orders, lattices
 * Inspired by mathlib4's Order.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createOrderTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PartialOrder', eSort(lvlSucc(lvlZero)))
  env.axiom('TotalOrder', eSort(lvlSucc(lvlZero)))
  env.axiom('WellOrder', eSort(lvlSucc(lvlZero)))
  return env
}

// ── Order Relations ──

export type OrderRelation<T> = (a: T, b: T) => boolean

/** Check if a relation is a partial order (reflexive, antisymmetric, transitive) */
export function isPartialOrder<T>(
  leq: OrderRelation<T>,
  samples: T[]
): boolean {
  for (const x of samples) {
    if (!leq(x, x)) return false // Reflexivity
  }
  for (const x of samples) {
    for (const y of samples) {
      if (leq(x, y) && leq(y, x) && JSON.stringify(x) !== JSON.stringify(y)) return false // Antisymmetry
    }
  }
  for (const x of samples) {
    for (const y of samples) {
      for (const z of samples) {
        if (leq(x, y) && leq(y, z) && !leq(x, z)) return false // Transitivity
      }
    }
  }
  return true
}

/** Check if a partial order is a total order */
export function isTotalOrder<T>(
  leq: OrderRelation<T>,
  samples: T[]
): boolean {
  if (!isPartialOrder(leq, samples)) return false
  for (const x of samples) {
    for (const y of samples) {
      if (!leq(x, y) && !leq(y, x)) return false // Totality
    }
  }
  return true
}

/** Check if a total order is a well-order (every non-empty subset has a least element) */
export function isWellOrder<T>(
  leq: OrderRelation<T>,
  samples: T[],
  subsets: T[][]
): boolean {
  if (!isTotalOrder(leq, samples)) return false
  for (const subset of subsets) {
    if (subset.length === 0) continue
    let least = subset[0]
    for (const x of subset) {
      if (leq(x, least)) least = x
    }
    // Verify least is actually <= all elements
    for (const x of subset) {
      if (!leq(least, x)) return false
    }
  }
  return true
}

/** Find the least element of a set */
export function leastElement<T>(leq: OrderRelation<T>, set: T[]): T | null {
  if (set.length === 0) return null
  let result = set[0]
  for (const x of set) {
    if (leq(x, result)) result = x
  }
  return result
}

/** Find the greatest element of a set */
export function greatestElement<T>(leq: OrderRelation<T>, set: T[]): T | null {
  if (set.length === 0) return null
  let result = set[0]
  for (const x of set) {
    if (leq(result, x)) result = x
  }
  return result
}

/** Find the supremum (least upper bound) */
export function supremum<T>(
  leq: OrderRelation<T>,
  set: T[],
  candidates: T[]
): T | null {
  const upperBounds = candidates.filter(c => set.every(s => leq(s, c)))
  if (upperBounds.length === 0) return null
  return leastElement(leq, upperBounds)
}

/** Find the infimum (greatest lower bound) */
export function infimum<T>(
  leq: OrderRelation<T>,
  set: T[],
  candidates: T[]
): T | null {
  const lowerBounds = candidates.filter(c => set.every(s => leq(c, s)))
  if (lowerBounds.length === 0) return null
  return greatestElement(leq, lowerBounds)
}

/** Check if one element covers another (Galois connection) */
export function isUpperBound<T>(leq: OrderRelation<T>, ub: T, set: T[]): boolean {
  return set.every(s => leq(s, ub))
}

export function isLowerBound<T>(leq: OrderRelation<T>, lb: T, set: T[]): boolean {
  return set.every(s => leq(lb, s))
}

/** Check if a function is monotone (order-preserving) */
export function isMonotone<T>(
  leq: OrderRelation<T>,
  f: (x: T) => T,
  samples: T[]
): boolean {
  for (const x of samples) {
    for (const y of samples) {
      if (leq(x, y) && !leq(f(x), f(y))) return false
    }
  }
  return true
}

/** Check if a function is strictly monotone */
export function isStrictlyMonotone<T>(
  leq: OrderRelation<T>,
  f: (x: T) => T,
  samples: T[]
): boolean {
  for (const x of samples) {
    for (const y of samples) {
      if (leq(x, y) && !leq(f(x), f(y))) return false
      if (JSON.stringify(x) !== JSON.stringify(y) && leq(f(x), f(y)) && leq(f(y), f(x))) return false
    }
  }
  return true
}

/** Verify Zorn's lemma (every chain has an upper bound => maximal element exists) */
export function verifyZornsLemma<T>(
  leq: OrderRelation<T>,
  chains: T[][],
  candidates: T[]
): boolean {
  // Every chain has an upper bound => there exists a maximal element
  for (const chain of chains) {
    const hasUpperBound = candidates.some(c => chain.every(s => leq(s, c)))
    if (!hasUpperBound) return false
 // Chain has upper bound, now check maximal elements exist
  }
  // Check that a maximal element exists among candidates
  // (At least one maximal element should exist)
  const maximalElements = candidates.filter(c =>
    !candidates.some(c2 => leq(c, c2) && JSON.stringify(c) !== JSON.stringify(c2))
  )
  return maximalElements.length > 0
}

// ── Example order relations ──

export const numericLeq: OrderRelation<number> = (a, b) => a <= b
export const numericGeq: OrderRelation<number> = (a, b) => a >= b
export const stringLeq: OrderRelation<string> = (a, b) => a <= b
export const setSubsetLeq: OrderRelation<Set<any>> = (a, b) => {
  for (const elem of a) {
    if (!b.has(elem)) return false
  }
  return true
}

// ── Theorems ──

export function runOrderTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Numeric <= is a partial order
  results.push({
    name: 'numeric_leq_partial_order',
    result: isPartialOrder(numericLeq, [1, 2, 3, 5, 8, 13, 0, -1, -5])
  })

  // 2. Numeric <= is a total order
  results.push({
    name: 'numeric_leq_total_order',
    result: isTotalOrder(numericLeq, [1, 2, 3, 5, 8, 13])
  })

  // 3. Numeric <= is a well-order on natural numbers
  results.push({
    name: 'numeric_leq_well_order',
    result: isWellOrder(numericLeq, [1, 2, 3, 5, 8], [[1, 2, 3], [3, 5, 8], [1], [8], [1, 2, 3, 5, 8]])
  })

  // 4. Least element
  results.push({
    name: 'least_element_correct',
    result: leastElement(numericLeq, [5, 3, 8, 1, 2]) === 1
  })

  // 5. Greatest element
  results.push({
    name: 'greatest_element_correct',
    result: greatestElement(numericLeq, [5, 3, 8, 1, 2]) === 8
  })

  // 6. Set subset is a partial order
  {
    const sets = [new Set([1, 2]), new Set([1]), new Set([2, 3]), new Set([1, 2, 3])]
    results.push({
      name: 'set_subset_partial_order',
      result: isPartialOrder(setSubsetLeq, sets)
    })
  }

  // 7. Set subset is NOT a total order (incomparable sets exist)
  {
    const sets = [new Set([1, 2]), new Set([3, 4])]
    results.push({
      name: 'set_subset_not_total_order',
      result: !isTotalOrder(setSubsetLeq, [...sets, new Set([1])])
    })
  }

  // 8. String <= is a total order
  results.push({
    name: 'string_leq_total_order',
    result: isTotalOrder(stringLeq, ['apple', 'banana', 'cherry', 'date'])
  })

  // 9. Monotone function: x^2 on [0, 5]
  results.push({
    name: 'monotone_x_squared',
    result: isMonotone(numericLeq, (x: number) => x * x, [0, 1, 2, 3, 4, 5])
  })

  // 10. Strictly monotone: x^3
  results.push({
    name: 'strictly_monotone_x_cubed',
    result: isStrictlyMonotone(numericLeq, (x: number) => x * x * x, [-2, -1, 0, 1, 2])
  })

  // 11. Supremum and infimum
  {
    const set = [1, 3, 5]
    const candidates = [0, 1, 2, 3, 4, 5, 6, 7]
    const sup = supremum(numericLeq, set, candidates)
    const inf = infimum(numericLeq, set, candidates)
    results.push({
      name: 'supremum_correct',
      result: sup === 5
    })
    results.push({
      name: 'infimum_correct',
      result: inf === 1
    })
  }

  // 12. Zorn's lemma verification
  {
    const chains = [[1, 2, 3], [5, 6], [0], [10, 11, 12]]
    const candidates = [3, 6, 0, 12, 100]
    results.push({
      name: 'zorns_lemma',
      result: verifyZornsLemma(numericLeq, chains, candidates)
    })
  }

  return results
}
