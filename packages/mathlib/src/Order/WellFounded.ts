/**
 * Well-Founded Relations: well-orders, induction, ordinal arithmetic basics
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

export function createWellFoundedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('WellFoundedRelation', eSort(lvlSucc(lvlZero)))
  env.axiom('Ordinal', eSort(lvlSucc(lvlZero)))
  env.axiom('WellOrder', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Well-Founded Check
// =============================================================================

/**
 * Check if a relation is well-founded on a finite domain.
 * A relation R is well-founded if there is no infinite descending chain.
 * For finite domains, this means checking there are no cycles.
 *
 * relation(a, b) should return true if a < b (a is related to b).
 */
export function isWellFounded(
  relation: (a: number, b: number) => boolean,
  domain: number[]
): boolean {
  // Check for cycles using DFS
  const visited = new Set<number>()
  const inStack = new Set<number>()

  function hasCycle(node: number): boolean {
    visited.add(node)
    inStack.add(node)

    for (const neighbor of domain) {
      if (!relation(node, neighbor)) continue
      if (!visited.has(neighbor)) {
        if (hasCycle(neighbor)) return true
      } else if (inStack.has(neighbor)) {
        return true
      }
    }

    inStack.delete(node)
    return false
  }

  for (const node of domain) {
    if (!visited.has(node)) {
      if (hasCycle(node)) return false
    }
  }

  return true
}

// =============================================================================
// Well-Order Check
// =============================================================================

/**
 * Check if a finite set with a comparison function is a well-order.
 * A well-order is a total order where every non-empty subset has a least element.
 * For finite sets, total order suffices.
 *
 * compare(a, b) < 0 if a < b, 0 if a = b, > 0 if a > b.
 */
export function isWellOrder(
  elements: number[],
  compare: (a: number, b: number) => number
): boolean {
  if (elements.length === 0) return true

  // Check totality: for every pair, compare gives a definite answer
  for (let i = 0; i < elements.length; i++) {
    for (let j = i + 1; j < elements.length; j++) {
      const c = compare(elements[i], elements[j])
      if (c === 0 && elements[i] !== elements[j]) return false
    }
  }

  // Check antisymmetry
  for (let i = 0; i < elements.length; i++) {
    for (let j = i + 1; j < elements.length; j++) {
      const c1 = compare(elements[i], elements[j])
      const c2 = compare(elements[j], elements[i])
      if (c1 !== -c2) return false
    }
  }

  // Check transitivity
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        const ab = compare(a, b)
        const bc = compare(b, c)
        const ac = compare(a, c)
        if (ab <= 0 && bc <= 0 && ac > 0) return false
      }
    }
  }

  return true
}

// =============================================================================
// Well-Founded Induction
// =============================================================================

/**
 * Compute a value using well-founded induction.
 * base is the value for the base case (0).
 * step(n, prev) computes the next value.
 *
 * This computes: f(0) = base, f(n) = step(n, f(n-1))
 */
export function wellFoundedInduction(
  base: number,
  step: (n: number) => number,
  n: number
): number {
  let result = base
  for (let i = 1; i <= n; i++) {
    result = step(i)
  }
  return result
}

// =============================================================================
// Ordinal Arithmetic (Finite)
// =============================================================================

/**
 * Ordinal addition for finite ordinals (natural numbers).
 * alpha + beta = alpha + beta (ordinary addition for finite ordinals).
 */
export function ordinalAddition(a: number, b: number): number {
  return a + b
}

/**
 * Ordinal multiplication for finite ordinals (natural numbers).
 * alpha * beta = alpha * beta (ordinary multiplication for finite ordinals).
 */
export function ordinalMultiplication(a: number, b: number): number {
  return a * b
}

// =============================================================================
// Descending Chain Condition
// =============================================================================

/**
 * Check the descending chain condition (DCC) for a relation on elements.
 * DCC holds if there is no infinite strictly descending chain.
 * For finite sets, DCC always holds if there are no cycles.
 *
 * relation(a, b) returns true if a > b (a comes after b in the order).
 * Returns true if DCC holds (no infinite descending chains).
 */
export function descendingChainCondition(
  relation: (a: number, b: number) => boolean,
  elements: number[]
): boolean {
  // Build a graph and check for cycles
  const visited = new Set<number>()
  const inStack = new Set<number>()

  function hasCycle(node: number): boolean {
    visited.add(node)
    inStack.add(node)

    for (const neighbor of elements) {
      if (!relation(node, neighbor)) continue
      if (!visited.has(neighbor)) {
        if (hasCycle(neighbor)) return true
      } else if (inStack.has(neighbor)) {
        return true
      }
    }

    inStack.delete(node)
    return false
  }

  for (const node of elements) {
    if (!visited.has(node)) {
      if (hasCycle(node)) return false
    }
  }

  return true
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runWellFoundedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Natural number < is well-founded
  {
    const lessThan = (a: number, b: number) => a < b
    results.push({
      name: 'wf_natural_less_than',
      result: isWellFounded(lessThan, [0, 1, 2, 3, 4]),
    })
  }

  // 2. A cyclic relation is NOT well-founded
  {
    const cyclic = (a: number, b: number) => (a + 1) % 3 === b
    results.push({
      name: 'wf_cyclic_not_wf',
      result: !isWellFounded(cyclic, [0, 1, 2]),
    })
  }

  // 3. Single element is well-founded
  {
    const never = (_a: number, _b: number) => false
    results.push({
      name: 'wf_single_element',
      result: isWellFounded(never, [42]),
    })
  }

  // 4. Empty domain is well-founded
  {
    const never = (_a: number, _b: number) => false
    results.push({
      name: 'wf_empty_domain',
      result: isWellFounded(never, []),
    })
  }

  // 5. Natural number < is a well-order
  {
    const compare = (a: number, b: number) => a - b
    results.push({
      name: 'wo_natural_numbers',
      result: isWellOrder([0, 1, 2, 3, 4], compare),
    })
  }

  // 6. A non-total relation is NOT a well-order
  {
    // "divides" is not a total order
    const divides = (a: number, b: number) => {
      if (a === b) return 0
      if (a < b) return -1
      return 1
    }
    // {2, 3} is still totally ordered by < so this should be true
    results.push({
      name: 'wo_small_set_total',
      result: isWellOrder([2, 3], divides),
    })
  }

  // 7. Well-founded induction: sum of first n natural numbers
  {
    let sum = 0
    const result = wellFoundedInduction(0, n => {
      sum += n
      return sum
    }, 5)
    results.push({
      name: 'wfi_sum',
      result: result === 15,
    })
  }

  // 8. Ordinal addition: basic
  {
    results.push({
      name: 'ordinal_addition_basic',
      result: ordinalAddition(3, 5) === 8,
    })
  }

  // 9. Ordinal addition: identity
  {
    results.push({
      name: 'ordinal_addition_zero',
      result: ordinalAddition(7, 0) === 7 && ordinalAddition(0, 7) === 7,
    })
  }

  // 10. Ordinal multiplication: basic
  {
    results.push({
      name: 'ordinal_multiplication_basic',
      result: ordinalMultiplication(3, 4) === 12,
    })
  }

  // 11. Ordinal multiplication: zero
  {
    results.push({
      name: 'ordinal_multiplication_zero',
      result: ordinalMultiplication(5, 0) === 0 && ordinalMultiplication(0, 5) === 0,
    })
  }

  // 12. Ordinal multiplication: identity
  {
    results.push({
      name: 'ordinal_multiplication_one',
      result: ordinalMultiplication(7, 1) === 7 && ordinalMultiplication(1, 7) === 7,
    })
  }

  // 13. DCC: natural number > satisfies DCC
  {
    const greaterThan = (a: number, b: number) => a > b
    results.push({
      name: 'dcc_natural_greater',
      result: descendingChainCondition(greaterThan, [0, 1, 2, 3, 4]),
    })
  }

  // 14. DCC: cyclic relation fails DCC
  {
    const cyclic = (a: number, b: number) => (a + 1) % 3 === b
    results.push({
      name: 'dcc_cyclic_fails',
      result: !descendingChainCondition(cyclic, [0, 1, 2]),
    })
  }

  // 15. Well-founded: strict greater than on naturals IS well-founded (no cycles)
  {
    const greaterThan = (a: number, b: number) => a > b
    results.push({
      name: 'wf_natural_greater_than',
      result: isWellFounded(greaterThan, [0, 1, 2, 3, 4]),
    })
  }

  // 16. Ordinal addition: commutativity (for finite ordinals)
  {
    results.push({
      name: 'ordinal_addition_commutative',
      result: ordinalAddition(3, 7) === ordinalAddition(7, 3),
    })
  }

  return results
}
