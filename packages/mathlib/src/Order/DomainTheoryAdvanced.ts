/**
 * Advanced Domain Theory: Scott domains, continuous lattices, algebraic domains,
 * powerdomains, recursive domain equations, fixed-point computation.
 * Inspired by mathlib4's Order.DomainTheory.*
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

export function createDomainTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ScottDomain', eSort(lvlSucc(lvlZero)))
  env.axiom('ContinuousLattice', eSort(lvlSucc(lvlZero)))
  env.axiom('AlgebraicDomain', eSort(lvlSucc(lvlZero)))
  env.axiom('Powerdomain', eSort(lvlSucc(lvlZero)))
  env.axiom('RecursiveDomain', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Basic Domain / Partial Order
// ============================================================================

/** A preordered set with a least element (bottom) */
export interface Domain<T> {
  /** Partial order comparison: a <= b */
  leq: (a: T, b: T) => boolean
  /** Equality */
  eq: (a: T, b: T) => boolean
  /** Bottom element */
  bottom: T
  /** All elements (for finite domains) */
  elements: T[]
}

/** Check if a domain satisfies reflexivity */
export function verifyReflexivity<T>(dom: Domain<T>): boolean {
  for (const a of dom.elements) {
    if (!dom.leq(a, a)) return false
  }
  return true
}

/** Check if a domain satisfies transitivity */
export function verifyTransitivity<T>(dom: Domain<T>): boolean {
  for (const a of dom.elements) {
    for (const b of dom.elements) {
      for (const c of dom.elements) {
        if (dom.leq(a, b) && dom.leq(b, c) && !dom.leq(a, c)) return false
      }
    }
  }
  return true
}

/** Check if a domain satisfies antisymmetry */
export function verifyAntisymmetry<T>(dom: Domain<T>): boolean {
  for (const a of dom.elements) {
    for (const b of dom.elements) {
      if (dom.leq(a, b) && dom.leq(b, a) && !dom.eq(a, b)) return false
    }
  }
  return true
}

/** Check that bottom is indeed the least element */
export function verifyBottomIsLeast<T>(dom: Domain<T>): boolean {
  for (const a of dom.elements) {
    if (!dom.leq(dom.bottom, a)) return false
  }
  return true
}

// ============================================================================
// Directed Complete Partial Orders (DCPOs)
// ============================================================================

/** Check if a set is directed: non-empty and every pair has an upper bound */
export function isDirected<T>(dom: Domain<T>, set: T[]): boolean {
  if (set.length === 0) return false
  for (let i = 0; i < set.length; i++) {
    for (let j = i + 1; j < set.length; j++) {
      let hasUpperBound = false
      for (const k of set) {
        if (dom.leq(set[i], k) && dom.leq(set[j], k)) {
          hasUpperBound = true
          break
        }
      }
      if (!hasUpperBound) return false
    }
  }
  return true
}

/** Compute the least upper bound (supremum) of a set in a finite domain */
export function supremum<T>(dom: Domain<T>, set: T[]): T | null {
  if (set.length === 0) return null

  // Find all upper bounds
  const upperBounds = dom.elements.filter(b =>
    set.every(a => dom.leq(a, b))
  )

  if (upperBounds.length === 0) return null

  // Find the least upper bound
  for (const ub of upperBounds) {
    if (upperBounds.every(other => dom.leq(ub, other))) {
      return ub
    }
  }
  return null
}

/** Check if a domain is directed complete (all directed sets have suprema) */
export function verifyDirectedCompleteness<T>(dom: Domain<T>): boolean {
  // For finite domains, all directed sets have suprema
  // Check all subsets that are directed
  const subsets = generateSubsets(dom.elements)
  for (const subset of subsets) {
    if (isDirected(dom, subset)) {
      const sup = supremum(dom, subset)
      if (sup === null) return false
    }
  }
  return true
}

// ============================================================================
// Scott Domains
// ============================================================================

/**
 * A Scott domain is a bounded-complete algebraic CPO.
 * We model this with a finite poset that has bottom and all bounded sets have suprema.
 */

/** Check bounded completeness: every set with an upper bound has a least upper bound */
export function verifyBoundedCompleteness<T>(dom: Domain<T>): boolean {
  const subsets = generateSubsets(dom.elements)
  for (const subset of subsets) {
    if (subset.length === 0) continue
    // Check if subset has any upper bound
    const upperBounds = dom.elements.filter(b =>
      subset.every(a => dom.leq(a, b))
    )
    if (upperBounds.length > 0) {
      // Must have a least upper bound
      const sup = supremum(dom, subset)
      if (sup === null) return false
    }
  }
  return true
}

// ============================================================================
// Continuous Lattices
// ============================================================================

/**
 * A continuous lattice is a complete lattice where every element is the
 * directed supremum of elements way below it.
 * "a is way below b" (a << b) means for any directed set D with b <= sup(D),
 * a <= d for some d in D.
 *
 * For finite domains, way-below coincides with the order relation.
 */

/** Check if a is way-below b. For finite domains, this means a < b and
 * for every directed set D with sup(D) >= b, some d in D satisfies a <= d. */
export function wayBelow<T>(dom: Domain<T>, a: T, b: T): boolean {
  // In finite domains, a << b iff a <= b
  return dom.leq(a, b)
}

/** Compute the way-below basis for an element */
export function wayBelowBasis<T>(dom: Domain<T>, b: T): T[] {
  return dom.elements.filter(a => wayBelow(dom, a, b))
}

/** Verify that a domain is a continuous lattice (for finite domains: complete lattice) */
export function verifyContinuousLattice<T>(dom: Domain<T>): boolean {
  // Must be a complete lattice: all subsets have suprema
  const subsets = generateSubsets(dom.elements)
  for (const subset of subsets) {
    if (subset.length === 0) continue
    const sup = supremum(dom, subset)
    if (sup === null) return false
  }

  // Every element must be the supremum of elements way-below it
  for (const b of dom.elements) {
    const basis = wayBelowBasis(dom, b)
    if (basis.length === 0) continue
    const supBasis = supremum(dom, basis)
    if (supBasis === null || !dom.eq(supBasis, b)) return false
  }

  return true
}

// ============================================================================
// Algebraic Domains
// ============================================================================

/**
 * An element c is compact (finite) if c << c (i.e., c is way-below itself).
 * An algebraic domain is one where every element is the supremum of compact elements below it.
 */

/** Check if an element is compact: c << c, which for finite domains means c <= c (always true) */
export function isCompact<T>(dom: Domain<T>, c: T): boolean {
  // In finite domains, every element is compact
  // c is compact if for every directed set D with c <= sup(D), c <= d for some d in D
  // For finite domains, this is always true (take D itself finite)
  return true
}

/** Get all compact elements */
export function compactElements<T>(dom: Domain<T>): T[] {
  return dom.elements.filter(c => isCompact(dom, c))
}

/** Verify algebraic domain property */
export function verifyAlgebraicDomain<T>(dom: Domain<T>): boolean {
  // Every element should be the supremum of compact elements below it
  for (const b of dom.elements) {
    const compacts = compactElements(dom).filter(c => dom.leq(c, b))
    if (compacts.length === 0 && !dom.eq(b, dom.bottom)) {
      // Non-bottom element with no compact elements below it
      return false
    }
    if (compacts.length > 0) {
      const sup = supremum(dom, compacts)
      if (sup === null || !dom.eq(sup, b)) return false
    }
  }
  return true
}

// ============================================================================
// Powerdomains
// ============================================================================

/**
 * The three classical powerdomains:
 * 1. Hoare (lower) powerdomain: closed downward sets
 * 2. Smyth (upper) powerdomain: compact upward-closed sets
 * 3. Plotkin (convex) powerdomain: those closed under both
 */

/** Compute the Hoare (lower) powerdomain: all non-empty lower-closed subsets */
export function hoarePowerdomain<T>(dom: Domain<T>): T[][] {
  const result: T[][] = []
  const subsets = generateNonEmptySubsets(dom.elements)

  for (const subset of subsets) {
    if (isLowerClosed(dom, subset)) {
      result.push(subset)
    }
  }
  return result
}

/** Compute the Smyth (upper) powerdomain: all non-empty upper-closed subsets */
export function smythPowerdomain<T>(dom: Domain<T>): T[][] {
  const result: T[][] = []
  const subsets = generateNonEmptySubsets(dom.elements)

  for (const subset of subsets) {
    if (isUpperClosed(dom, subset)) {
      result.push(subset)
    }
  }
  return result
}

/** Check if a set is lower-closed: if b in S and a <= b then a in S */
function isLowerClosed<T>(dom: Domain<T>, set: T[]): boolean {
  const setMembers = new Set(set.map(s => JSON.stringify(s)))
  for (const b of set) {
    for (const a of dom.elements) {
      if (dom.leq(a, b) && !setMembers.has(JSON.stringify(a))) return false
    }
  }
  return true
}

/** Check if a set is upper-closed: if a in S and a <= b then b in S */
function isUpperClosed<T>(dom: Domain<T>, set: T[]): boolean {
  const setMembers = new Set(set.map(s => JSON.stringify(s)))
  for (const a of set) {
    for (const b of dom.elements) {
      if (dom.leq(a, b) && !setMembers.has(JSON.stringify(b))) return false
    }
  }
  return true
}

// ============================================================================
// Recursive Domain Equations
// ============================================================================

/**
 * Solve a recursive domain equation D ~= F(D) using Kleene iteration
 * starting from bottom.
 * F must be a functor on domains (monotone and continuous).
 */

/** A domain functor: maps domains to domains */
export interface DomainFunctor<T> {
  apply: (dom: Domain<T>) => Domain<T>
}

/** Solve D = F(D) via Kleene iteration: D_0 = {bot}, D_{n+1} = F(D_n) */
export function solveRecursiveEquation<T>(
  baseDomain: Domain<T>,
  functor: DomainFunctor<T>,
  maxIterations: number
): Domain<T> {
  let current = baseDomain
  for (let i = 0; i < maxIterations; i++) {
    const next = functor.apply(current)
    // Check if we've reached a fixed point
    if (domainsEqual(current, next)) return current
    current = next
  }
  return current
}

/** Check if two domains are equal (same elements and order) */
function domainsEqual<T>(d1: Domain<T>, d2: Domain<T>): boolean {
  if (d1.elements.length !== d2.elements.length) return false
  for (const a of d1.elements) {
    if (!d2.elements.some(b => d1.eq(a, b) && d2.eq(a, b))) return false
  }
  return true
}

// ============================================================================
// Fixed-Point Computation
// ============================================================================

/**
 * Compute the least fixed point of a monotone function f on a finite domain.
 * Uses Kleene iteration: x_0 = bot, x_{n+1} = f(x_n) until convergence.
 */
export function leastFixedPoint<T>(
  dom: Domain<T>,
  f: (x: T) => T,
  maxIterations: number
): T {
  let current = dom.bottom
  for (let i = 0; i < maxIterations; i++) {
    const next = f(current)
    if (dom.eq(current, next)) return current
    current = next
  }
  return current
}

/**
 * Compute the greatest fixed point of a monotone function on a finite domain.
 * Start from the top element and iterate downward.
 */
export function greatestFixedPoint<T>(
  dom: Domain<T>,
  f: (x: T) => T,
  maxIterations: number
): T {
  // Find top: the greatest element
  let top = dom.bottom
  for (const e of dom.elements) {
    if (dom.leq(top, e)) top = e
  }

  let current = top
  for (let i = 0; i < maxIterations; i++) {
    const next = f(current)
    if (dom.eq(current, next)) return current
    current = next
  }
  return current
}

// ============================================================================
// Concrete Domains
// ============================================================================

/** The flat domain of natural numbers: bot < 0, bot < 1, bot < 2, ... */
export function flatNatDomain(n: number): Domain<number> {
  const elements = [-1, ...Array.from({ length: n }, (_, i) => i)] // -1 is bottom
  return {
    leq: (a: number, b: number) => a === -1 || a === b,
    eq: (a: number, b: number) => a === b,
    bottom: -1,
    elements,
  }
}

/** The power set domain (subset lattice): elements are subsets of {0, ..., n-1} */
export function powersetDomain(n: number): Domain<number[]> {
  const elements: number[][] = []
  for (let mask = 0; mask < (1 << n); mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(i)
    }
    elements.push(subset)
  }

  return {
    leq: (a: number[], b: number[]) => {
      const setB = new Set(b)
      return a.every(x => setB.has(x))
    },
    eq: (a: number[], b: number[]) => {
      if (a.length !== b.length) return false
      const setB = new Set(b)
      return a.every(x => setB.has(x))
    },
    bottom: [],
    elements,
  }
}

/** Three-element chain domain: bot < mid < top */
export const chainDomain3: Domain<string> = {
  leq: (a: string, b: string) => {
    const order: Record<string, number> = { bot: 0, mid: 1, top: 2 }
    return order[a] <= order[b]
  },
  eq: (a: string, b: string) => a === b,
  bottom: 'bot',
  elements: ['bot', 'mid', 'top'],
}

// ============================================================================
// Helper Functions
// ============================================================================

function generateSubsets<T>(arr: T[]): T[][] {
  const result: T[][] = []
  for (let mask = 0; mask < (1 << arr.length); mask++) {
    const subset: T[] = []
    for (let i = 0; i < arr.length; i++) {
      if (mask & (1 << i)) subset.push(arr[i])
    }
    result.push(subset)
  }
  return result
}

function generateNonEmptySubsets<T>(arr: T[]): T[][] {
  return generateSubsets(arr).filter(s => s.length > 0)
}

// ============================================================================
// Theorems
// ============================================================================

export function runDomainTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Flat natural number domain
  const flatDom = flatNatDomain(5)

  // 1. Poset laws for flat domain
  results.push({
    name: 'flat_domain_reflexivity',
    result: verifyReflexivity(flatDom),
  })
  results.push({
    name: 'flat_domain_transitivity',
    result: verifyTransitivity(flatDom),
  })
  results.push({
    name: 'flat_domain_antisymmetry',
    result: verifyAntisymmetry(flatDom),
  })
  results.push({
    name: 'flat_domain_bottom_is_least',
    result: verifyBottomIsLeast(flatDom),
  })

  // 2. Directed completeness
  results.push({
    name: 'flat_domain_directed_completeness',
    result: verifyDirectedCompleteness(flatDom),
  })

  // 3. Scott domain properties (bounded completeness)
  results.push({
    name: 'flat_domain_bounded_completeness',
    result: verifyBoundedCompleteness(flatDom),
  })

  // 4. Algebraic domain
  results.push({
    name: 'flat_domain_algebraic',
    result: verifyAlgebraicDomain(flatDom),
  })

  // 5. Continuous lattice (on the chain domain)
  results.push({
    name: 'chain_domain_continuous_lattice',
    result: verifyContinuousLattice(chainDomain3),
  })

  // 6. Powerset domain
  const psDom = powersetDomain(2)
  results.push({
    name: 'powerset_domain_reflexivity',
    result: verifyReflexivity(psDom),
  })
  results.push({
    name: 'powerset_domain_transitivity',
    result: verifyTransitivity(psDom),
  })
  results.push({
    name: 'powerset_domain_antisymmetry',
    result: verifyAntisymmetry(psDom),
  })
  results.push({
    name: 'powerset_domain_bounded_completeness',
    result: verifyBoundedCompleteness(psDom),
  })

  // 7. Hoare powerdomain
  const hoare = hoarePowerdomain(chainDomain3)
  results.push({
    name: 'hoare_powerdomain_nonempty',
    result: hoare.length > 0,
  })

  // 8. Smyth powerdomain
  const smyth = smythPowerdomain(chainDomain3)
  results.push({
    name: 'smyth_powerdomain_nonempty',
    result: smyth.length > 0,
  })

  // 9. Fixed-point computation on chain domain
  const lfp = leastFixedPoint(chainDomain3, (x: string) => {
    if (x === 'bot') return 'mid'
    return x
  }, 10)
  results.push({
    name: 'least_fixed_point_chain',
    result: lfp === 'mid',
  })

  // 10. Fixed-point computation: identity function
  const lfpId = leastFixedPoint(chainDomain3, (x: string) => x, 10)
  results.push({
    name: 'least_fixed_point_identity',
    result: lfpId === 'bot',
  })

  // 11. Supremum computation
  const sup = supremum(chainDomain3, ['bot', 'mid'])
  results.push({
    name: 'supremum_bot_mid_is_mid',
    result: sup === 'mid',
  })

  const sup2 = supremum(chainDomain3, ['bot', 'mid', 'top'])
  results.push({
    name: 'supremum_all_is_top',
    result: sup2 === 'top',
  })

  // 12. Directed set check
  results.push({
    name: 'chain_is_directed',
    result: isDirected(chainDomain3, ['bot', 'mid', 'top']),
  })

  // 13. Supremum for flat domain
  const sup3 = supremum(flatDom, [0, 1])
  results.push({
    name: 'flat_domain_sup_incomparable',
    result: sup3 === null, // 0 and 1 are incomparable (neither <= other)
  })

  const sup4 = supremum(flatDom, [-1, 2])
  results.push({
    name: 'flat_domain_sup_with_bottom',
    result: sup4 === 2, // -1 (bot) <= 2, so sup is 2
  })

  // 14. Powerdomain structure
  results.push({
    name: 'hoare_includes_bottom_closure',
    result: hoare.some(s => s.length === 1 && s[0] === 'bot'),
  })

  results.push({
    name: 'smyth_includes_top_closure',
    result: smyth.some(s => s.length === 1 && s[0] === 'top'),
  })

  return results
}
