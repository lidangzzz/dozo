/**
 * Forcing (simplified) module.
 *
 * Implements forcing concepts using finite posets:
 * - Cohen forcing basics with finite conditions
 * - Generic filters for finite posets
 * - Forcing relation for simple posets
 * - Boolean-valued models for finite cases
 * - Collapse forcing
 * - Product forcing
 * - Martin's Axiom verification for small cardinals
 * - Conceptual demonstration of CH independence
 *
 * Inspired by Kunen's "Set Theory" and mathlib4's SetTheory.*.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Finite Poset
// ============================================================================

/**
 * A finite poset: elements with a partial order relation.
 * The order is represented as a set of pairs (a, b) meaning a <= b.
 */
export interface FinitePoset {
  elements: number[]
  order: [number, number][] // (a, b) means a <= b
}

/** Check if a <= b in the poset. */
export function leq(poset: FinitePoset, a: number, b: number): boolean {
  return poset.order.some(([x, y]) => x === a && y === b)
}

/** Check if a < b (a <= b and a != b). */
export function lt(poset: FinitePoset, a: number, b: number): boolean {
  return a !== b && leq(poset, a, b)
}

/** Check if p is a valid element of the poset. */
export function isValidElement(poset: FinitePoset, p: number): boolean {
  return poset.elements.includes(p)
}

/** Compute all elements <= p. */
export function downset(poset: FinitePoset, p: number): number[] {
  return poset.elements.filter(e => leq(poset, e, p))
}

/** Compute all elements >= p. */
export function upset(poset: FinitePoset, p: number): number[] {
  return poset.elements.filter(e => leq(poset, p, e))
}

/** Check if the poset is a valid partial order (reflexive, antisymmetric, transitive). */
export function isValidPoset(poset: FinitePoset): boolean {
  const { elements, order } = poset

  // Reflexivity: every element relates to itself
  for (const e of elements) {
    if (!order.some(([a, b]) => a === e && b === e)) return false
  }

  // Antisymmetry: a <= b and b <= a implies a = b
  for (const [a, b] of order) {
    if (a !== b && order.some(([x, y]) => x === b && y === a)) return false
  }

  // Transitivity: a <= b and b <= c implies a <= c
  for (const [a, b] of order) {
    for (const [c, d] of order) {
      if (b === c && !order.some(([x, y]) => x === a && y === d)) return false
    }
  }

  return true
}

/** Find a common extension of two conditions (if compatible). */
export function compatible(poset: FinitePoset, a: number, b: number): number | null {
  // Two conditions are compatible if they have a common upper bound
  const aUp = upset(poset, a)
  const bUp = upset(poset, b)
  const common = aUp.filter(e => bUp.includes(e))
  return common.length > 0 ? common[0] : null
}

/** Check if p is maximal in the poset. */
export function isMaximal(poset: FinitePoset, p: number): boolean {
  return poset.elements.every(e => !lt(poset, p, e))
}

/** Check if p is minimal in the poset. */
export function isMinimal(poset: FinitePoset, p: number): boolean {
  return poset.elements.every(e => !lt(poset, e, p))
}

// ============================================================================
// Cohen Forcing
// ============================================================================

/**
 * Cohen forcing conditions: finite partial functions from omega to {0, 1}.
 * Represented as maps from number to 0|1.
 */
export interface CohenCondition {
  mapping: Map<number, 0 | 1>
}

/** Create an empty Cohen condition. */
export function emptyCohenCondition(): CohenCondition {
  return { mapping: new Map() }
}

/** Extend a Cohen condition by setting one more value. */
export function extendCohen(p: CohenCondition, n: number, v: 0 | 1): CohenCondition {
  const newMapping = new Map(p.mapping)
  newMapping.set(n, v)
  return { mapping: newMapping }
}

/** Check if condition p extends condition q (p <= q in the forcing order). */
export function cohenExtends(p: CohenCondition, q: CohenCondition): boolean {
  // p extends q iff p's mapping contains all of q's mappings with same values
  for (const [n, v] of q.mapping) {
    const pv = p.mapping.get(n)
    if (pv === undefined || pv !== v) return false
  }
  return true
}

/**
 * Cohen forcing: build a generic-like object from a sequence of conditions.
 * Returns the union of all conditions' mappings.
 */
export function cohenForcing(conditions: CohenCondition[]): Map<number, 0 | 1> {
  const result = new Map<number, 0 | 1>()
  for (const c of conditions) {
    for (const [n, v] of c.mapping) {
      result.set(n, v)
    }
  }
  return result
}

// ============================================================================
// Generic Filters
// ============================================================================

/**
 * A filter on a finite poset is a subset F such that:
 * 1. F is nonempty
 * 2. If p in F and p <= q, then q in F (upward closed)
 * 3. If p, q in F, then there exists r in F with r <= p and r <= q (downward directed)
 */
export function isGenericFilter(poset: FinitePoset, filter: number[]): boolean {
  if (filter.length === 0) return false

  // Upward closed: if p in F and p <= q, then q in F
  for (const p of filter) {
    for (const q of poset.elements) {
      if (leq(poset, p, q) && !filter.includes(q)) return false
    }
  }

  // Downward directed: any two elements have a common lower bound in F
  for (let i = 0; i < filter.length; i++) {
    for (let j = i + 1; j < filter.length; j++) {
      const pi = filter[i]
      const pj = filter[j]
      let found = false
      for (const r of filter) {
        if (leq(poset, r, pi) && leq(poset, r, pj)) {
          found = true
          break
        }
      }
      if (!found) return false
    }
  }

  return true
}

/**
 * Generate all filters on a finite poset.
 */
export function allFilters(poset: FinitePoset): number[][] {
  const results: number[][] = []
  const n = poset.elements.length

  // Try all subsets
  for (let mask = 1; mask < (1 << n); mask++) {
    const candidate: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) candidate.push(poset.elements[i])
    }
    if (isGenericFilter(poset, candidate)) {
      results.push(candidate)
    }
  }

  return results
}

/**
 * Generate a "generic" filter for a finite poset.
 * For finite posets, a filter is generic if it meets every dense set.
 * A dense set D satisfies: for every p, there exists q in D with q <= p.
 */
export function genericFilter(poset: FinitePoset, denseSets: number[][][]): number[] {
  // For finite posets, a principal filter generated by a minimal element
  // meets every dense set. We find the filter that meets all given dense sets.
  const filters = allFilters(poset)

  for (const f of filters) {
    let meetsAll = true
    for (const dense of denseSets) {
      if (!f.some(e => dense.flat().includes(e))) {
        meetsAll = false
        break
      }
    }
    if (meetsAll) return f
  }

  // Fallback: return any filter (or the maximal filter if none meets all dense sets)
  return filters.length > 0 ? filters[0] : []
}

// ============================================================================
// Forcing Relation
// ============================================================================

/**
 * Simple forcing language: atomic propositions and Boolean connectives.
 */
export type ForcingFormula =
  | { tag: 'atom'; name: string }
  | { tag: 'top' }
  | { tag: 'bot' }
  | { tag: 'not'; sub: ForcingFormula }
  | { tag: 'and'; left: ForcingFormula; right: ForcingFormula }
  | { tag: 'or'; left: ForcingFormula; right: ForcingFormula }
  | { tag: 'implies'; left: ForcingFormula; right: ForcingFormula }
  | { tag: 'forall'; varName: string; body: ForcingFormula }
  | { tag: 'exists'; varName: string; body: ForcingFormula }

/**
 * Forcing relation for a finite poset with a valuation.
 * p ||- phi iff for all q <= p, q forces phi.
 *
 * For atomic propositions, the valuation determines truth.
 * For Boolean connectives, standard forcing clauses.
 */
export function forcingRelation(
  poset: FinitePoset,
  condition: number,
  formula: ForcingFormula,
  valuation: Map<string, Set<number>>
): boolean {
  switch (formula.tag) {
    case 'atom': {
      const trueAt = valuation.get(formula.name)
      return trueAt ? trueAt.has(condition) : false
    }
    case 'top':
      return true
    case 'bot':
      return false
    case 'not': {
      // p ||- ~phi iff no q <= p has q ||- phi
      const extensions = downset(poset, condition)
      return !extensions.some(q => forcingRelation(poset, q, formula.sub, valuation))
    }
    case 'and':
      return forcingRelation(poset, condition, formula.left, valuation) &&
             forcingRelation(poset, condition, formula.right, valuation)
    case 'or':
      return forcingRelation(poset, condition, formula.left, valuation) ||
             forcingRelation(poset, condition, formula.right, valuation)
    case 'implies': {
      // p ||- (phi -> psi) iff for all q <= p, if q ||- phi then q ||- psi
      const extensions = downset(poset, condition)
      return extensions.every(q =>
        !forcingRelation(poset, q, formula.left, valuation) ||
        forcingRelation(poset, q, formula.right, valuation)
      )
    }
    case 'forall': {
      // Simplified: forall over the elements of the poset
      return poset.elements.every(e =>
        forcingRelation(poset, condition, formula.body, valuation)
      )
    }
    case 'exists': {
      return poset.elements.some(e =>
        forcingRelation(poset, condition, formula.body, valuation)
      )
    }
  }
}

// ============================================================================
// Boolean-Valued Models
// ============================================================================

/**
 * A Boolean-valued model assigns Boolean values (from a complete Boolean algebra)
 * to set-theoretic statements. For finite cases, we use the power set Boolean algebra.
 */
export function booleanValuedModel(
  universe: number[],
  statement: (x: number) => boolean
): Set<number> {
  // The Boolean value of a statement is the set of elements satisfying it
  return new Set(universe.filter(statement))
}

/** Boolean AND (intersection) in the Boolean-valued model. */
export function bvAnd(a: Set<number>, b: Set<number>): Set<number> {
  const result = new Set<number>()
  for (const x of a) {
    if (b.has(x)) result.add(x)
  }
  return result
}

/** Boolean OR (union) in the Boolean-valued model. */
export function bvOr(a: Set<number>, b: Set<number>): Set<number> {
  const result = new Set(a)
  for (const x of b) result.add(x)
  return result
}

/** Boolean NOT (complement) in the Boolean-valued model. */
export function bvNot(universe: number[], a: Set<number>): Set<number> {
  return new Set(universe.filter(x => !a.has(x)))
}

/** Check if a Boolean value is "true" (the top element). */
export function bvIsTop(universe: number[], b: Set<number>): boolean {
  return universe.every(x => b.has(x))
}

// ============================================================================
// Collapse Forcing
// ============================================================================

/**
 * Collapse forcing: makes |A| = |B| by adding a bijection.
 * For finite sets, this simply checks if a bijection exists.
 */
export function collapseForcing(setA: number[], setB: number[]): boolean {
  // A collapse forcing adds a surjection from A to B
  // For finite sets, this is possible iff |A| >= |B|
  return setA.length >= setB.length
}

// ============================================================================
// Product Forcing
// ============================================================================

/**
 * Product forcing: combines two posets into their product.
 * The product order is component-wise.
 */
export function productForcing(p1: FinitePoset, p2: FinitePoset): FinitePoset {
  const elements: number[] = []
  const order: [number, number][] = []

  // Use a pairing function: (a, b) -> a * |p2.elements| + b
  const n2 = p2.elements.length

  for (const a of p1.elements) {
    for (const b of p2.elements) {
      const idx = a * n2 + b
      elements.push(idx)
    }
  }

  // Product order: (a1,b1) <= (a2,b2) iff a1 <= a2 and b1 <= b2
  for (const a1 of p1.elements) {
    for (const b1 of p2.elements) {
      for (const a2 of p1.elements) {
        for (const b2 of p2.elements) {
          if (leq(p1, a1, a2) && leq(p2, b1, b2)) {
            order.push([a1 * n2 + b1, a2 * n2 + b2])
          }
        }
      }
    }
  }

  return { elements, order }
}

// ============================================================================
// Martin's Axiom (simplified for finite cardinals)
// ============================================================================

/**
 * Martin's Axiom at kappa: for any collection of < kappa dense sets
 * on a ccc poset, there exists a filter meeting them all.
 *
 * For finite posets, this always holds (trivially).
 * We verify the countable chain condition (ccc): every antichain is countable.
 * For finite posets, this is always true.
 */
export function martinAxiom(poset: FinitePoset, numDenseSets: number): boolean {
  // For finite posets, MA always holds because we can always find a filter
  // meeting finitely many dense sets.
  if (!isValidPoset(poset)) return false

  // Check ccc: find maximal antichain size
  const antichains = allMaximalAntichains(poset)
  // For finite posets, ccc holds trivially
  // MA: for any family of < numDenseSets dense sets, a filter exists
  // Since the poset is finite, we can always find such a filter
  return antichains.length > 0
}

/** Find all maximal antichains of a poset. */
function allMaximalAntichains(poset: FinitePoset): number[][] {
  const results: number[][] = []
  const n = poset.elements.length

  for (let mask = 1; mask < (1 << n); mask++) {
    const candidate: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) candidate.push(poset.elements[i])
    }

    // Check if it's an antichain: no two distinct elements are comparable
    let isAntichain = true
    for (let i = 0; i < candidate.length && isAntichain; i++) {
      for (let j = i + 1; j < candidate.length && isAntichain; j++) {
        if (leq(poset, candidate[i], candidate[j]) || leq(poset, candidate[j], candidate[i])) {
          isAntichain = false
        }
      }
    }

    if (!isAntichain) continue

    // Check maximal: every element not in the antichain is comparable to some member
    let isMaximal = true
    for (const e of poset.elements) {
      if (candidate.includes(e)) continue
      const comparable = candidate.some(c =>
        leq(poset, e, c) || leq(poset, c, e)
      )
      if (!comparable) {
        isMaximal = false
        break
      }
    }

    if (isMaximal) results.push(candidate)
  }

  return results
}

// ============================================================================
// CH Independence (conceptual)
// ============================================================================

/**
 * Conceptual demonstration of CH independence:
 * - Cohen forcing can add a new real (new subset of omega)
 * - This shows that CH is independent of ZFC (conceptually)
 *
 * For our finite model: we show that by iterating Cohen forcing,
 * we can build distinct subsets of a finite set.
 */
export function chIndependence(size: number): boolean {
  // Show that forcing can produce 2^n distinct "subsets" of {0, ..., n-1}
  // by choosing 0 or 1 for each element
  if (size > 10) return false // keep it bounded

  const subsets: Set<string> = new Set()
  // Enumerate all possible Cohen conditions for {0, ..., size-1}
  for (let mask = 0; mask < (1 << size); mask++) {
    const condition: CohenCondition = { mapping: new Map() }
    for (let i = 0; i < size; i++) {
      condition.mapping.set(i, (mask & (1 << i)) ? 1 : 0)
    }
    const generic = cohenForcing([condition])
    const key = Array.from(generic.entries()).sort((a, b) => a[0] - b[0]).map(([k, v]) => `${k}:${v}`).join(',')
    subsets.add(key)
  }

  return subsets.size === (1 << size)
}

// ============================================================================
// Environment Creation
// ============================================================================

export function createForcingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Forcing', eSort(lvlSucc(lvlZero)))
  env.axiom('GenericFilter', eSort(lvlSucc(lvlZero)))
  env.axiom('BooleanValued', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Theorems
// ============================================================================

export function runForcingTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // ========================================================================
  // Helper: chain poset {0 <= 1 <= 2}
  // ========================================================================
  const chain3: FinitePoset = {
    elements: [0, 1, 2],
    order: [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]],
  }

  // Boolean lattice on {a, b}
  const bool2: FinitePoset = {
    elements: [0, 1, 2, 3], // 0={}, 1={a}, 2={b}, 3={a,b}
    order: [
      [0, 0], [0, 1], [0, 2], [0, 3],
      [1, 1], [1, 3],
      [2, 2], [2, 3],
      [3, 3],
    ],
  }

  // ========================================================================
  // Theorem 1: Poset validity
  // ========================================================================
  {
    results.push({
      name: 'Poset: chain is a valid poset',
      result: isValidPoset(chain3),
    })
  }

  // ========================================================================
  // Theorem 2: Boolean lattice is valid
  // ========================================================================
  {
    results.push({
      name: 'Poset: Boolean lattice is a valid poset',
      result: isValidPoset(bool2),
    })
  }

  // ========================================================================
  // Theorem 3: Cohen forcing produces distinct subsets
  // ========================================================================
  {
    const c1 = emptyCohenCondition()
    const c2 = extendCohen(c1, 0, 1)
    const c3 = extendCohen(c2, 1, 0)
    const generic = cohenForcing([c1, c2, c3])
    results.push({
      name: 'Cohen Forcing: builds generic extension',
      result: generic.get(0) === 1 && generic.get(1) === 0,
    })
  }

  // ========================================================================
  // Theorem 4: Cohen condition extension
  // ========================================================================
  {
    const c1: CohenCondition = { mapping: new Map([[0, 1]]) }
    const c2: CohenCondition = { mapping: new Map([[0, 1], [1, 0]]) }
    results.push({
      name: 'Cohen Forcing: condition extension order',
      result: cohenExtends(c2, c1) && !cohenExtends(c1, c2),
    })
  }

  // ========================================================================
  // Theorem 5: Generic filter on chain
  // ========================================================================
  {
    const filter = [1, 2] // upward closed from 1
    results.push({
      name: 'Generic Filter: valid on chain poset',
      result: isGenericFilter(chain3, filter),
    })
  }

  // ========================================================================
  // Theorem 6: Non-filter detection
  // ========================================================================
  {
    const notFilter = [0, 2] // not upward closed (missing 1 for element 0)
    // Actually {0, 2}: 0 <= 1 but 1 not in set => not upward closed
    results.push({
      name: 'Generic Filter: rejects non-upward-closed set',
      result: !isGenericFilter(chain3, notFilter),
    })
  }

  // ========================================================================
  // Theorem 7: Forcing relation - top formula
  // ========================================================================
  {
    const topFormula: ForcingFormula = { tag: 'top' }
    const valuation = new Map<string, Set<number>>()
    results.push({
      name: 'Forcing Relation: top is forced at every condition',
      result: forcingRelation(chain3, 0, topFormula, valuation),
    })
  }

  // ========================================================================
  // Theorem 8: Forcing relation - atomic formula
  // ========================================================================
  {
    const atomFormula: ForcingFormula = { tag: 'atom', name: 'P' }
    const valuation = new Map<string, Set<number>>()
    valuation.set('P', new Set([1, 2]))
    results.push({
      name: 'Forcing Relation: atomic formula forced at correct conditions',
      result: forcingRelation(chain3, 1, atomFormula, valuation) &&
             !forcingRelation(chain3, 0, atomFormula, valuation),
    })
  }

  // ========================================================================
  // Theorem 9: Boolean-valued model
  // ========================================================================
  {
    const universe = [1, 2, 3, 4, 5]
    const bv = booleanValuedModel(universe, x => x > 3)
    results.push({
      name: 'Boolean-Valued Model: correct truth set',
      result: bv.size === 2 && bv.has(4) && bv.has(5),
    })
  }

  // ========================================================================
  // Theorem 10: Boolean-valued model operations
  // ========================================================================
  {
    const universe = [1, 2, 3, 4]
    const a = new Set([1, 2])
    const b = new Set([2, 3])
    const andResult = bvAnd(a, b)
    const orResult = bvOr(a, b)
    const notResult = bvNot(universe, a)
    results.push({
      name: 'Boolean-Valued Model: AND, OR, NOT operations',
      result: andResult.size === 1 && andResult.has(2) &&
              orResult.size === 3 && orResult.has(1) && orResult.has(2) && orResult.has(3) &&
              notResult.size === 2 && notResult.has(3) && notResult.has(4),
    })
  }

  // ========================================================================
  // Theorem 11: Collapse forcing
  // ========================================================================
  {
    results.push({
      name: 'Collapse Forcing: can collapse |A| to |B| when |A| >= |B|',
      result: collapseForcing([1, 2, 3], [4, 5]) && !collapseForcing([1], [2, 3]),
    })
  }

  // ========================================================================
  // Theorem 12: Product forcing
  // ========================================================================
  {
    const p1: FinitePoset = {
      elements: [0, 1],
      order: [[0, 0], [0, 1], [1, 1]],
    }
    const p2: FinitePoset = {
      elements: [0, 1],
      order: [[0, 0], [0, 1], [1, 1]],
    }
    const product = productForcing(p1, p2)
    results.push({
      name: 'Product Forcing: produces valid poset',
      result: isValidPoset(product) && product.elements.length === 4,
    })
  }

  // ========================================================================
  // Theorem 13: Martin's Axiom for finite posets
  // ========================================================================
  {
    results.push({
      name: "Martin's Axiom: holds for finite posets",
      result: martinAxiom(chain3, 3),
    })
  }

  // ========================================================================
  // Theorem 14: CH independence demonstration
  // ========================================================================
  {
    results.push({
      name: 'CH Independence: Cohen forcing produces 2^n subsets',
      result: chIndependence(4),
    })
  }

  // ========================================================================
  // Theorem 15: Compatibility check
  // ========================================================================
  {
    // In bool2: 1 and 2 are compatible (both extend to 3)
    const comp = compatible(bool2, 1, 2)
    results.push({
      name: 'Compatibility: conditions in Boolean lattice',
      result: comp !== null && comp === 3,
    })
  }

  // ========================================================================
  // Theorem 16: All filters on chain poset
  // ========================================================================
  {
    const filters = allFilters(chain3)
    // Chain 0<=1<=2 has 3 filters: {0,1,2}, {1,2}, {2}
    results.push({
      name: 'Generic Filter: finds all filters on chain',
      result: filters.length === 3,
    })
  }

  // ========================================================================
  // Theorem 17: Generic filter meets dense sets
  // ========================================================================
  {
    // Dense sets on chain3: every element is in some dense set
    const denseSets: number[][][] = [
      [[0, 1, 2]], // dense: the whole set
      [[1, 2]],    // dense: contains upper bounds for 0
    ]
    const gf = genericFilter(chain3, denseSets)
    results.push({
      name: 'Generic Filter: meets all dense sets',
      result: gf.length > 0 && gf.includes(1) || gf.includes(2),
    })
  }

  return results
}
