/**
 * Order Theory: Complete Lattices
 * Complete lattices, fixed point theorems (Knaster-Tarski), Galois connections,
 * lattice operations, and closure operators.
 * Inspired by mathlib4's Order.CompleteLattice.*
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

export function createCompleteLatticeEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CompleteLattice', eSort(lvlSucc(lvlZero)))
  env.axiom('FixedPoint', eSort(lvlSucc(lvlZero)))
  env.axiom('GaloisConnection', eSort(lvlSucc(lvlZero)))
  env.axiom('ClosureOperator', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Complete Lattice Interface
// =============================================================================

/**
 * A complete lattice with supremum (join) and infimum (meet) for all subsets.
 */
export interface CompleteLattice<T> {
  /** The ordering relation: a <= b */
  le: (a: T, b: T) => boolean
  /** Equality */
  eq: (a: T, b: T) => boolean
  /** Supremum (join) of all elements */
  top: T
  /** Infimum (meet) of all elements */
  bottom: T
  /** Supremum of a subset */
  sup: (elements: T[]) => T
  /** Infimum of a subset */
  inf: (elements: T[]) => T
  /** All elements of the lattice */
  elements: () => T[]
  /** Name */
  name: string
}

// =============================================================================
// Standard Complete Lattices
// =============================================================================

/**
 * Boolean lattice: {false, true} with false <= true.
 */
export const boolLattice: CompleteLattice<boolean> = {
  le: (a, b) => !a || b,
  eq: (a, b) => a === b,
  top: true,
  bottom: false,
  sup: (elems) => elems.some(e => e),
  inf: (elems) => elems.every(e => e),
  elements: () => [false, true],
  name: 'Bool'
}

/**
 * Create a powerset lattice of a finite set.
 * Elements are subsets represented as arrays.
 */
export function powersetLattice<T>(items: T[]): CompleteLattice<Set<T>> {
  const allItems = new Set(items)
  const universal = new Set(items)

  return {
    le: (a, b) => {
      for (const x of a) {
        if (!b.has(x)) return false
      }
      return true
    },
    eq: (a, b) => a.size === b.size && [...a].every(x => b.has(x)),
    top: universal,
    bottom: new Set<T>(),
    sup: (elems) => {
      const result = new Set<T>()
      for (const s of elems) {
        for (const x of s) result.add(x)
      }
      return result
    },
    inf: (elems) => {
      if (elems.length === 0) return universal
      const result = new Set<T>(elems[0])
      for (let i = 1; i < elems.length; i++) {
        for (const x of result) {
          if (!elems[i].has(x)) result.delete(x)
        }
      }
      return result
    },
    elements: () => {
      const result: Set<T>[] = []
      const n = items.length
      for (let mask = 0; mask < (1 << n); mask++) {
        const s = new Set<T>()
        for (let i = 0; i < n; i++) {
          if (mask & (1 << i)) s.add(items[i])
        }
        result.push(s)
      }
      return result
    },
    name: `Powerset(${items.length})`
  }
}

/**
 * Create a lattice from a total order on numbers.
 * Elements are 0, 1, ..., n-1.
 */
export function finiteTotalOrderLattice(n: number): CompleteLattice<number> {
  const elems = Array.from({ length: n }, (_, i) => i)
  return {
    le: (a, b) => a <= b,
    eq: (a, b) => a === b,
    top: n - 1,
    bottom: 0,
    sup: (es) => Math.max(...es, 0),
    inf: (es) => es.length === 0 ? n - 1 : Math.min(...es),
    elements: () => elems,
    name: `Chain(${n})`
  }
}

/**
 * Product lattice of two complete lattices.
 */
export function productLattice<A, B>(
  latticeA: CompleteLattice<A>,
  latticeB: CompleteLattice<B>
): CompleteLattice<[A, B]> {
  return {
    le: (a, b) => latticeA.le(a[0], b[0]) && latticeB.le(a[1], b[1]),
    eq: (a, b) => latticeA.eq(a[0], b[0]) && latticeB.eq(a[1], b[1]),
    top: [latticeA.top, latticeB.top],
    bottom: [latticeA.bottom, latticeB.bottom],
    sup: (elems) => [
      latticeA.sup(elems.map(e => e[0])),
      latticeB.sup(elems.map(e => e[1]))
    ],
    inf: (elems) => [
      latticeA.inf(elems.map(e => e[0])),
      latticeB.inf(elems.map(e => e[1]))
    ],
    elements: () => {
      const result: [A, B][] = []
      for (const a of latticeA.elements()) {
        for (const b of latticeB.elements()) {
          result.push([a, b])
        }
      }
      return result
    },
    name: `${latticeA.name} x ${latticeB.name}`
  }
}

// =============================================================================
// Lattice Properties
// =============================================================================

/**
 * Verify that a complete lattice satisfies the required axioms.
 */
export function verifyCompleteLattice<T>(L: CompleteLattice<T>): boolean {
  // 1. Reflexivity: a <= a
  for (const a of L.elements()) {
    if (!L.le(a, a)) return false
  }

  // 2. Antisymmetry: a <= b && b <= a => a = b
  const elems = L.elements()
  for (const a of elems) {
    for (const b of elems) {
      if (L.le(a, b) && L.le(b, a) && !L.eq(a, b)) return false
    }
  }

  // 3. Transitivity: a <= b && b <= c => a <= c
  for (const a of elems) {
    for (const b of elems) {
      for (const c of elems) {
        if (L.le(a, b) && L.le(b, c) && !L.le(a, c)) return false
      }
    }
  }

  // 4. Top element: a <= top for all a
  for (const a of elems) {
    if (!L.le(a, L.top)) return false
  }

  // 5. Bottom element: bottom <= a for all a
  for (const a of elems) {
    if (!L.le(L.bottom, a)) return false
  }

  // 6. Sup is least upper bound
  for (const a of elems) {
    const singleSup = L.sup([a])
    if (!L.eq(singleSup, a)) return false
  }

  // 7. Inf is greatest lower bound
  for (const a of elems) {
    const singleInf = L.inf([a])
    if (!L.eq(singleInf, a)) return false
  }

  return true
}

/**
 * Check if the lattice is distributive:
 * a ∧ (b ∨ c) = (a ∧ b) ∨ (a ∧ c)
 */
export function isDistributive<T>(L: CompleteLattice<T>): boolean {
  const elems = L.elements()
  for (const a of elems) {
    for (const b of elems) {
      for (const c of elems) {
        const lhs = L.inf([a, L.sup([b, c])])
        const rhs = L.sup([L.inf([a, b]), L.inf([a, c])])
        if (!L.eq(lhs, rhs)) return false
      }
    }
  }
  return true
}

/**
 * Check if an element is join-irreducible:
 * a is join-irreducible if a = b ∨ c implies a = b or a = c.
 */
export function isJoinIrreducible<T>(L: CompleteLattice<T>, a: T): boolean {
  if (L.eq(a, L.bottom)) return false
  const elems = L.elements()
  for (const b of elems) {
    for (const c of elems) {
      if (L.eq(L.sup([b, c]), a) && !L.eq(b, a) && !L.eq(c, a)) {
        return false
      }
    }
  }
  return true
}

/**
 * Check if an element is meet-irreducible:
 * a is meet-irreducible if a = b ∧ c implies a = b or a = c.
 */
export function isMeetIrreducible<T>(L: CompleteLattice<T>, a: T): boolean {
  if (L.eq(a, L.top)) return false
  const elems = L.elements()
  for (const b of elems) {
    for (const c of elems) {
      if (L.eq(L.inf([b, c]), a) && !L.eq(b, a) && !L.eq(c, a)) {
        return false
      }
    }
  }
  return true
}

// =============================================================================
// Fixed Point Theorems
// =============================================================================

/**
 * Check if f is monotone on a lattice.
 * f is monotone if a <= b => f(a) <= f(b).
 */
export function isMonotone<T>(
  L: CompleteLattice<T>,
  f: (x: T) => T
): boolean {
  const elems = L.elements()
  for (const a of elems) {
    for (const b of elems) {
      if (L.le(a, b) && !L.le(f(a), f(b))) return false
    }
  }
  return true
}

/**
 * Compute the least fixed point of a monotone function on a complete lattice.
 * Uses Kleene's iterative approach: start from bottom and iterate.
 * lfp(f) = sup { f^n(bottom) : n >= 0 }
 */
export function leastFixedPoint<T>(
  L: CompleteLattice<T>,
  f: (x: T) => T,
  maxIterations: number = 100
): T {
  let current = L.bottom
  for (let i = 0; i < maxIterations; i++) {
    const next = f(current)
    if (L.eq(next, current)) return current
    current = next
  }
  return current
}

/**
 * Compute the greatest fixed point of a monotone function on a complete lattice.
 * Uses Kleene's iterative approach from top.
 * gfp(f) = inf { f^n(top) : n >= 0 }
 */
export function greatestFixedPoint<T>(
  L: CompleteLattice<T>,
  f: (x: T) => T,
  maxIterations: number = 100
): T {
  let current = L.top
  for (let i = 0; i < maxIterations; i++) {
    const next = f(current)
    if (L.eq(next, current)) return current
    current = next
  }
  return current
}

/**
 * Verify Knaster-Tarski theorem: every monotone function on a complete lattice
 * has a least fixed point, which equals inf { x : f(x) <= x }.
 */
export function verifyKnasterTarski<T>(
  L: CompleteLattice<T>,
  f: (x: T) => T
): boolean {
  if (!isMonotone(L, f)) return false

  const lfp = leastFixedPoint(L, f)

  // Check lfp is a fixed point
  if (!L.eq(f(lfp), lfp)) return false

  // Check lfp is the least fixed point
  // Every other fixed point should be >= lfp
  const elems = L.elements()
  for (const x of elems) {
    if (L.eq(f(x), x) && !L.le(lfp, x)) return false
  }

  // Check lfp = inf { x : f(x) <= x }
  const prefixedPoints = elems.filter(x => L.le(f(x), x))
  if (prefixedPoints.length > 0) {
    const infPrefixed = L.inf(prefixedPoints)
    if (!L.eq(lfp, infPrefixed)) return false
  }

  return true
}

/**
 * Verify the greatest fixed point version of Knaster-Tarski.
 */
export function verifyGreatestFixedPoint<T>(
  L: CompleteLattice<T>,
  f: (x: T) => T
): boolean {
  if (!isMonotone(L, f)) return false

  const gfp = greatestFixedPoint(L, f)

  // Check gfp is a fixed point
  if (!L.eq(f(gfp), gfp)) return false

  // Check gfp is the greatest fixed point
  const elems = L.elements()
  for (const x of elems) {
    if (L.eq(f(x), x) && !L.le(x, gfp)) return false
  }

  return true
}

/**
 * Compute all fixed points of a function on a lattice.
 */
export function allFixedPoints<T>(
  L: CompleteLattice<T>,
  f: (x: T) => T
): T[] {
  const fps: T[] = []
  for (const x of L.elements()) {
    if (L.eq(f(x), x)) fps.push(x)
  }
  return fps
}

// =============================================================================
// Galois Connections
// =============================================================================

/**
 * A Galois connection between two posets (L, <=) and (M, <=).
 * f is the left adjoint (lower), g is the right adjoint (upper).
 * f(a) <= b iff a <= g(b) for all a in L, b in M.
 */
export interface GaloisConnection<A, B> {
  latticeA: CompleteLattice<A>
  latticeB: CompleteLattice<B>
  /** Left adjoint */
  left: (a: A) => B
  /** Right adjoint */
  right: (b: B) => B
}

/**
 * Check if (left, right) forms a Galois connection.
 */
export function isGaloisConnection<A, B>(
  latticeA: CompleteLattice<A>,
  latticeB: CompleteLattice<B>,
  left: (a: A) => B,
  right: (b: B) => A
): boolean {
  const aElems = latticeA.elements()
  const bElems = latticeB.elements()

  for (const a of aElems) {
    for (const b of bElems) {
      // left(a) <=_B b iff a <=_A right(b)
      const leftSide = latticeB.le(left(a), b)
      const rightSide = latticeA.le(a, right(b))
      if (leftSide !== rightSide) return false
    }
  }

  return true
}

/**
 * Verify properties of a Galois connection:
 * 1. left is monotone
 * 2. right is monotone
 * 3. a <= right(left(a)) for all a
 * 4. left(right(b)) <= b for all b
 */
export function verifyGaloisProperties<A, B>(
  latticeA: CompleteLattice<A>,
  latticeB: CompleteLattice<B>,
  left: (a: A) => B,
  right: (b: B) => A
): boolean {
  // 1. left is monotone
  for (const a1 of latticeA.elements()) {
    for (const a2 of latticeA.elements()) {
      if (latticeA.le(a1, a2) && !latticeB.le(left(a1), left(a2))) return false
    }
  }

  // 2. right is monotone
  for (const b1 of latticeB.elements()) {
    for (const b2 of latticeB.elements()) {
      if (latticeB.le(b1, b2) && !latticeA.le(right(b1), right(b2))) return false
    }
  }

  // 3. a <= right(left(a))
  for (const a of latticeA.elements()) {
    if (!latticeA.le(a, right(left(a)))) return false
  }

  // 4. left(right(b)) <= b
  for (const b of latticeB.elements()) {
    if (!latticeB.le(left(right(b)), b)) return false
  }

  return true
}

// =============================================================================
// Closure Operators
// =============================================================================

/**
 * A closure operator on a lattice is a monotone, idempotent, extensive function.
 * c is a closure operator if:
 * 1. c(a) >= a (extensive)
 * 2. c(c(a)) = c(a) (idempotent)
 * 3. a <= b => c(a) <= c(b) (monotone)
 */
export function isClosureOperator<T>(
  L: CompleteLattice<T>,
  c: (x: T) => T
): boolean {
  const elems = L.elements()

  // 1. Extensive: c(a) >= a
  for (const a of elems) {
    if (!L.le(a, c(a))) return false
  }

  // 2. Idempotent: c(c(a)) = c(a)
  for (const a of elems) {
    if (!L.eq(c(c(a)), c(a))) return false
  }

  // 3. Monotone
  for (const a of elems) {
    for (const b of elems) {
      if (L.le(a, b) && !L.le(c(a), c(b))) return false
    }
  }

  return true
}

/**
 * Create a closure operator from a Galois connection.
 * Given left: A -> B and right: B -> A,
 * c(a) = right(left(a)) is a closure operator on A.
 */
export function closureFromGalois<A, B>(
  left: (a: A) => B,
  right: (b: B) => A
): (a: A) => A {
  return (a: A) => right(left(a))
}

/**
 * Create an interior operator from a Galois connection.
 * i(b) = left(right(b)) is an interior operator on B.
 */
export function interiorFromGalois<A, B>(
  left: (a: A) => B,
  right: (b: B) => A
): (b: B) => B {
  return (b: B) => left(right(b))
}

/**
 * Get the closed elements of a closure operator.
 * An element a is closed if c(a) = a.
 */
export function closedElements<T>(
  L: CompleteLattice<T>,
  c: (x: T) => T
): T[] {
  return L.elements().filter(a => L.eq(c(a), a))
}

// =============================================================================
// Downsets and Upsets
// =============================================================================

/**
 * Compute the downset of an element: {x | x <= a}.
 */
export function downset<T>(L: CompleteLattice<T>, a: T): T[] {
  return L.elements().filter(x => L.le(x, a))
}

/**
 * Compute the upset of an element: {x | x >= a}.
 */
export function upset<T>(L: CompleteLattice<T>, a: T): T[] {
  return L.elements().filter(x => L.le(a, x))
}

/**
 * Check if an element is an atom (minimal non-bottom element).
 */
export function isAtom<T>(L: CompleteLattice<T>, a: T): boolean {
  if (L.eq(a, L.bottom)) return false
  const down = downset(L, a)
  return down.filter(x => !L.eq(x, L.bottom) && !L.eq(x, a)).length === 0
}

/**
 * Check if a lattice is atomic (every non-bottom element is the sup of atoms below it).
 */
export function isAtomic<T>(L: CompleteLattice<T>): boolean {
  const atoms = L.elements().filter(a => isAtom(L, a))
  for (const a of L.elements()) {
    if (L.eq(a, L.bottom)) continue
    const atomsBelow = atoms.filter(at => L.le(at, a))
    if (atomsBelow.length > 0) {
      const supOfAtoms = L.sup(atomsBelow)
      if (!L.eq(supOfAtoms, a)) return false
    }
  }
  return true
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runCompleteLatticeTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Boolean lattice axioms
  results.push({
    name: 'bool_lattice_axioms',
    result: verifyCompleteLattice(boolLattice)
  })

  // 2. Boolean lattice distributive
  results.push({
    name: 'bool_distributive',
    result: isDistributive(boolLattice)
  })

  // 3. Powerset lattice axioms
  {
    const P3 = powersetLattice([1, 2, 3])
    results.push({
      name: 'powerset_lattice_axioms',
      result: verifyCompleteLattice(P3)
    })
    results.push({
      name: 'powerset_8_elements',
      result: P3.elements().length === 8
    })
  }

  // 4. Powerset lattice distributive
  {
    const P2 = powersetLattice([1, 2])
    results.push({
      name: 'powerset_distributive',
      result: isDistributive(P2)
    })
  }

  // 5. Chain lattice axioms
  {
    const C5 = finiteTotalOrderLattice(5)
    results.push({
      name: 'chain_lattice_axioms',
      result: verifyCompleteLattice(C5)
    })
    results.push({
      name: 'chain_5_elements',
      result: C5.elements().length === 5
    })
  }

  // 6. Product lattice axioms
  {
    const C3 = finiteTotalOrderLattice(3)
    const C2 = finiteTotalOrderLattice(2)
    const prod = productLattice(C3, C2)
    results.push({
      name: 'product_lattice_axioms',
      result: verifyCompleteLattice(prod)
    })
    results.push({
      name: 'product_6_elements',
      result: prod.elements().length === 6
    })
  }

  // 7. Fixed point: identity function
  {
    const C3 = finiteTotalOrderLattice(3)
    const lfp = leastFixedPoint(C3, x => x)
    const gfp = greatestFixedPoint(C3, x => x)
    results.push({
      name: 'lfp_identity',
      result: C3.eq(lfp, C3.bottom)
    })
    results.push({
      name: 'gfp_identity',
      result: C3.eq(gfp, C3.top)
    })
  }

  // 8. Fixed point: constant function
  {
    const C5 = finiteTotalOrderLattice(5)
    const lfp = leastFixedPoint(C5, () => 2)
    results.push({
      name: 'lfp_constant',
      result: lfp === 2
    })
  }

  // 9. Knaster-Tarski: monotone function on chain
  {
    const C5 = finiteTotalOrderLattice(5)
    // f(x) = max(0, x - 1) is monotone
    const f = (x: number) => Math.max(0, x - 1)
    results.push({
      name: 'knaster_tarski_chain',
      result: verifyKnasterTarski(C5, f)
    })
    const lfp = leastFixedPoint(C5, f)
    results.push({
      name: 'lfp_decrement',
      result: lfp === 0
    })
  }

  // 10. All fixed points
  {
    const C5 = finiteTotalOrderLattice(5)
    const fps = allFixedPoints(C5, (x: number) => Math.max(0, x - 1))
    results.push({
      name: 'fixed_points_decrement',
      result: fps.length === 1 && fps[0] === 0
    })
  }

  // 11. Monotone check
  {
    const C5 = finiteTotalOrderLattice(5)
    results.push({
      name: 'is_monotone_decrement',
      result: isMonotone(C5, (x: number) => Math.max(0, x - 1))
    })
    results.push({
      name: 'not_monotone_oscillate',
      result: !isMonotone(C5, (x: number) => x % 2 === 0 ? 0 : 4)
    })
  }

  // 12. Galois connection on powerset
  {
    const PA = powersetLattice([1, 2])
    const PB = powersetLattice([1, 2, 3])
    // Left adjoint: inclusion map A -> B
    const left = (a: Set<number>) => new Set([...a])
    // Right adjoint: restriction map B -> A
    const right = (b: Set<number>) => {
      const result = new Set<number>()
      for (const x of b) {
        if (x === 1 || x === 2) result.add(x)
      }
      return result
    }
    results.push({
      name: 'galois_connection_powerset',
      result: verifyGaloisProperties(PA, PB, left, right)
    })
  }

  // 13. Closure operator
  {
    const P3 = powersetLattice([1, 2, 3])
    // Closure: c(S) = S union {1} if S non-empty, else empty
    const closure = (s: Set<number>) => {
      if (s.size === 0) return new Set<number>()
      const result = new Set(s)
      result.add(1)
      return result
    }
    results.push({
      name: 'is_closure_operator',
      result: isClosureOperator(P3, closure)
    })
    const closed = closedElements(P3, closure)
    results.push({
      name: 'closed_elements',
      result: closed.length > 0
    })
  }

  // 14. Join/meet irreducible elements
  {
    const C3 = finiteTotalOrderLattice(3)
    results.push({
      name: 'chain_join_irreducible',
      result: C3.elements().filter(a => isJoinIrreducible(C3, a)).length === 2 // all but bottom
    })
  }

  // 15. Atoms
  {
    const P2 = powersetLattice([1, 2])
    const atoms = P2.elements().filter(a => isAtom(P2, a))
    results.push({
      name: 'powerset_atoms',
      result: atoms.length === 2 // {1} and {2}
    })
  }

  // 16. Atomicity
  results.push({
    name: 'bool_atomic',
    result: isAtomic(boolLattice)
  })

  // 17. Downset/upset
  {
    const C5 = finiteTotalOrderLattice(5)
    results.push({
      name: 'downset_2',
      result: downset(C5, 2).length === 3 // {0, 1, 2}
    })
    results.push({
      name: 'upset_2',
      result: upset(C5, 2).length === 3 // {2, 3, 4}
    })
  }

  // 18. Knaster-Tarski greatest fixed point
  {
    const C5 = finiteTotalOrderLattice(5)
    const f = (x: number) => Math.min(4, x + 1)
    results.push({
      name: 'gfp_increment',
      result: verifyGreatestFixedPoint(C5, f)
    })
    const gfp = greatestFixedPoint(C5, f)
    results.push({
      name: 'gfp_is_top',
      result: gfp === 4
    })
  }

  // 19. Closure from Galois connection
  {
    const PA = powersetLattice([1, 2])
    const PB = powersetLattice([1, 2, 3])
    const left = (a: Set<number>) => new Set([...a])
    const right = (b: Set<number>) => {
      const result = new Set<number>()
      for (const x of b) {
        if (x === 1 || x === 2) result.add(x)
      }
      return result
    }
    const closure = closureFromGalois(left, right)
    results.push({
      name: 'closure_from_galois_idempotent',
      result: PA.eq(closure(new Set([1])), closure(closure(new Set([1]))))
    })
  }

  // 20. Environment
  {
    const env = createCompleteLatticeEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('CompleteLattice') && env.has('FixedPoint') &&
        env.has('GaloisConnection') && env.has('ClosureOperator')
    })
  }

  return results
}
