/**
 * Boolean Algebra: atoms, ultrafilters, Stone duality basics,
 * free Boolean algebras, Boolean ring representation, completeness.
 * Inspired by mathlib4's Order.BooleanAlgebra.*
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

export function createBooleanAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('BooleanAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('Atom', eSort(lvlSucc(lvlZero)))
  env.axiom('Ultrafilter', eSort(lvlSucc(lvlZero)))
  env.axiom('StoneSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('BooleanRing', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Boolean Algebra Structure
// ============================================================================

export interface BooleanAlgebra<T> {
  /** Meet (AND) */
  meet: (a: T, b: T) => T
  /** Join (OR) */
  join: (a: T, b: T) => T
  /** Complement (NOT) */
  complement: (a: T) => T
  /** Top element (1) */
  top: T
  /** Bottom element (0) */
  bottom: T
  /** Partial order */
  leq: (a: T, b: T) => boolean
  /** Equality */
  eq: (a: T, b: T) => boolean
  /** All elements (for finite algebras) */
  elements: T[]
}

// ============================================================================
// Boolean Algebra Laws
// ============================================================================

/** Verify all Boolean algebra axioms */
export function verifyBooleanAlgebraLaws<T>(ba: BooleanAlgebra<T>): boolean {
  const samples = ba.elements

  // Commutativity of meet and join
  for (const a of samples) {
    for (const b of samples) {
      if (!ba.eq(ba.meet(a, b), ba.meet(b, a))) return false
      if (!ba.eq(ba.join(a, b), ba.join(b, a))) return false
    }
  }

  // Associativity of meet and join
  for (const a of samples) {
    for (const b of samples) {
      for (const c of samples) {
        if (!ba.eq(ba.meet(ba.meet(a, b), c), ba.meet(a, ba.meet(b, c)))) return false
        if (!ba.eq(ba.join(ba.join(a, b), c), ba.join(a, ba.join(b, c)))) return false
      }
    }
  }

  // Distributivity
  for (const a of samples) {
    for (const b of samples) {
      for (const c of samples) {
        if (!ba.eq(ba.meet(a, ba.join(b, c)), ba.join(ba.meet(a, b), ba.meet(a, c)))) return false
        if (!ba.eq(ba.join(a, ba.meet(b, c)), ba.meet(ba.join(a, b), ba.join(a, c)))) return false
      }
    }
  }

  // Identity laws
  for (const a of samples) {
    if (!ba.eq(ba.meet(a, ba.top), a)) return false
    if (!ba.eq(ba.join(a, ba.bottom), a)) return false
  }

  // Complement laws
  for (const a of samples) {
    if (!ba.eq(ba.meet(a, ba.complement(a)), ba.bottom)) return false
    if (!ba.eq(ba.join(a, ba.complement(a)), ba.top)) return false
  }

  // Idempotency
  for (const a of samples) {
    if (!ba.eq(ba.meet(a, a), a)) return false
    if (!ba.eq(ba.join(a, a), a)) return false
  }

  // Absorption
  for (const a of samples) {
    for (const b of samples) {
      if (!ba.eq(ba.meet(a, ba.join(a, b)), a)) return false
      if (!ba.eq(ba.join(a, ba.meet(a, b)), a)) return false
    }
  }

  return true
}

// ============================================================================
// Atoms
// ============================================================================

/**
 * An atom in a Boolean algebra is a minimal non-zero element.
 * a is an atom iff a != bottom and for all b <= a, either b = bottom or b = a.
 */
export function isAtom<T>(ba: BooleanAlgebra<T>, a: T): boolean {
  if (ba.eq(a, ba.bottom)) return false
  for (const b of ba.elements) {
    if (ba.leq(b, a) && !ba.eq(b, ba.bottom) && !ba.eq(b, a)) {
      return false
    }
  }
  return true
}

/** Get all atoms of a Boolean algebra */
export function atoms<T>(ba: BooleanAlgebra<T>): T[] {
  return ba.elements.filter(a => isAtom(ba, a))
}

/** In an atomic Boolean algebra, every non-zero element is above an atom */
export function isAtomic<T>(ba: BooleanAlgebra<T>): boolean {
  for (const a of ba.elements) {
    if (ba.eq(a, ba.bottom)) continue
    const hasAtomBelow = atoms(ba).some(atom => ba.leq(atom, a))
    if (!hasAtomBelow) return false
  }
  return true
}

/**
 * In a finite Boolean algebra, every element is the join of the atoms below it.
 * This is the atomic representation theorem.
 */
export function verifyAtomicRepresentation<T>(ba: BooleanAlgebra<T>): boolean {
  for (const a of ba.elements) {
    const atomsBelow = atoms(ba).filter(atom => ba.leq(atom, a))
    if (atomsBelow.length === 0) {
      // Must be bottom
      if (!ba.eq(a, ba.bottom)) return false
    } else {
      // Join of atoms below should equal a
      let joinOfAtoms = atomsBelow[0]
      for (let i = 1; i < atomsBelow.length; i++) {
        joinOfAtoms = ba.join(joinOfAtoms, atomsBelow[i])
      }
      if (!ba.eq(joinOfAtoms, a)) return false
    }
  }
  return true
}

// ============================================================================
// Ultrafilters
// ============================================================================

/**
 * A filter F in a Boolean algebra is a non-empty set such that:
 * 1. top in F
 * 2. If a, b in F then meet(a, b) in F
 * 3. If a in F and a <= b then b in F
 *
 * An ultrafilter is a maximal proper filter.
 */

/** Check if a set of elements is a filter */
export function isFilter<T>(ba: BooleanAlgebra<T>, filter: T[]): boolean {
  if (filter.length === 0) return false
  const filterSet = new Set(filter.map(f => JSON.stringify(f)))

  // Must contain top
  if (!filterSet.has(JSON.stringify(ba.top))) return false

  // Must not contain bottom (proper filter)
  if (filterSet.has(JSON.stringify(ba.bottom))) return false

  // Closed under meet
  for (const a of filter) {
    for (const b of filter) {
      const meet = ba.meet(a, b)
      if (!filterSet.has(JSON.stringify(meet))) return false
    }
  }

  // Upward closed
  for (const a of filter) {
    for (const b of ba.elements) {
      if (ba.leq(a, b) && !filterSet.has(JSON.stringify(b))) return false
    }
  }

  return true
}

/** Check if a filter is an ultrafilter: for every a, either a or complement(a) is in the filter */
export function isUltrafilter<T>(ba: BooleanAlgebra<T>, filter: T[]): boolean {
  if (!isFilter(ba, filter)) return false
  const filterSet = new Set(filter.map(f => JSON.stringify(f)))

  // Ultrafilter condition: for every a, exactly one of a, complement(a) is in the filter
  for (const a of ba.elements) {
    const aInFilter = filterSet.has(JSON.stringify(a))
    const compAInFilter = filterSet.has(JSON.stringify(ba.complement(a)))
    // Exactly one must be in the filter
    if (aInFilter === compAInFilter) return false
  }

  return true
}

/** Find all ultrafilters of a finite Boolean algebra */
export function ultrafilters<T>(ba: BooleanAlgebra<T>): T[][] {
  const result: T[][] = []
  const subsets = generateNonEmptySubsets(ba.elements)

  for (const subset of subsets) {
    if (isUltrafilter(ba, subset)) {
      result.push(subset)
    }
  }
  return result
}

// ============================================================================
// Stone Duality Basics
// ============================================================================

/**
 * Stone duality: the category of Boolean algebras is dual to the category of
 * Stone spaces (compact, Hausdorff, totally disconnected topological spaces).
 *
 * For a finite Boolean algebra B:
 * - The Stone space is the set of ultrafilters with the discrete topology
 * - Points of the Stone space correspond to ultrafilters
 * - Clopen sets correspond to elements of B
 *
 * Key theorem: |ultrafilters(B)| = 2^n where n = number of atoms,
 * and B is isomorphic to the powerset Boolean algebra on the set of atoms.
 */

/** Compute the Stone space of a finite Boolean algebra (its set of ultrafilters) */
export function stoneSpace<T>(ba: BooleanAlgebra<T>): T[][] {
  return ultrafilters(ba)
}

/** Verify Stone duality: for a finite Boolean algebra with n atoms,
 * there are exactly n ultrafilters (one per atom, the principal filter at that atom).
 * The Stone space has n points, and the BA is isomorphic to the powerset on n points.
 */
export function verifyStoneDuality<T>(ba: BooleanAlgebra<T>): boolean {
  const numAtoms = atoms(ba).length
  const numUltrafilters = ultrafilters(ba).length
  return numUltrafilters === numAtoms
}

/** Map an element to the set of ultrafilters containing it (clopen set) */
export function stoneMap<T>(ba: BooleanAlgebra<T>, a: T): T[][] {
  const ufs = ultrafilters(ba)
  return ufs.filter(uf => uf.some(x => ba.eq(x, a)))
}

// ============================================================================
// Free Boolean Algebras
// ============================================================================

/**
 * The free Boolean algebra on n generators has 2^(2^n) elements.
 * For n generators, the elements are all Boolean functions from {0,1}^n to {0,1}.
 */

/** A Boolean function on n variables */
export type BoolFn = (inputs: boolean[]) => boolean

/** Create the free Boolean algebra on n generators */
export function freeBooleanAlgebra(n: number): BooleanAlgebra<BoolFn> {
  // All 2^(2^n) Boolean functions on n variables
  const elements: BoolFn[] = []
  const numFunctions = Math.pow(2, Math.pow(2, n))

  for (let mask = 0; mask < numFunctions; mask++) {
    const truthTable = mask
    elements.push((inputs: boolean[]): boolean => {
      let index = 0
      for (let i = 0; i < inputs.length; i++) {
        if (inputs[i]) index |= (1 << i)
      }
      return (truthTable & (1 << index)) !== 0
    })
  }

  return {
    meet: (a: BoolFn, b: BoolFn): BoolFn => (inputs: boolean[]) => a(inputs) && b(inputs),
    join: (a: BoolFn, b: BoolFn): BoolFn => (inputs: boolean[]) => a(inputs) || b(inputs),
    complement: (a: BoolFn): BoolFn => (inputs: boolean[]) => !a(inputs),
    top: (_inputs: boolean[]) => true,
    bottom: (_inputs: boolean[]) => false,
    leq: (a: BoolFn, b: BoolFn): boolean => {
      // a <= b iff meet(a, complement(b)) = bottom
      // Test all inputs
      for (let mask = 0; mask < Math.pow(2, n); mask++) {
        const inputs: boolean[] = []
        for (let i = 0; i < n; i++) inputs.push((mask & (1 << i)) !== 0)
        if (a(inputs) && !b(inputs)) return false
      }
      return true
    },
    eq: (a: BoolFn, b: BoolFn): boolean => {
      for (let mask = 0; mask < Math.pow(2, n); mask++) {
        const inputs: boolean[] = []
        for (let i = 0; i < n; i++) inputs.push((mask & (1 << i)) !== 0)
        if (a(inputs) !== b(inputs)) return false
      }
      return true
    },
    elements,
  }
}

/** Verify that the free Boolean algebra on n generators has 2^(2^n) elements */
export function verifyFreeBASize(n: number): boolean {
  const ba = freeBooleanAlgebra(n)
  const expected = Math.pow(2, Math.pow(2, n))
  return ba.elements.length === expected
}

// ============================================================================
// Boolean Ring Representation
// ============================================================================

/**
 * Every Boolean algebra can be given a ring structure where:
 * - Addition is symmetric difference: a + b = (a AND NOT b) OR (NOT a AND b)
 * - Multiplication is meet: a * b = a AND b
 *
 * This gives a Boolean ring (ring where x^2 = x for all x).
 */

export interface BooleanRing<T> {
  add: (a: T, b: T) => T  // symmetric difference
  mul: (a: T, b: T) => T  // meet
  zero: T
  one: T
  neg: (a: T) => T        // in a Boolean ring, -a = a
}

/** Convert a Boolean algebra to a Boolean ring */
export function toBooleanRing<T>(ba: BooleanAlgebra<T>): BooleanRing<T> {
  return {
    add: (a: T, b: T) => ba.join(
      ba.meet(a, ba.complement(b)),
      ba.meet(ba.complement(a), b)
    ),
    mul: (a: T, b: T) => ba.meet(a, b),
    zero: ba.bottom,
    one: ba.top,
    neg: (a: T) => a, // in a Boolean ring, a + a = 0, so -a = a
  }
}

/** Verify Boolean ring axioms */
export function verifyBooleanRingLaws<T>(ba: BooleanAlgebra<T>): boolean {
  const ring = toBooleanRing(ba)
  const samples = ba.elements

  // Idempotency: a * a = a (characteristic of Boolean rings)
  for (const a of samples) {
    if (!ba.eq(ring.mul(a, a), a)) return false
  }

  // a + a = 0 (characteristic 2)
  for (const a of samples) {
    if (!ba.eq(ring.add(a, a), ring.zero)) return false
  }

  // Commutativity of addition
  for (const a of samples) {
    for (const b of samples) {
      if (!ba.eq(ring.add(a, b), ring.add(b, a))) return false
    }
  }

  // Associativity of addition
  for (const a of samples) {
    for (const b of samples) {
      for (const c of samples) {
        if (!ba.eq(ring.add(ring.add(a, b), c), ring.add(a, ring.add(b, c)))) return false
      }
    }
  }

  // Distributivity: a * (b + c) = a*b + a*c
  for (const a of samples) {
    for (const b of samples) {
      for (const c of samples) {
        if (!ba.eq(
          ring.mul(a, ring.add(b, c)),
          ring.add(ring.mul(a, b), ring.mul(a, c))
        )) return false
      }
    }
  }

  return true
}

// ============================================================================
// Completeness
// ============================================================================

/**
 * A complete Boolean algebra has arbitrary meets and joins.
 * For finite Boolean algebras, this is always satisfied.
 */

/** Compute arbitrary meet (infimum) over a set */
export function arbitraryMeet<T>(ba: BooleanAlgebra<T>, set: T[]): T {
  if (set.length === 0) return ba.top
  let result = set[0]
  for (let i = 1; i < set.length; i++) {
    result = ba.meet(result, set[i])
  }
  return result
}

/** Compute arbitrary join (supremum) over a set */
export function arbitraryJoin<T>(ba: BooleanAlgebra<T>, set: T[]): T {
  if (set.length === 0) return ba.bottom
  let result = set[0]
  for (let i = 1; i < set.length; i++) {
    result = ba.join(result, set[i])
  }
  return result
}

/** Verify infinite distributive law (finite case):
 * a AND (join of S) = join of {a AND s | s in S}
 */
export function verifyInfiniteDistributive<T>(ba: BooleanAlgebra<T>): boolean {
  for (const a of ba.elements) {
    const subsets = generateNonEmptySubsets(ba.elements)
    for (const S of subsets) {
      const lhs = ba.meet(a, arbitraryJoin(ba, S))
      const meets = S.map(s => ba.meet(a, s))
      const rhs = arbitraryJoin(ba, meets)
      if (!ba.eq(lhs, rhs)) return false
    }
  }
  return true
}

// ============================================================================
// Concrete Boolean Algebras
// ============================================================================

/** The 2-element Boolean algebra {false, true} */
export const bool2: BooleanAlgebra<boolean> = {
  meet: (a, b) => a && b,
  join: (a, b) => a || b,
  complement: (a) => !a,
  top: true,
  bottom: false,
  leq: (a, b) => !a || b,
  eq: (a, b) => a === b,
  elements: [false, true],
}

/** The powerset Boolean algebra on {0, ..., n-1} */
export function powersetBA(n: number): BooleanAlgebra<number[]> {
  const elements: number[][] = []
  for (let mask = 0; mask < (1 << n); mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(i)
    }
    elements.push(subset)
  }

  return {
    meet: (a, b) => a.filter(x => b.includes(x)),
    join: (a, b) => [...new Set([...a, ...b])].sort((x, y) => x - y),
    complement: (a) => Array.from({ length: n }, (_, i) => i).filter(x => !a.includes(x)),
    top: Array.from({ length: n }, (_, i) => i),
    bottom: [],
    leq: (a, b) => a.every(x => b.includes(x)),
    eq: (a, b) => a.length === b.length && a.every(x => b.includes(x)),
    elements,
  }
}

// ============================================================================
// Helper Functions
// ============================================================================

function generateNonEmptySubsets<T>(arr: T[]): T[][] {
  const result: T[][] = []
  for (let mask = 1; mask < (1 << arr.length); mask++) {
    const subset: T[] = []
    for (let i = 0; i < arr.length; i++) {
      if (mask & (1 << i)) subset.push(arr[i])
    }
    result.push(subset)
  }
  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function runBooleanAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 2-element Boolean algebra
  results.push({
    name: 'bool2_boolean_algebra_laws',
    result: verifyBooleanAlgebraLaws(bool2),
  })
  results.push({
    name: 'bool2_atoms',
    result: atoms(bool2).length === 1 && atoms(bool2)[0] === true,
  })
  results.push({
    name: 'bool2_is_atomic',
    result: isAtomic(bool2),
  })
  results.push({
    name: 'bool2_atomic_representation',
    result: verifyAtomicRepresentation(bool2),
  })
  results.push({
    name: 'bool2_ultrafilters',
    result: ultrafilters(bool2).length === 1,
  })
  results.push({
    name: 'bool2_stone_duality',
    result: verifyStoneDuality(bool2),
  })
  results.push({
    name: 'bool2_boolean_ring_laws',
    result: verifyBooleanRingLaws(bool2),
  })
  results.push({
    name: 'bool2_infinite_distributive',
    result: verifyInfiniteDistributive(bool2),
  })

  // Powerset Boolean algebra on 2 elements
  const ps2 = powersetBA(2)
  results.push({
    name: 'powerset2_boolean_algebra_laws',
    result: verifyBooleanAlgebraLaws(ps2),
  })
  results.push({
    name: 'powerset2_atoms',
    result: atoms(ps2).length === 2,
  })
  results.push({
    name: 'powerset2_atomic_representation',
    result: verifyAtomicRepresentation(ps2),
  })
  results.push({
    name: 'powerset2_stone_duality',
    result: verifyStoneDuality(ps2),
  })
  results.push({
    name: 'powerset2_boolean_ring_laws',
    result: verifyBooleanRingLaws(ps2),
  })

  // Free Boolean algebra
  results.push({
    name: 'free_ba_0_size',
    result: verifyFreeBASize(0),
  })
  results.push({
    name: 'free_ba_1_size',
    result: verifyFreeBASize(1),
  })
  results.push({
    name: 'free_ba_2_size',
    result: verifyFreeBASize(2),
  })

  // Free BA on 1 generator has 4 elements, verify laws
  const freeBA1 = freeBooleanAlgebra(1)
  results.push({
    name: 'free_ba_1_laws',
    result: verifyBooleanAlgebraLaws(freeBA1),
  })

  // Powerset BA on 3 elements
  const ps3 = powersetBA(3)
  results.push({
    name: 'powerset3_laws',
    result: verifyBooleanAlgebraLaws(ps3),
  })
  results.push({
    name: 'powerset3_atoms',
    result: atoms(ps3).length === 3,
  })

  return results
}
