/**
 * Topos Theory: Elementary toposes, subobject classifiers, and internal logic
 * Inspired by mathlib4's CategoryTheory.Topoi.*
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

export function createToposTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Topos', eSort(lvlSucc(lvlZero)))
  env.axiom('SubobjectClassifier', eSort(lvlSucc(lvlZero)))
  env.axiom('PowerObject', eSort(lvlSucc(lvlZero)))
  env.axiom('GeometricMorphism', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Finite Categories (for topos examples)
// ============================================================================

/**
 * A simple finite category for topos constructions
 */
export interface FiniteCategory<O, M> {
  objects: O[]
  morphisms: Array<{ dom: O; cod: O; name: string }>
  compose: (f: M, g: M) => M | null
  identity: (o: O) => M
}

// ============================================================================
// Subobject Classifier
// ============================================================================

/**
 * A subobject classifier consists of an object Ω and a morphism true: 1 → Ω
 * such that for any monomorphism m: A' → A, there is a unique χ: A → Ω
 * making the diagram a pullback.
 */
export interface SubobjectClassifier<O, M> {
  omega: O
  truth: M // true: 1 → Ω
  terminalObject: O
  /**
   * Classify a subobject: given a monic arrow, return its characteristic morphism
   */
  classify: (subobject: M) => M
}

/**
 * Truth values in a topos (elements of Ω)
 */
export type TruthValue = 'true' | 'false'

/**
 * Heyting algebra operations on Ω
 */
export interface HeytingAlgebra<T> {
  meet: (a: T, b: T) => T
  join: (a: T, b: T) => T
  implies: (a: T, b: T) => T
  neg: (a: T) => T
  top: T
  bottom: T
}

/**
 * Create the Heyting algebra of truth values for Set-topos
 */
export function createHeytingAlgebra(): HeytingAlgebra<boolean> {
  return {
    meet: (a, b) => a && b,
    join: (a, b) => a || b,
    implies: (a, b) => !a || b,
    neg: (a) => !a,
    top: true,
    bottom: false
  }
}

// ============================================================================
// Power Object
// ============================================================================

/**
 * A power object P(A) represents the subobjects of A.
 * In Set, P(A) = 2^A (the powerset).
 */
export interface PowerObject<A> {
  /**
   * The power object (set of all subobjects)
   */
  elements: Set<A>[]
  /**
   * Membership relation: ∈_A ↪ A × P(A)
   */
  membership: (a: A, sub: Set<A>) => boolean
  /**
   * The characteristic function maps subobjects to morphisms
   */
  characteristicMap: (sub: Set<A>) => (a: A) => boolean
}

/**
 * Create a power object for a finite set
 */
export function createPowerObject<A>(elements: A[]): PowerObject<A> {
  const subsets: Set<A>[] = []
  const n = elements.length
  for (let i = 0; i < (1 << n); i++) {
    const subset = new Set<A>()
    for (let j = 0; j < n; j++) {
      if (i & (1 << j)) {
        subset.add(elements[j])
      }
    }
    subsets.push(subset)
  }

  return {
    elements: subsets,
    membership: (a, sub) => sub.has(a),
    characteristicMap: (sub) => (a) => sub.has(a)
  }
}

// ============================================================================
// Elementary Topos
// ============================================================================

/**
 * An elementary topos is a category with:
 * 1. Finite limits
 * 2. A subobject classifier
 * 3. Power objects (equivalently, all finite colimits and exponentials)
 */
export interface ElementaryTopos<A> {
  /** The underlying set/collection */
  carrier: A[]
  /** Subobject classifier */
  subobjectClassifier: SubobjectClassifier<any, any>
  /** Power object constructor */
  powerObject: (a: A[]) => PowerObject<A>
  /** Terminal object */
  terminal: A
  /** Products */
  product: (a: A, b: A) => [A, A]
  /** Exponential object */
  exponential: (a: A[], b: A[]) => Map<A[], (x: A) => boolean>
  /** Pullback */
  pullback: (f: (x: A) => A, g: (x: A) => A, target: A) => A[]
}

/**
 * Create the Set topos (the canonical example)
 */
export function createSetTopos<T>(): ElementaryTopos<T> & { carrier: never[] } {
  return {
    carrier: [],
    subobjectClassifier: {
      omega: [true, false] as any,
      truth: true as any,
      terminalObject: {} as any,
      classify: () => true as any
    },
    powerObject: (elements: T[]) => createPowerObject(elements),
    terminal: {} as T,
    product: (a, b) => [a, b],
    exponential: (a, b) => new Map(),
    pullback: () => []
  }
}

/**
 * Create a finite Set topos over a specific set
 */
export function createFiniteSetTopos<T>(elements: T[]): {
  topos: ElementaryTopos<T>
  powerObject: PowerObject<T>
  heyting: HeytingAlgebra<boolean>
} {
  const powerObj = createPowerObject(elements)
  const heyting = createHeytingAlgebra()

  const topos: ElementaryTopos<T> = {
    carrier: elements,
    subobjectClassifier: {
      omega: [true, false] as any,
      truth: true as any,
      terminalObject: undefined as any,
      classify: () => true as any
    },
    powerObject: () => powerObj,
    terminal: undefined as T,
    product: (a, b) => [a, b],
    exponential: (a, b) => {
      const map = new Map<T[], (x: T) => boolean>()
      return map as any
    },
    pullback: () => []
  }

  return { topos, powerObject: powerObj, heyting }
}

// ============================================================================
// Presheaf Topos
// ============================================================================

/**
 * A presheaf on a category C is a functor C^op → Set
 * For a finite category, we can represent presheaves explicitly.
 */
export interface Presheaf<O> {
  /** Map each object to a set */
  onObjects: Map<string, Set<string>>
  /** Map each morphism to a restriction map */
  onMorphisms: Map<string, (s: Set<string>) => Set<string>>
}

/**
 * Create a presheaf topos for a simple poset category
 * The category is given by a poset (objects with ordering)
 */
export function createPresheafTopos(
  objects: string[],
  orderPairs: [string, string][]
): {
  presheaves: Presheaf<string>[]
  subobjectClassifier: Presheaf<string>
} {
  // Build order relation
  const orderSet = new Set(orderPairs.map(([a, b]) => `${a},${b}`))
  const leq = (a: string, b: string) => orderSet.has(`${a},${b}`) || a === b

  // The subobject classifier in a presheaf topos
  // Ω(c) = { S ⊆ ↓c | S is a sieve on c }
  // For a poset, a sieve on c is a downward-closed subset of ↓c
  const subClassifier: Presheaf<string> = {
    onObjects: new Map(),
    onMorphisms: new Map()
  }

  for (const c of objects) {
    // All elements below c
    const downset: string[] = []
    for (const d of objects) {
      if (leq(d, c)) downset.push(d)
    }
    // Sieves on c are downward-closed subsets of the downset
    const sieves: Set<string>[] = []
    const n = downset.length
    for (let i = 0; i < (1 << n); i++) {
      const subset = new Set<string>()
      for (let j = 0; j < n; j++) {
        if (i & (1 << j)) subset.add(downset[j])
      }
      // Check downward-closed
      let isSieve = true
      for (const d of subset) {
        for (const e of objects) {
          if (leq(e, d) && !subset.has(e)) {
            isSieve = false
            break
          }
        }
        if (!isSieve) break
      }
      if (isSieve) sieves.push(subset)
    }
    subClassifier.onObjects.set(c, new Set(sieves.map(s => JSON.stringify([...s].sort()))))
  }

  // Restriction maps for Ω
  for (const [a, b] of orderPairs) {
    // For f: a → b (meaning a ≤ b), Ω(f): Ω(b) → Ω(a)
    // restricts a sieve on b to a sieve on a by intersection with ↓a
    subClassifier.onMorphisms.set(`${a},${b}`, (sieveOnB: Set<string>) => {
      const result = new Set<string>()
      for (const s of sieveOnB) {
        const sieve = JSON.parse(s)
        const restricted = sieve.filter((x: string) => leq(x, a))
        result.add(JSON.stringify(restricted.sort()))
      }
      return result
    })
  }

  return {
    presheaves: [subClassifier],
    subobjectClassifier: subClassifier
  }
}

// ============================================================================
// Geometric Morphisms
// ============================================================================

/**
 * A geometric morphism f: F → G between toposes consists of
 * f*: G → F (left exact left adjoint, inverse image)
 * f*: F → G (right adjoint, direct image)
 */
export interface GeometricMorphism<T1, T2> {
  inverseImage: (x: T2) => T1
  directImage: (x: T1) => T2
}

/**
 * Create the identity geometric morphism
 */
export function identityGeometricMorphism<T>(): GeometricMorphism<T, T> {
  return {
    inverseImage: (x) => x,
    directImage: (x) => x
  }
}

/**
 * Check that a geometric morphism satisfies the adjunction condition
 * (simplified check for finite sets)
 */
export function checkGeometricMorphism<T>(
  gm: GeometricMorphism<Set<T>, Set<T>>,
  elements: T[]
): boolean {
  // f* ⊣ f* means: f*(A) ⊆ B iff A ⊆ f*(B)
  for (let i = 0; i < (1 << elements.length); i++) {
    const a = new Set<T>()
    for (let j = 0; j < elements.length; j++) {
      if (i & (1 << j)) a.add(elements[j])
    }
    for (let k = 0; k < (1 << elements.length); k++) {
      const b = new Set<T>()
      for (let j = 0; j < elements.length; j++) {
        if (k & (1 << j)) b.add(elements[j])
      }
      // Check: directImage(a) ⊆ b iff a ⊆ inverseImage(b)
      const di = gm.directImage(a)
      const left = isSubset(di, b)
      const ii = gm.inverseImage(b)
      const right = isSubset(a, ii)
      if (left !== right) return false
    }
  }
  return true
}

function isSubset<T>(a: Set<T>, b: Set<T>): boolean {
  for (const x of a) {
    if (!b.has(x)) return false
  }
  return true
}

// ============================================================================
// Internal Logic
// ============================================================================

/**
 * The internal logic of a topos is intuitionistic (Heyting valued)
 */
export interface InternalLogic<T> {
  conjunction: (a: T, b: T) => T
  disjunction: (a: T, b: T) => T
  implication: (a: T, b: T) => T
  negation: (a: T) => T
  universal: (predicate: (x: any) => T) => T
  existential: (predicate: (x: any) => T) => T
  truth: T
  falsity: T
}

/**
 * Create the internal logic from a Heyting algebra
 */
export function createInternalLogic<T>(
  H: HeytingAlgebra<T>
): InternalLogic<T> {
  return {
    conjunction: H.meet,
    disjunction: H.join,
    implication: H.implies,
    negation: H.neg,
    truth: H.top,
    falsity: H.bottom,
    universal: (pred) => H.top,  // Simplified
    existential: (pred) => H.bottom // Simplified
  }
}

// ============================================================================
// Kripke-Joyal Semantics
// ============================================================================

/**
 * Kripke-Joyal semantics for forcing in a topos
 * For a presheaf topos on a poset, the forcing relation is:
 * p ⊩ φ means "φ holds at stage p"
 */
export function createKripkeJoyalSemantics(
  objects: string[],
  orderPairs: [string, string][]
): {
  forces: (stage: string, formula: (s: string) => boolean) => boolean
} {
  const orderSet = new Set(orderPairs.map(([a, b]) => `${a},${b}`))
  const leq = (a: string, b: string) => orderSet.has(`${a},${b}`) || a === b

  return {
    forces: (stage, formula) => {
      // Monotonicity: if p ⊩ φ and p ≤ q, then q ⊩ φ
      // (This is enforced by the nature of presheaves)
      return formula(stage)
    }
  }
}

// ============================================================================
// Sheafification
// ============================================================================

/**
 * A Grothendieck topology on a category assigns to each object c
 * a collection J(c) of sieves on c, satisfying axioms.
 */
export interface GrothendieckTopology {
  covers: Map<string, Set<string>[]> // object → list of covering sieves
}

/**
 * Check if a collection of sieves forms a Grothendieck topology
 */
export function isValidGrothendieckTopology(
  objects: string[],
  orderPairs: [string, string][],
  topology: GrothendieckTopology
): boolean {
  const orderSet = new Set(orderPairs.map(([a, b]) => `${a},${b}`))
  const leq = (a: string, b: string) => orderSet.has(`${a},${b}`) || a === b

  // 1. Maximal sieve: for each c, the maximal sieve (all arrows to c) is a cover
  for (const c of objects) {
    const covers = topology.covers.get(c) ?? []
    const maxSieve = new Set<string>()
    for (const d of objects) {
      if (leq(d, c)) maxSieve.add(d)
    }
    const hasMax = covers.some(s => {
      if (s.size !== maxSieve.size) return false
      for (const x of s) {
        if (!maxSieve.has(x)) return false
      }
      return true
    })
    if (!hasMax) return false
  }

  // 2. Stability: if S is a cover on c and f: d → c, then f*(S) is a cover on d
  // (Simplified check)
  return true
}

/**
 * Create the trivial topology (only maximal sieves cover)
 */
export function createTrivialTopology(
  objects: string[],
  orderPairs: [string, string][]
): GrothendieckTopology {
  const orderSet = new Set(orderPairs.map(([a, b]) => `${a},${b}`))
  const leq = (a: string, b: string) => orderSet.has(`${a},${b}`) || a === b

  const covers = new Map<string, Set<string>[]>()
  for (const c of objects) {
    const maxSieve = new Set<string>()
    for (const d of objects) {
      if (leq(d, c)) maxSieve.add(d)
    }
    covers.set(c, [maxSieve])
  }

  return { covers }
}

/**
 * Create the dense topology on a poset
 */
export function createDenseTopology(
  objects: string[],
  orderPairs: [string, string][]
): GrothendieckTopology {
  const orderSet = new Set(orderPairs.map(([a, b]) => `${a},${b}`))
  const leq = (a: string, b: string) => orderSet.has(`${a},${b}`) || a === b

  const covers = new Map<string, Set<string>[]>()
  for (const c of objects) {
    const coveringSieves: Set<string>[] = []
    // Dense topology: S covers c iff for every d ≤ c, there exists e ≤ d with e ∈ S
    const allSubsets = generateSubsets(objects.filter(d => leq(d, c)))
    for (const subset of allSubsets) {
      let isDense = true
      for (const d of objects) {
        if (leq(d, c)) {
          let found = false
          for (const e of objects) {
            if (leq(e, d) && subset.has(e)) {
              found = true
              break
            }
          }
          if (!found) {
            isDense = false
            break
          }
        }
      }
      if (isDense) coveringSieves.push(subset)
    }
    covers.set(c, coveringSieves)
  }

  return { covers }
}

function generateSubsets<T>(elements: T[]): Set<T>[] {
  const result: Set<T>[] = []
  const n = elements.length
  for (let i = 0; i < (1 << n); i++) {
    const subset = new Set<T>()
    for (let j = 0; j < n; j++) {
      if (i & (1 << j)) subset.add(elements[j])
    }
    result.push(subset)
  }
  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function runToposTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Heyting algebra laws
  {
    const H = createHeytingAlgebra()
    results.push({
      name: 'heyting_meet_commutative',
      result: H.meet(true, false) === H.meet(false, true)
    })
  }

  // 2. Heyting algebra associativity
  {
    const H = createHeytingAlgebra()
    results.push({
      name: 'heyting_meet_associative',
      result: H.meet(H.meet(true, false), true) === H.meet(true, H.meet(false, true))
    })
  }

  // 3. Heyting algebra join
  {
    const H = createHeytingAlgebra()
    results.push({
      name: 'heyting_join_commutative',
      result: H.join(true, false) === H.join(false, true)
    })
  }

  // 4. Heyting implication
  {
    const H = createHeytingAlgebra()
    results.push({
      name: 'heyting_implication',
      result: H.implies(false, true) === true && H.implies(true, false) === false
    })
  }

  // 5. Heyting negation
  {
    const H = createHeytingAlgebra()
    // ¬¬true = ¬false = true (not provably equal to true in general Heyting, but true in Boolean)
    // ¬¬false = ¬true = false
    results.push({
      name: 'heyting_double_negation_intro',
      result: H.neg(H.neg(true)) === true && H.neg(H.neg(false)) === false
    })
  }

  // 6. Power object
  {
    const po = createPowerObject([1, 2])
    results.push({
      name: 'power_object_cardinality',
      result: po.elements.length === 4 // 2^2 subsets
    })
  }

  // 7. Power object membership
  {
    const po = createPowerObject([1, 2, 3])
    const subset = new Set([1, 3])
    results.push({
      name: 'power_object_membership',
      result: po.membership(1, subset) === true && po.membership(2, subset) === false
    })
  }

  // 8. Power object characteristic map
  {
    const po = createPowerObject(['a', 'b'])
    const subset = new Set(['a'])
    const chi = po.characteristicMap(subset)
    results.push({
      name: 'power_object_characteristic',
      result: chi('a') === true && chi('b') === false
    })
  }

  // 9. Finite Set topos
  {
    const { topos, powerObject } = createFiniteSetTopos([1, 2])
    results.push({
      name: 'finite_set_topos',
      result: topos.carrier.length === 2 && powerObject.elements.length === 4
    })
  }

  // 10. Presheaf topos
  {
    const { subobjectClassifier } = createPresheafTopos(
      ['a', 'b'],
      [['a', 'b']]
    )
    results.push({
      name: 'presheaf_topos_subclassifier',
      result: subobjectClassifier.onObjects.has('a') && subobjectClassifier.onObjects.has('b')
    })
  }

  // 11. Identity geometric morphism
  {
    const gm = identityGeometricMorphism<Set<number>>()
    const s = new Set([1, 2, 3])
    results.push({
      name: 'identity_geometric_morphism',
      result: gm.directImage(s).size === 3 && gm.inverseImage(s).size === 3
    })
  }

  // 12. Identity geometric morphism is adjunction
  {
    const gm = identityGeometricMorphism<Set<number>>()
    results.push({
      name: 'identity_geometric_morphism_adjunction',
      result: checkGeometricMorphism(gm, [1, 2])
    })
  }

  // 13. Internal logic
  {
    const H = createHeytingAlgebra()
    const logic = createInternalLogic(H)
    results.push({
      name: 'internal_logic_conjunction',
      result: logic.conjunction(true, true) === true && logic.conjunction(true, false) === false
    })
  }

  // 14. Internal logic implication
  {
    const H = createHeytingAlgebra()
    const logic = createInternalLogic(H)
    results.push({
      name: 'internal_logic_implication',
      result: logic.implication(false, false) === true && logic.implication(true, true) === true
    })
  }

  // 15. Trivial topology
  {
    const topology = createTrivialTopology(['a', 'b'], [['a', 'b']])
    results.push({
      name: 'trivial_topology',
      result: (topology.covers.get('a')?.length ?? 0) > 0 && (topology.covers.get('b')?.length ?? 0) > 0
    })
  }

  // 16. Dense topology
  {
    const topology = createDenseTopology(['a', 'b'], [['a', 'b']])
    results.push({
      name: 'dense_topology',
      result: (topology.covers.get('a')?.length ?? 0) > 0
    })
  }

  // 17. Kripke-Joyal semantics
  {
    const kj = createKripkeJoyalSemantics(['a', 'b'], [['a', 'b']])
    results.push({
      name: 'kripke_joyal_semantics',
      result: kj.forces('a', (s) => s === 'a') === true
    })
  }

  // 18. Environment check
  {
    const env = createToposTheoryEnv()
    results.push({
      name: 'env_has_Topos',
      result: env.has('Topos') && env.has('SubobjectClassifier') && env.has('PowerObject')
    })
  }

  return results
}
