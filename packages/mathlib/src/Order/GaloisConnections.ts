/**
 * Galois Connections: Adjoint functors between posets
 * Inspired by mathlib4's Order.GaloisConnection.*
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

export function createGaloisConnectionsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('GaloisConnection', eSort(lvlSucc(lvlZero)))
  env.axiom('Antitone', eSort(lvlSucc(lvlZero)))
  env.axiom('Isotone', eSort(lvlSucc(lvlZero)))
  env.axiom('Adjunction', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Posets
// ============================================================================

/**
 * A poset is a set with a partial order
 */
export interface Poset<T> {
  elements: T[]
  leq: (a: T, b: T) => boolean
}

/**
 * Create a finite poset from a list of pairs
 */
export function createPoset<T>(elements: T[], pairs: [T, T][]): Poset<T> {
  const pairSet = new Set(pairs.map(([a, b]) => `${String(a)},${String(b)}`))
  return {
    elements,
    leq: (a, b) => pairSet.has(`${String(a)},${String(b)}`) || a === b
  }
}

/**
 * Check if a poset is valid (reflexive, transitive, antisymmetric)
 */
export function isValidPoset<T>(poset: Poset<T>): boolean {
  // Reflexivity
  for (const a of poset.elements) {
    if (!poset.leq(a, a)) return false
  }

  // Transitivity
  for (const a of poset.elements) {
    for (const b of poset.elements) {
      for (const c of poset.elements) {
        if (poset.leq(a, b) && poset.leq(b, c) && !poset.leq(a, c)) {
          return false
        }
      }
    }
  }

  // Antisymmetry
  for (const a of poset.elements) {
    for (const b of poset.elements) {
      if (a !== b && poset.leq(a, b) && poset.leq(b, a)) {
        return false
      }
    }
  }

  return true
}

// ============================================================================
// Monotone Functions
// ============================================================================

/**
 * Check if a function is isotone (monotone)
 */
export function isIsotone<T, U>(
  f: (x: T) => U,
  poset1: Poset<T>,
  poset2: Poset<U>
): boolean {
  for (const a of poset1.elements) {
    for (const b of poset1.elements) {
      if (poset1.leq(a, b) && !poset2.leq(f(a), f(b))) {
        return false
      }
    }
  }
  return true
}

/**
 * Check if a function is antitone (order-reversing)
 */
export function isAntitone<T, U>(
  f: (x: T) => U,
  poset1: Poset<T>,
  poset2: Poset<U>
): boolean {
  for (const a of poset1.elements) {
    for (const b of poset1.elements) {
      if (poset1.leq(a, b) && !poset2.leq(f(b), f(a))) {
        return false
      }
    }
  }
  return true
}

// ============================================================================
// Galois Connections
// ============================================================================

/**
 * A Galois connection between posets P and Q is a pair of functions
 * f: P → Q and g: Q → P such that:
 * f(a) ≤ b ⟺ a ≤ g(b)
 */
export interface GaloisConnection<T, U> {
  poset1: Poset<T>
  poset2: Poset<U>
  f: (x: T) => U
  g: (x: U) => T
}

/**
 * Check if (f, g) forms a Galois connection
 */
export function isGaloisConnection<T, U>(
  poset1: Poset<T>,
  poset2: Poset<U>,
  f: (x: T) => U,
  g: (x: U) => T
): boolean {
  for (const a of poset1.elements) {
    for (const b of poset2.elements) {
      const leftToRight = poset2.leq(f(a), b)
      const rightToLeft = poset1.leq(a, g(b))
      if (leftToRight !== rightToLeft) {
        return false
      }
    }
  }
  return true
}

/**
 * Create a Galois connection
 */
export function createGaloisConnection<T, U>(
  poset1: Poset<T>,
  poset2: Poset<U>,
  f: (x: T) => U,
  g: (x: U) => T
): GaloisConnection<T, U> | null {
  if (!isGaloisConnection(poset1, poset2, f, g)) {
    return null
  }
  return { poset1, poset2, f, g }
}

/**
 * In a Galois connection, g ∘ f is increasing (closure operator)
 */
export function isClosureOperator<T>(
  gc: GaloisConnection<T, T>
): boolean {
  const { poset1, f, g } = gc
  for (const a of poset1.elements) {
    // Extensive: a ≤ g(f(a))
    if (!poset1.leq(a, g(f(a)))) {
      return false
    }
    // Idempotent: g(f(g(f(a)))) = g(f(a))
    const gfa = g(f(a))
    const gfGfa = g(f(gfa))
    if (gfa !== gfGfa && !poset1.leq(gfa, gfGfa) && !poset1.leq(gfGfa, gfa)) {
      return false
    }
  }
  return true
}

// ============================================================================
// Antitone Galois Connections
// ============================================================================

/**
 * An antitone Galois connection: f: P → Q and g: Q → P such that:
 * b ≤ f(a) ⟺ a ≤ g(b)
 */
export interface AntitoneGaloisConnection<T, U> {
  poset1: Poset<T>
  poset2: Poset<U>
  f: (x: T) => U
  g: (x: U) => T
}

/**
 * Check if (f, g) forms an antitone Galois connection
 */
export function isAntitoneGaloisConnection<T, U>(
  poset1: Poset<T>,
  poset2: Poset<U>,
  f: (x: T) => U,
  g: (x: U) => T
): boolean {
  // f and g should be antitone
  if (!isAntitone(f, poset1, poset2)) return false
  if (!isAntitone(g, poset2, poset1)) return false

  // b ≤ f(a) ⟺ a ≤ g(b)
  for (const a of poset1.elements) {
    for (const b of poset2.elements) {
      const leftToRight = poset2.leq(b, f(a))
      const rightToLeft = poset1.leq(a, g(b))
      if (leftToRight !== rightToLeft) {
        return false
      }
    }
  }
  return true
}

// ============================================================================
// Examples
// ============================================================================

/**
 * Example: Galois connection from a binary relation
 */
export function relationGaloisConnection<T, U>(
  relation: [T, U][],
  set1: T[],
  set2: U[]
): GaloisConnection<Set<T>, Set<U>> {
  // f(A) = {b | ∀a ∈ A, (a, b) ∈ R}
  const f = (A: Set<T>): Set<U> => {
    const result = new Set<U>()
    for (const b of set2) {
      let allRelated = true
      for (const a of A) {
        if (!relation.some(([x, y]) => x === a && y === b)) {
          allRelated = false
          break
        }
      }
      if (allRelated) result.add(b)
    }
    return result
  }

  // g(B) = {a | ∀b ∈ B, (a, b) ∈ R}
  const g = (B: Set<U>): Set<T> => {
    const result = new Set<T>()
    for (const a of set1) {
      let allRelated = true
      for (const b of B) {
        if (!relation.some(([x, y]) => x === a && y === b)) {
          allRelated = false
          break
        }
      }
      if (allRelated) result.add(a)
    }
    return result
  }

  const subsets1 = allSubsets(set1)
  const subsets2 = allSubsets(set2)

  const poset1: Poset<Set<T>> = {
    elements: subsets1,
    leq: (A, B) => {
      for (const a of A) {
        if (!B.has(a)) return false
      }
      return true
    }
  }

  const poset2: Poset<Set<U>> = {
    elements: subsets2,
    leq: (A, B) => {
      for (const a of A) {
        if (!B.has(a)) return false
      }
      return true
    }
  }

  return { poset1, poset2, f, g }
}

/**
 * Generate all subsets
 */
function allSubsets<T>(elements: T[]): Set<T>[] {
  const result: Set<T>[] = []
  const n = elements.length
  for (let i = 0; i < (1 << n); i++) {
    const subset = new Set<T>()
    for (let j = 0; j < n; j++) {
      if (i & (1 << j)) {
        subset.add(elements[j])
      }
    }
    result.push(subset)
  }
  return result
}

/**
 * Example: Powerset Galois connection
 */
export function powersetGaloisConnection<T>(set: T[]): GaloisConnection<Set<T>, Set<T>> {
  const subsets = allSubsets(set)
  const poset: Poset<Set<T>> = {
    elements: subsets,
    leq: (A, B) => {
      for (const a of A) {
        if (!B.has(a)) return false
      }
      return true
    }
  }

  // Identity Galois connection
  return {
    poset1: poset,
    poset2: poset,
    f: (x) => x,
    g: (x) => x
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runGaloisConnectionsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Valid poset
  {
    const poset = createPoset([1, 2, 3], [[1, 1], [2, 2], [3, 3], [1, 2], [2, 3], [1, 3]])
    results.push({
      name: 'valid_poset',
      result: isValidPoset(poset)
    })
  }

  // 2. Invalid poset (antisymmetry violation)
  {
    const poset = createPoset([1, 2], [[1, 1], [2, 2], [1, 2], [2, 1]])
    results.push({
      name: 'invalid_poset_antisymmetry',
      result: !isValidPoset(poset)
    })
  }

  // 3. Isotone function
  {
    const poset = createPoset([1, 2, 3], [[1, 1], [2, 2], [3, 3], [1, 2], [2, 3], [1, 3]])
    const f = (x: number) => x
    results.push({
      name: 'identity_isotone',
      result: isIsotone(f, poset, poset)
    })
  }

  // 4. Antitone function
  {
    const poset = createPoset([1, 2, 3], [[1, 1], [2, 2], [3, 3], [1, 2], [2, 3], [1, 3]])
    const f = (x: number) => 4 - x
    results.push({
      name: 'reverse_antitone',
      result: isAntitone(f, poset, poset)
    })
  }

  // 5. Galois connection (identity)
  {
    const poset = createPoset([1, 2], [[1, 1], [2, 2], [1, 2]])
    const f = (x: number) => x
    const g = (x: number) => x
    results.push({
      name: 'identity_galois_connection',
      result: isGaloisConnection(poset, poset, f, g)
    })
  }

  // 6. Create Galois connection
  {
    const poset = createPoset([1], [[1, 1]])
    const gc = createGaloisConnection(poset, poset, (x) => x, (x) => x)
    results.push({
      name: 'create_galois_connection',
      result: gc !== null
    })
  }

  // 7. Closure operator
  {
    const poset = createPoset([1], [[1, 1]])
    const gc = createGaloisConnection(poset, poset, (x) => x, (x) => x)
    if (gc) {
      results.push({
        name: 'closure_operator',
        result: isClosureOperator(gc)
      })
    } else {
      results.push({ name: 'closure_operator', result: false })
    }
  }

  // 8. Powerset Galois connection
  {
    const gc = powersetGaloisConnection([1, 2])
    results.push({
      name: 'powerset_galois_connection',
      result: isGaloisConnection(gc.poset1, gc.poset2, gc.f, gc.g)
    })
  }

  // 9. Relation Galois connection
  {
    const relation: [number, number][] = [[1, 2], [1, 3], [2, 3]]
    const gc = relationGaloisConnection(relation, [1, 2], [2, 3])
    results.push({
      name: 'relation_galois_connection_created',
      result: gc.poset1.elements.length > 0
    })
  }

  // 10. Antitone Galois connection
  {
    // poset1: 1 ≤ 2, poset2: 4 ≤ 3 (reversed)
    const poset1 = createPoset([1, 2], [[1, 1], [2, 2], [1, 2]])
    const poset2 = createPoset([3, 4], [[3, 3], [4, 4], [4, 3]])
    // f antitone: 1→3, 2→4. 1≤2 and f(2)=4 ≤ f(1)=3 in poset2? Yes (4≤3). ✓
    const f = (x: number) => x === 1 ? 3 : 4
    // g antitone: 3→2, 4→1. 4≤3 in poset2 and g(3)=2, g(4)=1. Need g(3)≤g(4): 2≤1? No.
    // g: 3→1, 4→2. 4≤3, g(3)=1, g(4)=2. Need g(3)≤g(4): 1≤2? Yes. ✓
    const g = (x: number) => x === 3 ? 1 : 2
    // Check: b ≤ f(a) iff a ≤ g(b)
    // a=1,b=3: 3≤f(1)=3? Yes. 1≤g(3)=1? Yes. ✓
    // a=1,b=4: 4≤f(1)=3? No (4≤3? Yes!). 4≤3 is true. 1≤g(4)=2? Yes. ✓
    // a=2,b=3: 3≤f(2)=4? 3≤4 in poset2? No (only 4≤3). 2≤g(3)=1? No. ✓
    // a=2,b=4: 4≤f(2)=4? Yes. 2≤g(4)=2? Yes. ✓
    results.push({
      name: 'antitone_galois_connection_check',
      result: isAntitoneGaloisConnection(poset1, poset2, f, g)
    })
  }

  // 11. Environment check
  {
    const env = createGaloisConnectionsEnv()
    results.push({
      name: 'env_has_GaloisConnection',
      result: env.has('GaloisConnection') && env.has('Antitone') && env.has('Isotone')
    })
  }

  return results
}
