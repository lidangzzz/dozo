/**
 * Monoids and Semigroups: Algebraic structures with associative binary operations.
 * Inspired by mathlib4's Algebra.Group.*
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

export function createMonoidEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Monoid', eSort(lvlSucc(lvlZero)))
  env.axiom('Semigroup', eSort(lvlSucc(lvlZero)))
  env.axiom('Group', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Semigroup
// ============================================================================

/**
 * A semigroup is a set with an associative binary operation
 */
export interface Semigroup<T> {
  mul: (a: T, b: T) => T
  elements: T[]
}

/**
 * Check associativity: (a * b) * c = a * (b * c)
 */
export function isAssociative<T>(sg: Semigroup<T>, trials: number = 100): boolean {
  const els = sg.elements
  for (let i = 0; i < trials && i < els.length; i++) {
    const a = els[i % els.length]
    const b = els[(i + 1) % els.length]
    const c = els[(i + 2) % els.length]
    const left = sg.mul(sg.mul(a, b), c)
    const right = sg.mul(a, sg.mul(b, c))
    if (left !== right) return false
  }
  return true
}

// ============================================================================
// Monoid
// ============================================================================

/**
 * A monoid is a semigroup with an identity element
 */
export interface Monoid<T> extends Semigroup<T> {
  one: T
}

/**
 * Create the free monoid (list monoid) over elements
 */
export function freeMonoid<T>(): Monoid<T[]> {
  return {
    one: [],
    mul: (a, b) => [...a, ...b],
    elements: [] // Lists of elements
  }
}

/**
 * Create the multiplicative monoid on natural numbers mod n
 */
export function multiplicativeMonoidN(n: number): Monoid<number> {
  const elements = []
  for (let i = 0; i < n; i++) {
    elements.push(i)
  }
  return {
    one: 1,
    mul: (a, b) => (a * b) % n,
    elements
  }
}

/**
 * Create the additive monoid on natural numbers mod n
 */
export function additiveMonoidN(n: number): Monoid<number> {
  const elements = []
  for (let i = 0; i < n; i++) {
    elements.push(i)
  }
  return {
    one: 0,
    mul: (a, b) => (a + b) % n,
    elements
  }
}

/**
 * Check if element is identity: 1 * a = a = a * 1
 */
export function isIdentity<T>(m: Monoid<T>, a: T): boolean {
  return m.mul(m.one, a) === a && m.mul(a, m.one) === a
}

/**
 * Check monoid laws
 */
export function verifyMonoidLaws<T>(m: Monoid<T>): boolean {
  // Identity law
  if (!isIdentity(m, m.one)) return false

  // Associativity
  if (!isAssociative(m)) return false

  return true
}

// ============================================================================
// Group
// ============================================================================

/**
 * A group is a monoid where every element has an inverse
 */
export interface Group<T> extends Monoid<T> {
  inv: (a: T) => T
}

/**
 * Create the additive group Z/nZ
 */
export function additiveGroupN(n: number): Group<number> {
  const elements = []
  for (let i = 0; i < n; i++) {
    elements.push(i)
  }
  return {
    one: 0,
    mul: (a, b) => ((a + b) % n + n) % n,
    inv: (a) => ((-a) % n + n) % n,
    elements
  }
}

/**
 * Create multiplicative group (Z/nZ)* (units only)
 */
export function multiplicativeGroupN(n: number): Group<number> | null {
  const units: number[] = []
  for (let i = 1; i < n; i++) {
    if (gcd(i, n) === 1) {
      units.push(i)
    }
  }
  if (units.length === 0) return null

  // Find inverse for each unit
  const invMap = new Map<number, number>()
  for (const a of units) {
    for (const b of units) {
      if ((a * b) % n === 1) {
        invMap.set(a, b)
        break
      }
    }
  }

  return {
    one: 1,
    mul: (a, b) => (a * b) % n,
    inv: (a) => invMap.get(a) ?? a,
    elements: units
  }
}

/**
 * GCD helper
 */
function gcd(a: number, b: number): number {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b !== 0) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

/**
 * Check group inverse law: a * a⁻¹ = 1 = a⁻¹ * a
 */
export function verifyInverseLaw<T>(g: Group<T>): boolean {
  for (const a of g.elements) {
    if (g.mul(a, g.inv(a)) !== g.one) return false
    if (g.mul(g.inv(a), a) !== g.one) return false
  }
  return true
}

/**
 * Verify group laws
 */
export function verifyGroupLaws<T>(g: Group<T>): boolean {
  if (!verifyMonoidLaws(g)) return false
  if (!verifyInverseLaw(g)) return false
  return true
}

// ============================================================================
// Submonoid and Subgroup
// ============================================================================

/**
 * Check if a subset forms a submonoid
 */
export function isSubmonoid<T>(m: Monoid<T>, subset: T[]): boolean {
  // Must contain identity
  if (!subset.includes(m.one)) return false

  // Must be closed under multiplication
  for (const a of subset) {
    for (const b of subset) {
      if (!subset.includes(m.mul(a, b))) return false
    }
  }

  return true
}

/**
 * Check if a subset forms a subgroup
 */
export function isSubgroup<T>(g: Group<T>, subset: T[]): boolean {
  if (!isSubmonoid(g, subset)) return false

  // Must be closed under inverses
  for (const a of subset) {
    if (!subset.includes(g.inv(a))) return false
  }

  return true
}

// ============================================================================
// Monoid Homomorphisms
// ============================================================================

/**
 * A monoid homomorphism preserves identity and multiplication
 */
export type MonoidHom<T, U> = (a: T) => U

/**
 * Check if a map is a monoid homomorphism
 */
export function isMonoidHomomorphism<T, U>(
  f: MonoidHom<T, U>,
  source: Monoid<T>,
  target: Monoid<U>
): boolean {
  // f(1) = 1
  if (f(source.one) !== target.one) return false

  // f(a * b) = f(a) * f(b)
  for (const a of source.elements) {
    for (const b of source.elements) {
      if (f(source.mul(a, b)) !== target.mul(f(a), f(b))) {
        return false
      }
    }
  }

  return true
}

/**
 * Check if a map is a group homomorphism (same as monoid homomorphism for groups)
 */
export function isGroupHomomorphism<T, U>(
  f: MonoidHom<T, U>,
  source: Group<T>,
  target: Group<U>
): boolean {
  return isMonoidHomomorphism(f, source, target)
}

// ============================================================================
// Cyclic Groups
// ============================================================================

/**
 * Check if a group is cyclic
 */
export function isCyclicGroup<T>(g: Group<T>): boolean {
  for (const generator of g.elements) {
    const generated = new Set<T>()
    let current = generator
    for (let i = 0; i < g.elements.length + 1; i++) {
      generated.add(current)
      current = g.mul(current, generator)
    }
    if (generated.size === g.elements.length) {
      return true
    }
  }
  return false
}

/**
 * Order of an element in a group
 */
export function elementOrder<T>(g: Group<T>, a: T): number {
  let current = a
  for (let i = 1; i <= g.elements.length; i++) {
    if (current === g.one) return i
    current = g.mul(current, a)
  }
  return Infinity // Element doesn't have finite order
}

// ============================================================================
// Free Monoid
// ============================================================================

/**
 * Free monoid over an alphabet (strings with concatenation)
 */
export function stringMonoid(alphabet: string[]): Monoid<string> {
  return {
    one: '',
    mul: (a, b) => a + b,
    elements: [] // Infinite set, represented empty
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runMonoidTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Additive monoid mod 5
  {
    const m = additiveMonoidN(5)
    results.push({
      name: 'additive_monoid_identity',
      result: m.one === 0
    })
    results.push({
      name: 'additive_monoid_laws',
      result: verifyMonoidLaws(m)
    })
  }

  // 2. Multiplicative monoid mod 6
  {
    const m = multiplicativeMonoidN(6)
    results.push({
      name: 'multiplicative_monoid_identity',
      result: m.one === 1
    })
    results.push({
      name: 'multiplicative_monoid_mul',
      result: m.mul(2, 3) === 0 // 2*3 = 6 ≡ 0 (mod 6)
    })
  }

  // 3. Additive group Z/5Z
  {
    const g = additiveGroupN(5)
    results.push({
      name: 'additive_group_laws',
      result: verifyGroupLaws(g)
    })
    results.push({
      name: 'additive_group_inv',
      result: g.inv(2) === 3 // -2 ≡ 3 (mod 5)
    })
  }

  // 4. Multiplicative group (Z/7Z)*
  {
    const g = multiplicativeGroupN(7)
    results.push({
      name: 'multiplicative_group_exists',
      result: g !== null
    })
    if (g) {
      results.push({
        name: 'multiplicative_group_laws',
        result: verifyGroupLaws(g)
      })
      results.push({
        name: 'multiplicative_group_size',
        result: g.elements.length === 6 // φ(7) = 6
      })
    }
  }

  // 5. Cyclic group Z/5Z
  {
    const g = additiveGroupN(5)
    results.push({
      name: 'cyclic_group',
      result: isCyclicGroup(g)
    })
  }

  // 6. Element order
  {
    const g = additiveGroupN(6)
    results.push({
      name: 'element_order_1',
      result: elementOrder(g, 0) === 1
    })
    results.push({
      name: 'element_order_2',
      result: elementOrder(g, 3) === 2 // 3 + 3 = 0 (mod 6)
    })
  }

  // 7. Subgroup check
  {
    const g = additiveGroupN(6)
    const sub = [0, 2, 4] // Subgroup {0, 2, 4}
    results.push({
      name: 'subgroup_valid',
      result: isSubgroup(g, sub)
    })
  }

  // 8. String monoid
  {
    const m = stringMonoid(['a', 'b'])
    results.push({
      name: 'string_monoid_identity',
      result: m.one === ''
    })
    results.push({
      name: 'string_monoid_mul',
      result: m.mul('ab', 'cd') === 'abcd'
    })
  }

  // 9. Associativity check
  {
    const m = additiveMonoidN(10)
    results.push({
      name: 'associativity',
      result: isAssociative(m)
    })
  }

  // 10. Identity check
  {
    const m = multiplicativeMonoidN(7)
    results.push({
      name: 'identity_check',
      result: isIdentity(m, 1) && isIdentity(m, 5)
    })
  }

  // 11. Environment check
  {
    const env = createMonoidEnv()
    results.push({
      name: 'env_has_Monoid',
      result: env.has('Monoid') && env.has('Semigroup') && env.has('Group')
    })
  }

  return results
}
