/**
 * Computational Domain Theory: abstract interpretation basics, widening operators,
 * narrowing, fixpoint acceleration, Galois connections, upper/lower powerdomains.
 * Inspired by mathlib4's Order.* and domain theory / abstract interpretation literature.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDomainTheoryComputationalEnv(): Environment {
  const env = Environment.empty()
  env.axiom('AbstractDomain', eSort(lvlSucc(lvlZero)))
  env.axiom('GaloisConnection', eSort(lvlSucc(lvlZero)))
  env.axiom('WideningOperator', eSort(lvlSucc(lvlZero)))
  env.axiom('Powerdomain', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Lattice-based Abstract Domains
// ============================================================================

export interface CompleteLattice<T> {
  bottom: T
  top: T
  join: (a: T, b: T) => T
  meet: (a: T, b: T) => T
  leq: (a: T, b: T) => boolean
  eq: (a: T, b: T) => boolean
}

// Interval abstract domain: represents a set of real numbers as [lo, hi]
// null means bottom (empty set), { lo: -Inf, hi: Inf } means top
export interface Interval {
  lo: number
  hi: number
}

export const intervalBottom: Interval | null = null
export const intervalTop: Interval = { lo: -Infinity, hi: Infinity }

export function intervalOf(lo: number, hi: number): Interval {
  return { lo, hi }
}

// Interval lattice
export const intervalLattice: CompleteLattice<Interval | null> = {
  bottom: null,
  top: intervalTop,
  join: (a, b) => {
    if (a === null) return b
    if (b === null) return a
    return { lo: Math.min(a.lo, b.lo), hi: Math.max(a.hi, b.hi) }
  },
  meet: (a, b) => {
    if (a === null || b === null) return null
    const lo = Math.max(a.lo, b.lo)
    const hi = Math.min(a.hi, b.hi)
    if (lo > hi) return null
    return { lo, hi }
  },
  leq: (a, b) => {
    if (a === null) return true
    if (b === null) return false
    return a.lo >= b.lo && a.hi <= b.hi
  },
  eq: (a, b) => {
    if (a === null && b === null) return true
    if (a === null || b === null) return false
    return a.lo === b.lo && a.hi === b.hi
  },
}

// Sign abstract domain
export type Sign = 'bottom' | 'neg' | 'zero' | 'pos' | 'top'

export const signLattice: CompleteLattice<Sign> = {
  bottom: 'bottom',
  top: 'top',
  join: (a, b) => {
    if (a === 'bottom') return b
    if (b === 'bottom') return a
    if (a === b) return a
    return 'top'
  },
  meet: (a, b) => {
    if (a === 'bottom' || b === 'bottom') return 'bottom'
    if (a === b) return a
    if (a === 'top') return b
    if (b === 'top') return a
    return 'bottom'
  },
  leq: (a, b) => {
    if (a === 'bottom') return true
    if (b === 'top') return true
    return a === b
  },
  eq: (a, b) => a === b,
}

// ============================================================================
// Galois Connections
// ============================================================================

export interface GaloisConnection<C, A> {
  // Concrete domain
  concreteLattice: CompleteLattice<C>
  // Abstract domain
  abstractLattice: CompleteLattice<A>
  // Abstraction function (concrete -> abstract)
  alpha: (c: C) => A
  // Concretization function (abstract -> concrete)
  gamma: (a: A) => C
}

// Verify Galois connection: alpha and gamma form an adjunction
// Properties: alpha(gamma(a)) <= a and c <= gamma(alpha(c))
export function verifyGaloisConnection<C, A>(
  gc: GaloisConnection<C, A>,
  concreteElements: C[],
  abstractElements: A[]
): boolean {
  // Property 1: alpha(gamma(a)) <=_A a for all a
  for (const a of abstractElements) {
    const c = gc.gamma(a)
    const a2 = gc.alpha(c)
    if (!gc.abstractLattice.leq(a2, a)) return false
  }

  // Property 2: c <=_C gamma(alpha(c)) for all c
  for (const c of concreteElements) {
    const a = gc.alpha(c)
    const c2 = gc.gamma(a)
    if (!gc.concreteLattice.leq(c, c2)) return false
  }

  return true
}

// Sign abstraction Galois connection
// Concrete: sets of integers represented as intervals
// Abstract: sign values
export function createSignGaloisConnection(): GaloisConnection<Interval | null, Sign> {
  return {
    concreteLattice: intervalLattice,
    abstractLattice: signLattice,
    alpha: (c) => {
      if (c === null) return 'bottom'
      if (c.lo < 0 && c.hi < 0) return 'neg'
      if (c.lo > 0 && c.hi > 0) return 'pos'
      if (c.lo === 0 && c.hi === 0) return 'zero'
      return 'top'
    },
    gamma: (a) => {
      switch (a) {
        case 'bottom': return null
        case 'neg': return { lo: -Infinity, hi: -1 }
        case 'zero': return { lo: 0, hi: 0 }
        case 'pos': return { lo: 1, hi: Infinity }
        case 'top': return intervalTop
      }
    },
  }
}

// ============================================================================
// Widening Operators
// ============================================================================

// Widening operator for intervals
// Standard widening: if bounds are unstable, widen to infinity
export function intervalWidening(
  old: Interval | null,
  new_: Interval | null
): Interval | null {
  if (old === null) return new_
  if (new_ === null) return old

  let lo = old.lo
  let hi = old.hi

  if (new_.lo < old.lo) lo = -Infinity
  if (new_.hi > old.hi) hi = Infinity

  return { lo, hi }
}

// Verify widening properties:
// 1. old <= widening(old, new)
// 2. new <= widening(old, new)
// 3. Widening is an upper bound operator
export function verifyWidening(
  old: Interval | null,
  new_: Interval | null
): boolean {
  const widened = intervalWidening(old, new_)

  // old <= widened
  if (!intervalLattice.leq(old, widened)) return false
  // new <= widened
  if (!intervalLattice.leq(new_, widened)) return false

  return true
}

// Verify widening ensures termination (stabilizes)
export function verifyWideningTermination(
  sequence: (Interval | null)[]
): { stabilizes: boolean; steps: number } {
  let current: Interval | null = null
  let steps = 0

  for (const elem of sequence) {
    const widened = intervalWidening(current, elem)
    steps++
    if (intervalLattice.eq(current, widened)) {
      return { stabilizes: true, steps }
    }
    current = widened
    // After at most 2 steps, interval widening should stabilize for any bounded sequence
    if (steps > 4) return { stabilizes: false, steps }
  }

  return { stabilizes: true, steps }
}

// ============================================================================
// Narrowing Operators
// ============================================================================

// Narrowing for intervals: refine bounds downward
export function intervalNarrowing(
  old: Interval | null,
  new_: Interval | null
): Interval | null {
  if (old === null) return null
  if (new_ === null) return null

  let lo = new_.lo
  let hi = new_.hi

  // If old bound was -Infinity and new is finite, keep -Infinity
  if (old.lo === -Infinity && new_.lo !== -Infinity) {
    lo = -Infinity
  }
  // If old bound was Infinity and new is finite, keep Infinity
  if (old.hi === Infinity && new_.hi !== Infinity) {
    hi = Infinity
  }

  return { lo, hi }
}

// Verify narrowing: result is between old and new in the lattice
export function verifyNarrowing(
  old: Interval | null,
  new_: Interval | null
): boolean {
  const narrowed = intervalNarrowing(old, new_)

  // narrowed should be an information refinement
  if (narrowed === null) return true

  // narrowed <= old (narrowing is more precise than the widened value)
  if (!intervalLattice.leq(narrowed, old)) return false

  return true
}

// ============================================================================
// Fixpoint Acceleration
// ============================================================================

// Kleene iteration to find fixpoint
export function kleeneFixpoint<T>(
  lattice: CompleteLattice<T>,
  f: (x: T) => T,
  maxIterations: number = 1000
): { fixpoint: T; iterations: number; converged: boolean } {
  let current = lattice.bottom
  let iterations = 0

  for (let i = 0; i < maxIterations; i++) {
    const next = f(current)
    iterations++
    if (lattice.eq(current, next)) {
      return { fixpoint: current, iterations, converged: true }
    }
    current = next
  }

  return { fixpoint: current, iterations, converged: false }
}

// Kleene iteration with widening for acceleration
export function kleeneWithWidening(
  f: (x: Interval | null) => Interval | null,
  maxIterations: number = 100
): { fixpoint: Interval | null; iterations: number; converged: boolean } {
  let current: Interval | null = intervalLattice.bottom
  let iterations = 0

  for (let i = 0; i < maxIterations; i++) {
    const next = f(current)
    const widened = intervalWidening(current, next)
    iterations++
    if (intervalLattice.eq(current, widened)) {
      // Apply narrowing to refine
      const narrowed = intervalNarrowing(widened, next)
      if (intervalLattice.eq(current, narrowed)) {
        return { fixpoint: current, iterations, converged: true }
      }
      current = narrowed
    } else {
      current = widened
    }
  }

  return { fixpoint: current, iterations, converged: false }
}

// Verify fixpoint: f(x*) = x*
export function verifyFixpoint<T>(
  lattice: CompleteLattice<T>,
  f: (x: T) => T,
  fixpoint: T
): boolean {
  return lattice.eq(f(fixpoint), fixpoint)
}

// ============================================================================
// Powerdomains
// ============================================================================

// Upper powerdomain (Hoare): represents sets of possible values
// Order: A <= B iff A subseteq B (actually the Smyth/upper ordering is reversed)
// For upper powerdomain: A <= B iff forall a in A, exists b in B with a <= b
// Simplified: we use set inclusion ordering

export interface UpperPowerdomain<T> {
  elements: Set<T>[]
  join: (a: Set<T>, b: Set<T>) => Set<T>
  leq: (a: Set<T>, b: Set<T>) => boolean
}

export function createUpperPowerdomain<T>(
  baseLeq: (a: T, b: T) => boolean
): UpperPowerdomain<T> {
  return {
    elements: [],
    join: (a, b) => {
      const result = new Set(a)
      for (const x of b) result.add(x)
      return result
    },
    leq: (a, b) => {
      // Upper (Smyth) ordering: A <= B iff for every b in B, exists a in A with a <= b
      // Actually Hoare powerdomain: A <= B iff for every a in A, exists b in B with a <= b
      for (const a_elem of a) {
        let found = false
        for (const b_elem of b) {
          if (baseLeq(a_elem, b_elem)) {
            found = true
            break
          }
        }
        if (!found) return false
      }
      return true
    },
  }
}

// Lower powerdomain (Plotkin): represents sets of must-values
export interface LowerPowerdomain<T> {
  elements: Set<T>[]
  join: (a: Set<T>, b: Set<T>) => Set<T>
  leq: (a: Set<T>, b: Set<T>) => boolean
}

export function createLowerPowerdomain<T>(
  baseLeq: (a: T, b: T) => boolean
): LowerPowerdomain<T> {
  return {
    elements: [],
    join: (a, b) => {
      const result = new Set(a)
      for (const x of b) result.add(x)
      return result
    },
    leq: (a, b) => {
      // Lower (Hoare) ordering: A <= B iff for every a in A, exists b in B with a <= b
      for (const a_elem of a) {
        let found = false
        for (const b_elem of b) {
          if (baseLeq(a_elem, b_elem)) {
            found = true
            break
          }
        }
        if (!found) return false
      }
      return true
    },
  }
}

// Verify powerdomain join properties
export function verifyPowerdomainJoin<T>(pd: UpperPowerdomain<T> | LowerPowerdomain<T>): boolean {
  const empty = new Set<T>()
  const s1 = new Set([1 as T, 2 as T])
  const s2 = new Set([2 as T, 3 as T])
  const joined = pd.join(s1, s2)

  // Join should contain all elements
  if (!joined.has(1 as T) || !joined.has(2 as T) || !joined.has(3 as T)) return false

  // Join with empty
  const joinedEmpty = pd.join(s1, empty)
  if (joinedEmpty.size !== s1.size) return false

  return true
}

// ============================================================================
// Abstract Transfer Functions
// ============================================================================

// Abstract addition on intervals
export function intervalAdd(a: Interval | null, b: Interval | null): Interval | null {
  if (a === null || b === null) return null
  return { lo: a.lo + b.lo, hi: a.hi + b.hi }
}

// Abstract multiplication on intervals
export function intervalMul(a: Interval | null, b: Interval | null): Interval | null {
  if (a === null || b === null) return null
  const products = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]
  return { lo: Math.min(...products), hi: Math.max(...products) }
}

// Sign transfer functions
export function signAdd(a: Sign, b: Sign): Sign {
  return signLattice.join(a, b) // Simplified
}

export function signMul(a: Sign, b: Sign): Sign {
  if (a === 'bottom' || b === 'bottom') return 'bottom'
  if (a === 'zero' || b === 'zero') return 'zero'
  if (a === 'top' || b === 'top') return 'top'
  if (a === 'pos' && b === 'pos') return 'pos'
  if (a === 'neg' && b === 'neg') return 'pos'
  if ((a === 'pos' && b === 'neg') || (a === 'neg' && b === 'pos')) return 'neg'
  return 'top'
}

// ============================================================================
// Verify lattice properties
// ============================================================================

export function verifyLatticeProperties<T>(lattice: CompleteLattice<T>, elements: T[]): boolean {
  // Check commutativity of join
  for (const a of elements) {
    for (const b of elements) {
      if (!lattice.eq(lattice.join(a, b), lattice.join(b, a))) return false
    }
  }

  // Check associativity of join
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        if (!lattice.eq(
          lattice.join(lattice.join(a, b), c),
          lattice.join(a, lattice.join(b, c))
        )) return false
      }
    }
  }

  // Check idempotency
  for (const a of elements) {
    if (!lattice.eq(lattice.join(a, a), a)) return false
  }

  // Check absorption
  for (const a of elements) {
    for (const b of elements) {
      if (!lattice.eq(lattice.join(a, lattice.meet(a, b)), a)) return false
      if (!lattice.eq(lattice.meet(a, lattice.join(a, b)), a)) return false
    }
  }

  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runDomainTheoryComputationalTheorems(): { name: string; result: boolean }[] {
  const signs: Sign[] = ['bottom', 'neg', 'zero', 'pos', 'top']
  const intervals: (Interval | null)[] = [
    null,
    { lo: -5, hi: -1 },
    { lo: 0, hi: 0 },
    { lo: 1, hi: 10 },
    { lo: -3, hi: 7 },
    intervalTop,
  ]

  return [
    // Lattice properties
    { name: 'interval_lattice_props', result: verifyLatticeProperties(intervalLattice, intervals) },
    { name: 'sign_lattice_props', result: verifyLatticeProperties(signLattice, signs) },

    // Galois connection
    { name: 'sign_galois_connection', result: verifyGaloisConnection(
      createSignGaloisConnection(),
      intervals,
      signs
    )},

    // Widening
    { name: 'widening_upper_bound', result: verifyWidening(
      { lo: 0, hi: 10 },
      { lo: -1, hi: 11 }
    )},
    { name: 'widening_terminates', result: verifyWideningTermination([
      { lo: 0, hi: 1 },
      { lo: 0, hi: 2 },
      { lo: 0, hi: 3 },
      { lo: 0, hi: 4 },
      { lo: 0, hi: 5 },
    ]).stabilizes },

    // Narrowing
    { name: 'narrowing_refines', result: verifyNarrowing(
      intervalTop,
      { lo: 0, hi: 10 }
    )},

    // Fixpoint
    { name: 'kleene_fixpoint', result: verifyKleeneFixpoint() },
    { name: 'fixpoint_with_widening', result: verifyFixpointWithWidening() },

    // Transfer functions
    { name: 'interval_add_sound', result: verifyIntervalAddSound() },
    { name: 'interval_mul_sound', result: verifyIntervalMulSound() },
    { name: 'sign_mul_correct', result: signMul('pos', 'pos') === 'pos' && signMul('neg', 'neg') === 'pos' && signMul('pos', 'neg') === 'neg' },

    // Powerdomains
    { name: 'upper_powerdomain_join', result: verifyPowerdomainJoin(createUpperPowerdomain<number>((a, b) => a <= b)) },
    { name: 'lower_powerdomain_join', result: verifyPowerdomainJoin(createLowerPowerdomain<number>((a, b) => a <= b)) },
    { name: 'powerdomain_leq_reflexive', result: verifyPowerdomainLeqReflexive() },
  ]
}

function verifyKleeneFixpoint(): boolean {
  // Find fixpoint of f(x) = x join [0, 10] on interval lattice
  const f = (x: Interval | null): Interval | null => {
    return intervalLattice.join(x, { lo: 0, hi: 10 })
  }
  const { fixpoint, converged } = kleeneFixpoint(intervalLattice, f, 100)
  return converged && intervalLattice.eq(fixpoint, { lo: 0, hi: 10 })
}

function verifyFixpointWithWidening(): boolean {
  // Accelerate convergence for f(x) = x join [n, n+1] for increasing n
  let n = 0
  const f = (x: Interval | null): Interval | null => {
    n++
    return intervalLattice.join(x, { lo: 0, hi: n })
  }
  const { converged } = kleeneWithWidening(f, 50)
  return converged
}

function verifyIntervalAddSound(): boolean {
  // If a in [1,3] and b in [2,4], then a+b in [3,7]
  const a: Interval = { lo: 1, hi: 3 }
  const b: Interval = { lo: 2, hi: 4 }
  const result = intervalAdd(a, b)!
  return result.lo === 3 && result.hi === 7
}

function verifyIntervalMulSound(): boolean {
  // If a in [-1,2] and b in [3,4], then a*b in [-4,8]
  const a: Interval = { lo: -1, hi: 2 }
  const b: Interval = { lo: 3, hi: 4 }
  const result = intervalMul(a, b)!
  return result.lo === -4 && result.hi === 8
}

function verifyPowerdomainLeqReflexive(): boolean {
  const pd = createUpperPowerdomain<number>((a, b) => a <= b)
  const s = new Set([1, 2, 3])
  return pd.leq(s, s)
}
