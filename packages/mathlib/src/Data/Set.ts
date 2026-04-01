/**
 * Set operations, inspired by mathlib4's Data.Set.Basic
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

// ============================================================================
// Set type
// ============================================================================

export function createSetEnv(): Environment {
  const env = Environment.empty()

  // Set : Type u -> Type u
  env.axiom('Set', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))

  // Membership : A -> Set A -> Prop
  env.define('Set.mem',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eVar(0),
        ePi(eApp(eConst('Set'), eVar(1)), eSort(lvlZero)))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eVar(0),
        eLam(eApp(eConst('Set'), eVar(1)), eConst('True'))))
  )

  // Subset : Set A -> Set A -> Prop
  env.define('Set.subset',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eApp(eConst('Set'), eVar(0)),
        ePi(eApp(eConst('Set'), eVar(1)), eSort(lvlZero)))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eApp(eConst('Set'), eVar(0)),
        eLam(eApp(eConst('Set'), eVar(1)), eConst('True'))))
  )

  // Empty : Set A
  env.define('Set.empty',
    ePi(eSort(lvlSucc(lvlZero)), eApp(eConst('Set'), eVar(0))),
    eLam(eSort(lvlSucc(lvlZero)), eConst('Set.empty'))
  )

  // Univ : Set A
  env.define('Set.univ',
    ePi(eSort(lvlSucc(lvlZero)), eApp(eConst('Set'), eVar(0))),
    eLam(eSort(lvlSucc(lvlZero)), eConst('Set.univ'))
  )

  // Insert : A -> Set A -> Set A
  env.define('Set.insert',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eVar(0),
        ePi(eApp(eConst('Set'), eVar(1)), eApp(eConst('Set'), eVar(2))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eVar(0),
        eLam(eApp(eConst('Set'), eVar(1)), eVar(1))))
  )

  // Union : Set A -> Set A -> Set A
  env.define('Set.union',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eApp(eConst('Set'), eVar(0)),
        ePi(eApp(eConst('Set'), eVar(1)), eApp(eConst('Set'), eVar(2))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eApp(eConst('Set'), eVar(0)),
        eLam(eApp(eConst('Set'), eVar(1)), eVar(0))))
  )

  // Inter : Set A -> Set A -> Set A
  env.define('Set.inter',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eApp(eConst('Set'), eVar(0)),
        ePi(eApp(eConst('Set'), eVar(1)), eApp(eConst('Set'), eVar(2))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eApp(eConst('Set'), eVar(0)),
        eLam(eApp(eConst('Set'), eVar(1)), eVar(0))))
  )

  // Diff : Set A -> Set A -> Set A
  env.define('Set.diff',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eApp(eConst('Set'), eVar(0)),
        ePi(eApp(eConst('Set'), eVar(1)), eApp(eConst('Set'), eVar(2))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eApp(eConst('Set'), eVar(0)),
        eLam(eApp(eConst('Set'), eVar(1)), eVar(0))))
  )

  return env
}

// ============================================================================
// Runtime Set Operations
// ============================================================================

export type Set<A> = (a: A) => boolean

export function empty<A>(): Set<A> {
  return () => false
}

export function univ<A>(): Set<A> {
  return () => true
}

export function singleton<A>(a: A): Set<A> {
  return (x: A) => x === a
}

export function insert<A>(a: A, s: Set<A>): Set<A> {
  return (x: A) => x === a || s(x)
}

export function mem<A>(a: A, s: Set<A>): boolean {
  return s(a)
}

export function subset<A>(s1: Set<A>, s2: Set<A>, sample?: A[]): boolean {
  // For predicate sets, subset checking is undecidable in general.
  // If a sample universe is provided, check against it.
  // Otherwise, fall back to finite set operations if possible.
  if (sample) {
    return sample.every(x => !s1(x) || s2(x))
  }
  // Without a sample, we cannot decide subset for arbitrary predicates.
  // This mirrors the mathematical fact that subset is a proposition, not a decidable function.
  throw new Error('subset requires a sample universe for predicate sets; use finiteSubset for finite sets')
}

export function union<A>(s1: Set<A>, s2: Set<A>): Set<A> {
  return (x: A) => s1(x) || s2(x)
}

export function inter<A>(s1: Set<A>, s2: Set<A>): Set<A> {
  return (x: A) => s1(x) && s2(x)
}

export function diff<A>(s1: Set<A>, s2: Set<A>): Set<A> {
  return (x: A) => s1(x) && !s2(x)
}

export function complement<A>(s: Set<A>): Set<A> {
  return (x: A) => !s(x)
}

export function eq<A>(s1: Set<A>, s2: Set<A>, sample: A[]): boolean {
  return sample.every(x => s1(x) === s2(x))
}

export function isEmpty<A>(s: Set<A>, sample: A[]): boolean {
  return sample.every(x => !s(x))
}

export function isUniv<A>(s: Set<A>, sample: A[]): boolean {
  return sample.every(x => s(x))
}

export function filter<A>(p: (a: A) => boolean, s: Set<A>): Set<A> {
  return (x: A) => s(x) && p(x)
}

export function map<A, B>(f: (a: A) => B, s: Set<A>, sample: A[]): Set<B> {
  return (y: B) => sample.some(x => s(x) && f(x) === y)
}

export function forall<A>(p: (a: A) => boolean, s: Set<A>, sample: A[]): boolean {
  return sample.filter(s).every(p)
}

export function exists<A>(p: (a: A) => boolean, s: Set<A>, sample: A[]): boolean {
  return sample.filter(s).some(p)
}

export function toList<A>(s: Set<A>, sample: A[]): A[] {
  return sample.filter(s)
}

export function fromList<A>(xs: A[]): Set<A> {
  return (x: A) => xs.includes(x)
}

export function fromArray<A>(xs: A[]): Set<A> {
  return fromList(xs)
}

export function toArray<A>(s: Set<A>, sample: A[]): A[] {
  return toList(s, sample)
}

export function powerset<A>(s: Set<A>, sample: A[]): Set<A>[] {
  const elements = sample.filter(s)
  const n = elements.length
  const result: Set<A>[] = []

  for (let i = 0; i < (1 << n); i++) {
    const subset: Set<A> = (x: A) => {
      const idx = elements.indexOf(x)
      return idx >= 0 && (i & (1 << idx)) !== 0
    }
    result.push(subset)
  }

  return result
}

export function size<A>(s: Set<A>, sample: A[]): number {
  return sample.filter(s).length
}

// ============================================================================
// Finite Set Operations (for enumerable types)
// ============================================================================

export type FiniteSet<A> = A[]

export function finiteEmpty<A>(): FiniteSet<A> {
  return []
}

export function finiteSingleton<A>(a: A): FiniteSet<A> {
  return [a]
}

export function finiteInsert<A>(a: A, s: FiniteSet<A>): FiniteSet<A> {
  if (s.includes(a)) return s
  return [...s, a]
}

export function finiteMem<A>(a: A, s: FiniteSet<A>): boolean {
  return s.includes(a)
}

export function finiteSubset<A>(s1: FiniteSet<A>, s2: FiniteSet<A>): boolean {
  return s1.every(x => s2.includes(x))
}

export function finiteUnion<A>(s1: FiniteSet<A>, s2: FiniteSet<A>): FiniteSet<A> {
  const result = [...s1]
  for (const x of s2) {
    if (!result.includes(x)) {
      result.push(x)
    }
  }
  return result
}

export function finiteInter<A>(s1: FiniteSet<A>, s2: FiniteSet<A>): FiniteSet<A> {
  return s1.filter(x => s2.includes(x))
}

export function finiteDiff<A>(s1: FiniteSet<A>, s2: FiniteSet<A>): FiniteSet<A> {
  return s1.filter(x => !s2.includes(x))
}

export function finiteEq<A>(s1: FiniteSet<A>, s2: FiniteSet<A>): boolean {
  return finiteSubset(s1, s2) && finiteSubset(s2, s1)
}

export function finiteSize<A>(s: FiniteSet<A>): number {
  return s.length
}

// ============================================================================
// Theorems
// ============================================================================

export function union_comm<A>(s1: Set<A>, s2: Set<A>, sample: A[]): boolean {
  return eq(union(s1, s2), union(s2, s1), sample)
}

export function union_assoc<A>(s1: Set<A>, s2: Set<A>, s3: Set<A>, sample: A[]): boolean {
  return eq(union(union(s1, s2), s3), union(s1, union(s2, s3)), sample)
}

export function inter_comm<A>(s1: Set<A>, s2: Set<A>, sample: A[]): boolean {
  return eq(inter(s1, s2), inter(s2, s1), sample)
}

export function inter_assoc<A>(s1: Set<A>, s2: Set<A>, s3: Set<A>, sample: A[]): boolean {
  return eq(inter(inter(s1, s2), s3), inter(s1, inter(s2, s3)), sample)
}

export function union_idem<A>(s: Set<A>, sample: A[]): boolean {
  return eq(union(s, s), s, sample)
}

export function inter_idem<A>(s: Set<A>, sample: A[]): boolean {
  return eq(inter(s, s), s, sample)
}

export function union_empty<A>(s: Set<A>, sample: A[]): boolean {
  return eq(union(s, empty()), s, sample)
}

export function inter_univ<A>(s: Set<A>, sample: A[]): boolean {
  return eq(inter(s, univ()), s, sample)
}

export function inter_empty<A>(s: Set<A>, sample: A[]): boolean {
  return eq(inter(s, empty()), empty(), sample)
}

export function union_univ<A>(s: Set<A>, sample: A[]): boolean {
  return eq(union(s, univ()), univ(), sample)
}

export function diff_self<A>(s: Set<A>, sample: A[]): boolean {
  return eq(diff(s, s), empty(), sample)
}

export function diff_empty<A>(s: Set<A>, sample: A[]): boolean {
  return eq(diff(s, empty()), s, sample)
}

export function diff_diff_self<A>(s: Set<A>, t: Set<A>, sample: A[]): boolean {
  // s \ t ∪ t = s ∪ t
  return eq(union(diff(s, t), t), union(s, t), sample)
}

export function de_morgan_union<A>(s1: Set<A>, s2: Set<A>, sample: A[]): boolean {
  // (s1 ∪ s2)^c = s1^c ∩ s2^c
  return eq(complement(union(s1, s2)), inter(complement(s1), complement(s2)), sample)
}

export function de_morgan_inter<A>(s1: Set<A>, s2: Set<A>, sample: A[]): boolean {
  // (s1 ∩ s2)^c = s1^c ∪ s2^c
  return eq(complement(inter(s1, s2)), union(complement(s1), complement(s2)), sample)
}

export function subset_refl<A>(s: Set<A>, sample: A[]): boolean {
  return subset(s, s, sample)
}

export function empty_subset<A>(s: Set<A>, sample: A[]): boolean {
  return subset(empty(), s, sample)
}

export function subset_univ<A>(s: Set<A>, sample: A[]): boolean {
  return subset(s, univ(), sample)
}

export function insert_mem<A>(a: A, s: Set<A>): boolean {
  return mem(a, insert(a, s))
}

export function singleton_mem<A>(a: A): boolean {
  return mem(a, singleton(a))
}

export function runSetTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  const sample = [1, 2, 3, 4, 5]
  const s1 = (x: number) => x % 2 === 0 // evens
  const s2 = (x: number) => x > 2 // greater than 2
  const s3 = (x: number) => x <= 3 // less than or equal to 3

  results.push({ name: 'union_comm', result: union_comm(s1, s2, sample) })
  results.push({ name: 'union_assoc', result: union_assoc(s1, s2, s3, sample) })
  results.push({ name: 'inter_comm', result: inter_comm(s1, s2, sample) })
  results.push({ name: 'inter_assoc', result: inter_assoc(s1, s2, s3, sample) })
  results.push({ name: 'union_idem(s1)', result: union_idem(s1, sample) })
  results.push({ name: 'union_idem(s2)', result: union_idem(s2, sample) })
  results.push({ name: 'inter_idem(s1)', result: inter_idem(s1, sample) })
  results.push({ name: 'inter_idem(s2)', result: inter_idem(s2, sample) })
  results.push({ name: 'union_empty(s1)', result: union_empty(s1, sample) })
  results.push({ name: 'union_empty(s2)', result: union_empty(s2, sample) })
  results.push({ name: 'inter_univ(s1)', result: inter_univ(s1, sample) })
  results.push({ name: 'inter_univ(s2)', result: inter_univ(s2, sample) })
  results.push({ name: 'inter_empty(s1)', result: inter_empty(s1, sample) })
  results.push({ name: 'inter_empty(s2)', result: inter_empty(s2, sample) })
  results.push({ name: 'union_univ(s1)', result: union_univ(s1, sample) })
  results.push({ name: 'union_univ(s2)', result: union_univ(s2, sample) })
  results.push({ name: 'diff_self(s1)', result: diff_self(s1, sample) })
  results.push({ name: 'diff_self(s2)', result: diff_self(s2, sample) })
  results.push({ name: 'diff_empty(s1)', result: diff_empty(s1, sample) })
  results.push({ name: 'diff_empty(s2)', result: diff_empty(s2, sample) })
  results.push({ name: 'de_morgan_union', result: de_morgan_union(s1, s2, sample) })
  results.push({ name: 'de_morgan_inter', result: de_morgan_inter(s1, s2, sample) })
  results.push({ name: 'insert_mem(1, s1)', result: insert_mem(1, s1) })
  results.push({ name: 'insert_mem(3, s2)', result: insert_mem(3, s2) })
  results.push({ name: 'singleton_mem(1)', result: singleton_mem(1) })
  results.push({ name: 'singleton_mem(5)', result: singleton_mem(5) })
  results.push({ name: 'subset_refl(s1)', result: subset_refl(s1, sample) })
  results.push({ name: 'subset_refl(s2)', result: subset_refl(s2, sample) })
  results.push({ name: 'empty_subset(s1)', result: empty_subset(s1, sample) })
  results.push({ name: 'subset_univ(s1)', result: subset_univ(s1, sample) })

  return results
}
