/**
 * Order theory, inspired by mathlib4's Order module
 * Includes: PartialOrder, TotalOrder, Lattice, Min/Max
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
// Environment Setup
// ============================================================================

export function createOrderEnv(): Environment {
  const env = Environment.empty()

  // LE : α -> α -> Prop
  env.define('LE', ePi(eSort(lvlSucc(lvlZero)), ePi(eVar(0), ePi(eVar(1), eSort(lvlZero)))),
    eLam(eSort(lvlSucc(lvlZero)), eLam(eVar(0), eLam(eVar(0), eConst('True'))))
  )

  // LT : α -> α -> Prop
  env.define('LT', ePi(eSort(lvlSucc(lvlZero)), ePi(eVar(0), ePi(eVar(1), eSort(lvlZero)))),
    eLam(eSort(lvlSucc(lvlZero)), eLam(eVar(0), eLam(eVar(0), eConst('True'))))
  )

  // min : α -> α -> α
  env.define('min', ePi(eSort(lvlSucc(lvlZero)), ePi(eVar(0), ePi(eVar(0), eVar(1)))),
    eLam(eSort(lvlSucc(lvlZero)), eLam(eVar(0), eLam(eVar(0), eVar(0))))
  )

  // max : α -> α -> α
  env.define('max', ePi(eSort(lvlSucc(lvlZero)), ePi(eVar(0), ePi(eVar(0), eVar(1)))),
    eLam(eSort(lvlSucc(lvlZero)), eLam(eVar(0), eLam(eVar(0), eVar(0))))
  )

  return env
}

// ============================================================================
// Basic Order Operations
// ============================================================================

export type Compare = -1 | 0 | 1

export interface Ord<A> {
  compare: (a: A, b: A) => Compare
}

export function ord<A>(compare: (a: A, b: A) => Compare): Ord<A> {
  return { compare }
}

export function le<A>(o: Ord<A>, a: A, b: A): boolean {
  return o.compare(a, b) <= 0
}

export function lt<A>(o: Ord<A>, a: A, b: A): boolean {
  return o.compare(a, b) < 0
}

export function eq<A>(o: Ord<A>, a: A, b: A): boolean {
  return o.compare(a, b) === 0
}

export function ge<A>(o: Ord<A>, a: A, b: A): boolean {
  return o.compare(a, b) >= 0
}

export function gt<A>(o: Ord<A>, a: A, b: A): boolean {
  return o.compare(a, b) > 0
}

export function ne<A>(o: Ord<A>, a: A, b: A): boolean {
  return o.compare(a, b) !== 0
}

// ============================================================================
// Partial Order
// ============================================================================

export interface PartialOrder<A> extends Ord<A> {
  // le_refl: a ≤ a
  // le_trans: a ≤ b → b ≤ c → a ≤ c
  // le_antisymm: a ≤ b → b ≤ a → a = b
}

export function partialOrder<A>(compare: (a: A, b: A) => Compare): PartialOrder<A> {
  return { compare }
}

export function leRefl<A>(po: PartialOrder<A>, a: A): boolean {
  return le(po, a, a)
}

export function leTrans<A>(po: PartialOrder<A>, a: A, b: A, c: A): boolean {
  if (le(po, a, b) && le(po, b, c)) {
    return le(po, a, c)
  }
  return true // vacuous
}

export function leAntisymm<A>(po: PartialOrder<A>, a: A, b: A): boolean {
  if (le(po, a, b) && le(po, b, a)) {
    return eq(po, a, b)
  }
  return true // vacuous
}

export function ltIrrfl<A>(po: PartialOrder<A>, a: A): boolean {
  return !lt(po, a, a)
}

export function ltTrans<A>(po: PartialOrder<A>, a: A, b: A, c: A): boolean {
  if (lt(po, a, b) && lt(po, b, c)) {
    return lt(po, a, c)
  }
  return true // vacuous
}

export function ltAsymm<A>(po: PartialOrder<A>, a: A, b: A): boolean {
  if (lt(po, a, b)) {
    return !lt(po, b, a)
  }
  return true
}

// ============================================================================
// Linear/Total Order
// ============================================================================

export interface LinearOrder<A> extends PartialOrder<A> {
  // tot: a ≤ b ∨ b ≤ a
}

export function linearOrder<A>(compare: (a: A, b: A) => Compare): LinearOrder<A> {
  return { compare }
}

export function tot<A>(lo: LinearOrder<A>, a: A, b: A): boolean {
  return le(lo, a, b) || le(lo, b, a)
}

export function leTotal<A>(lo: LinearOrder<A>, a: A, b: A): boolean {
  return tot(lo, a, b)
}

export function leOrLt<A>(lo: LinearOrder<A>, a: A, b: A): boolean {
  return le(lo, a, b) || lt(lo, b, a)
}

export function eqOrNe<A>(lo: LinearOrder<A>, a: A, b: A): boolean {
  return eq(lo, a, b) || ne(lo, a, b)
}

export function trichotomy<A>(lo: LinearOrder<A>, a: A, b: A): boolean {
  // exactly one of: a < b, a = b, a > b
  const isLt = lt(lo, a, b)
  const isEq = eq(lo, a, b)
  const isGt = gt(lo, a, b)
  return (isLt ? 1 : 0) + (isEq ? 1 : 0) + (isGt ? 1 : 0) === 1
}

// ============================================================================
// Min/Max Operations
// ============================================================================

export function min<A>(o: Ord<A>, a: A, b: A): A {
  return le(o, a, b) ? a : b
}

export function max<A>(o: Ord<A>, a: A, b: A): A {
  return le(o, a, b) ? b : a
}

export function minLeLeft<A>(o: Ord<A>, a: A, b: A): boolean {
  return le(o, min(o, a, b), a)
}

export function minLeRight<A>(o: Ord<A>, a: A, b: A): boolean {
  return le(o, min(o, a, b), b)
}

export function maxGeLeft<A>(o: Ord<A>, a: A, b: A): boolean {
  return le(o, a, max(o, a, b))
}

export function maxGeRight<A>(o: Ord<A>, a: A, b: A): boolean {
  return le(o, b, max(o, a, b))
}

export function minComm<A>(o: Ord<A>, a: A, b: A): boolean {
  return eq(o, min(o, a, b), min(o, b, a))
}

export function maxComm<A>(o: Ord<A>, a: A, b: A): boolean {
  return eq(o, max(o, a, b), max(o, b, a))
}

export function minIdem<A>(o: Ord<A>, a: A): boolean {
  return eq(o, min(o, a, a), a)
}

export function maxIdem<A>(o: Ord<A>, a: A): boolean {
  return eq(o, max(o, a, a), a)
}

export function minAssoc<A>(o: Ord<A>, a: A, b: A, c: A): boolean {
  return eq(o, min(o, min(o, a, b), c), min(o, a, min(o, b, c)))
}

export function maxAssoc<A>(o: Ord<A>, a: A, b: A, c: A): boolean {
  return eq(o, max(o, max(o, a, b), c), max(o, a, max(o, b, c)))
}

// ============================================================================
// Bounded Order
// ============================================================================

export interface BoundedOrder<A> extends Ord<A> {
  top: A
  bot: A
}

export function boundedOrder<A>(
  compare: (a: A, b: A) => Compare,
  top: A,
  bot: A
): BoundedOrder<A> {
  return { compare, top, bot }
}

export function leTop<A>(bo: BoundedOrder<A>, a: A): boolean {
  return le(bo, a, bo.top)
}

export function botLe<A>(bo: BoundedOrder<A>, a: A): boolean {
  return le(bo, bo.bot, a)
}

export function topEqMax<A>(bo: BoundedOrder<A>, a: A): boolean {
  return eq(bo, max(bo, a, bo.top), bo.top)
}

export function botEqMin<A>(bo: BoundedOrder<A>, a: A): boolean {
  return eq(bo, min(bo, a, bo.bot), bo.bot)
}

// ============================================================================
// Lattice Operations
// ============================================================================

export interface Lattice<A> extends PartialOrder<A> {
  inf: (a: A, b: A) => A  // meet / greatest lower bound
  sup: (a: A, b: A) => A  // join / least upper bound
}

export function lattice<A>(
  compare: (a: A, b: A) => Compare,
  inf: (a: A, b: A) => A,
  sup: (a: A, b: A) => A
): Lattice<A> {
  return { compare, inf, sup }
}

export function infLeLeft<A>(l: Lattice<A>, a: A, b: A): boolean {
  return le(l, l.inf(a, b), a)
}

export function infLeRight<A>(l: Lattice<A>, a: A, b: A): boolean {
  return le(l, l.inf(a, b), b)
}

export function leSupLeft<A>(l: Lattice<A>, a: A, b: A): boolean {
  return le(l, a, l.sup(a, b))
}

export function leSupRight<A>(l: Lattice<A>, a: A, b: A): boolean {
  return le(l, b, l.sup(a, b))
}

export function infComm<A>(l: Lattice<A>, a: A, b: A): boolean {
  return eq(l, l.inf(a, b), l.inf(b, a))
}

export function supComm<A>(l: Lattice<A>, a: A, b: A): boolean {
  return eq(l, l.sup(a, b), l.sup(b, a))
}

export function infAssoc<A>(l: Lattice<A>, a: A, b: A, c: A): boolean {
  return eq(l, l.inf(l.inf(a, b), c), l.inf(a, l.inf(b, c)))
}

export function supAssoc<A>(l: Lattice<A>, a: A, b: A, c: A): boolean {
  return eq(l, l.sup(l.sup(a, b), c), l.sup(a, l.sup(b, c)))
}

export function infIdem<A>(l: Lattice<A>, a: A): boolean {
  return eq(l, l.inf(a, a), a)
}

export function supIdem<A>(l: Lattice<A>, a: A): boolean {
  return eq(l, l.sup(a, a), a)
}

export function infAbsorbSup<A>(l: Lattice<A>, a: A, b: A): boolean {
  return eq(l, l.inf(a, l.sup(a, b)), a)
}

export function supAbsorbInf<A>(l: Lattice<A>, a: A, b: A): boolean {
  return eq(l, l.sup(a, l.inf(a, b)), a)
}

// ============================================================================
// Concrete Instances
// ============================================================================

export const numberOrd: Ord<number> = ord((a, b) => {
  if (a < b) return -1
  if (a > b) return 1
  return 0
})

export const numberPartialOrder: PartialOrder<number> = partialOrder(numberOrd.compare)

export const numberLinearOrder: LinearOrder<number> = linearOrder(numberOrd.compare)

export const numberLattice: Lattice<number> = lattice(
  numberOrd.compare,
  Math.min,
  Math.max
)

export const stringOrd: Ord<string> = ord((a, b) => {
  if (a < b) return -1
  if (a > b) return 1
  return 0
})

export const stringLinearOrder: LinearOrder<string> = linearOrder(stringOrd.compare)

export const booleanOrd: Ord<boolean> = ord((a, b) => {
  if (a === b) return 0
  return a ? 1 : -1 // false < true
})

// ============================================================================
// Theorems
// ============================================================================

export function runOrderTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test numberPartialOrder
  results.push({ name: 'le_refl(5)', result: leRefl(numberPartialOrder, 5) })
  results.push({ name: 'le_trans(1,2,3)', result: leTrans(numberPartialOrder, 1, 2, 3) })
  results.push({ name: 'le_antisymm(5,5)', result: leAntisymm(numberPartialOrder, 5, 5) })
  results.push({ name: 'lt_irrefl(5)', result: ltIrrfl(numberPartialOrder, 5) })
  results.push({ name: 'lt_trans(1,2,3)', result: ltTrans(numberPartialOrder, 1, 2, 3) })
  results.push({ name: 'lt_asymm(1,2)', result: ltAsymm(numberPartialOrder, 1, 2) })

  // Test numberLinearOrder
  results.push({ name: 'tot(1,2)', result: tot(numberLinearOrder, 1, 2) })
  results.push({ name: 'tot(2,1)', result: tot(numberLinearOrder, 2, 1) })
  results.push({ name: 'tot(1,1)', result: tot(numberLinearOrder, 1, 1) })
  results.push({ name: 'trichotomy(1,2)', result: trichotomy(numberLinearOrder, 1, 2) })
  results.push({ name: 'trichotomy(2,2)', result: trichotomy(numberLinearOrder, 2, 2) })
  results.push({ name: 'trichotomy(3,2)', result: trichotomy(numberLinearOrder, 3, 2) })

  // Test min/max
  results.push({ name: 'min_le_left(1,2)', result: minLeLeft(numberOrd, 1, 2) })
  results.push({ name: 'min_le_right(1,2)', result: minLeRight(numberOrd, 1, 2) })
  results.push({ name: 'max_ge_left(1,2)', result: maxGeLeft(numberOrd, 1, 2) })
  results.push({ name: 'max_ge_right(1,2)', result: maxGeRight(numberOrd, 1, 2) })
  results.push({ name: 'min_comm(1,2)', result: minComm(numberOrd, 1, 2) })
  results.push({ name: 'max_comm(1,2)', result: maxComm(numberOrd, 1, 2) })
  results.push({ name: 'min_idem(5)', result: minIdem(numberOrd, 5) })
  results.push({ name: 'max_idem(5)', result: maxIdem(numberOrd, 5) })
  results.push({ name: 'min_assoc(1,2,3)', result: minAssoc(numberOrd, 1, 2, 3) })
  results.push({ name: 'max_assoc(1,2,3)', result: maxAssoc(numberOrd, 1, 2, 3) })

  // Test lattice
  results.push({ name: 'inf_le_left(1,2)', result: infLeLeft(numberLattice, 1, 2) })
  results.push({ name: 'inf_le_right(1,2)', result: infLeRight(numberLattice, 1, 2) })
  results.push({ name: 'le_sup_left(1,2)', result: leSupLeft(numberLattice, 1, 2) })
  results.push({ name: 'le_sup_right(1,2)', result: leSupRight(numberLattice, 1, 2) })
  results.push({ name: 'inf_comm(1,2)', result: infComm(numberLattice, 1, 2) })
  results.push({ name: 'sup_comm(1,2)', result: supComm(numberLattice, 1, 2) })
  results.push({ name: 'inf_assoc(1,2,3)', result: infAssoc(numberLattice, 1, 2, 3) })
  results.push({ name: 'sup_assoc(1,2,3)', result: supAssoc(numberLattice, 1, 2, 3) })
  results.push({ name: 'inf_idem(5)', result: infIdem(numberLattice, 5) })
  results.push({ name: 'sup_idem(5)', result: supIdem(numberLattice, 5) })
  results.push({ name: 'inf_absorb_sup(1,2)', result: infAbsorbSup(numberLattice, 1, 2) })
  results.push({ name: 'sup_absorb_inf(1,2)', result: supAbsorbInf(numberLattice, 1, 2) })

  return results
}
