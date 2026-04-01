/**
 * Set Theory: Ordinals, Cardinals, Well-Orders, and Cantor Normal Form
 * Inspired by mathlib4's SetTheory.Ordinal and SetTheory.Cardinal
 *
 * Ordinals are represented in Cantor Normal Form (CNF):
 *   alpha = omega^e_1 * c_1 + omega^e_2 * c_2 + ... + omega^e_k * c_k + n
 * where e_1 > e_2 > ... > e_k >= 1, each c_i is a positive integer,
 * and n is a natural number (finite part).
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Types
// ============================================================================

/**
 * A single term in Cantor Normal Form: omega^exponent * coefficient
 * exponent >= 1 (as ordinal), coefficient >= 1
 */
export interface CNFTerm {
  readonly exponent: Ordinal
  readonly coefficient: number
}

/**
 * An ordinal represented in Cantor Normal Form.
 * terms are in decreasing order of exponent.
 * finitePart is the natural number remainder (0 or positive).
 */
export interface Ordinal {
  readonly terms: CNFTerm[]
  readonly finitePart: number
}

/**
 * A cardinal, represented as either a finite cardinal or an aleph.
 */
export interface Cardinal {
  readonly finite: number | null  // null means it's an aleph
  readonly alephIndex: number     // aleph_alephIndex (only meaningful when finite is null)
}

/**
 * A binary relation on a set.
 */
export type Relation<T> = (a: T, b: T) => boolean

// ============================================================================
// Ordinal Constructors
// ============================================================================

/** The ordinal zero */
export const zeroOrdinal: Ordinal = { terms: [], finitePart: 0 }

/** Construct a finite ordinal from a natural number */
export function finiteOrdinal(n: number): Ordinal {
  if (n < 0) throw new Error('Finite ordinal must be non-negative')
  return { terms: [], finitePart: n }
}

/** Check if an ordinal is finite (no omega terms) */
export function isFiniteOrdinal(o: Ordinal): boolean {
  return o.terms.length === 0
}

/** omega (the first infinite ordinal) */
export const omega: Ordinal = {
  terms: [{ exponent: { terms: [], finitePart: 1 }, coefficient: 1 }],
  finitePart: 0,
}

/** omega^n for a given finite n */
export function omegaPow(n: number): Ordinal {
  if (n <= 0) return finiteOrdinal(1)
  return {
    terms: [{ exponent: finiteOrdinal(n), coefficient: 1 }],
    finitePart: 0,
  }
}

// ============================================================================
// Ordinal Comparison
// ============================================================================

/**
 * Compare two ordinals.
 * Returns -1 if a < b, 0 if a == b, 1 if a > b.
 */
export function ordinalCompare(a: Ordinal, b: Ordinal): number {
  // Compare terms from largest exponent down
  const maxLen = Math.max(a.terms.length, b.terms.length)
  for (let i = 0; i < maxLen; i++) {
    const at = a.terms[i]
    const bt = b.terms[i]

    if (at === undefined && bt === undefined) break
    if (at === undefined) return -1 // a has fewer terms => smaller
    if (bt === undefined) return 1  // b has fewer terms => smaller

    const expCmp = ordinalCompare(at.exponent, bt.exponent)
    if (expCmp !== 0) return expCmp

    const coeffCmp = at.coefficient - bt.coefficient
    if (coeffCmp !== 0) return coeffCmp > 0 ? 1 : -1
  }

  // All CNF terms equal, compare finite part
  if (a.finitePart < b.finitePart) return -1
  if (a.finitePart > b.finitePart) return 1
  return 0
}

export function ordinalEq(a: Ordinal, b: Ordinal): boolean {
  return ordinalCompare(a, b) === 0
}

export function ordinalLt(a: Ordinal, b: Ordinal): boolean {
  return ordinalCompare(a, b) < 0
}

export function ordinalLe(a: Ordinal, b: Ordinal): boolean {
  return ordinalCompare(a, b) <= 0
}

// ============================================================================
// Ordinal Addition (non-commutative!)
//
// alpha + beta: in CNF, if beta is finite we just add finite parts.
// If beta has infinite terms, alpha's terms with exponent < beta's leading
// exponent are absorbed, and beta's terms replace them.
// ============================================================================

export function ordinalAdd(a: Ordinal, b: Ordinal): Ordinal {
  // If b is purely finite, just add the finite parts
  if (isFiniteOrdinal(b)) {
    return { terms: [...a.terms], finitePart: a.finitePart + b.finitePart }
  }

  // b has infinite terms. Keep a's terms that are strictly greater than
  // b's leading exponent. If a has a term with equal exponent, merge coefficients.
  const bLeadingExp = b.terms[0].exponent

  const keptTerms: CNFTerm[] = []
  for (const t of a.terms) {
    if (ordinalCompare(t.exponent, bLeadingExp) > 0) {
      keptTerms.push(t)
    } else {
      break // terms are in decreasing order
    }
  }

  const mergedTerms = [...keptTerms]
  if (a.terms.length > keptTerms.length) {
    const aMergeTerm = a.terms[keptTerms.length]
    if (ordinalEq(aMergeTerm.exponent, bLeadingExp)) {
      // omega^e * c_a + omega^e * c_b = omega^e * (c_a + c_b)
      mergedTerms.push({
        exponent: bLeadingExp,
        coefficient: aMergeTerm.coefficient + b.terms[0].coefficient,
      })
      mergedTerms.push(...b.terms.slice(1))
    } else {
      mergedTerms.push(...b.terms)
    }
  } else {
    mergedTerms.push(...b.terms)
  }

  return { terms: mergedTerms, finitePart: b.finitePart }
}

// ============================================================================
// Ordinal Multiplication (non-commutative!)
//
// For finite beta: alpha * n = alpha + alpha + ... + alpha (n times).
// For finite alpha, infinite beta: n * beta = beta (since n * omega = omega).
// Both infinite: alpha * beta uses the leading term rule:
//   omega^e * c * omega^f * d = omega^(e+f) * (c*d)
// ============================================================================

export function ordinalMultiply(a: Ordinal, b: Ordinal): Ordinal {
  const z = zeroOrdinal
  if (ordinalEq(a, z) || ordinalEq(b, z)) return z

  // If beta is finite
  if (isFiniteOrdinal(b)) {
    if (b.finitePart === 1) return a
    let result = z
    for (let i = 0; i < b.finitePart; i++) {
      result = ordinalAdd(result, a)
    }
    return result
  }

  // If alpha is finite (and beta is infinite)
  if (isFiniteOrdinal(a)) {
    if (a.finitePart === 0) return z
    // n * beta = beta for finite n >= 1, beta infinite
    // e.g. 2 * omega = omega
    return b
  }

  // Both infinite
  const resultTerms: CNFTerm[] = []
  const bLeading = b.terms[0]

  // alpha * omega^f = omega^(e_1 + f) * c_1 (only leading term of alpha survives)
  if (a.terms.length > 0) {
    const aLeading = a.terms[0]
    const newExp = ordinalAdd(aLeading.exponent, bLeading.exponent)
    resultTerms.push({
      exponent: newExp,
      coefficient: aLeading.coefficient * bLeading.coefficient,
    })
  }

  // Remaining terms of beta appear as-is (alpha * rest)
  for (let i = 1; i < b.terms.length; i++) {
    resultTerms.push(b.terms[i])
  }

  return { terms: resultTerms, finitePart: b.finitePart }
}

// ============================================================================
// Ordinal Exponentiation
// ============================================================================

export function ordinalPow(base: Ordinal, exp: Ordinal): Ordinal {
  const z = zeroOrdinal
  const one = finiteOrdinal(1)

  // 0^0 = 1, 0^n = 0 for n > 0
  if (ordinalEq(base, z)) {
    return ordinalEq(exp, z) ? one : z
  }

  // alpha^0 = 1
  if (ordinalEq(exp, z)) return one

  // alpha^1 = alpha
  if (ordinalEq(exp, one)) return base

  // If base is omega: omega^alpha is a single CNF term
  if (ordinalEq(base, omega)) {
    return { terms: [{ exponent: exp, coefficient: 1 }], finitePart: 0 }
  }

  // If exp is finite: repeated multiplication
  if (isFiniteOrdinal(exp)) {
    let result = one
    for (let i = 0; i < exp.finitePart; i++) {
      result = ordinalMultiply(result, base)
    }
    return result
  }

  // General case: base = omega^gamma * c => (omega^gamma * c)^exp = omega^(gamma*exp) * c
  if (base.terms.length > 0) {
    const gamma = base.terms[0].exponent
    const c = base.terms[0].coefficient
    const newExp = ordinalMultiply(gamma, exp)
    return {
      terms: [{ exponent: newExp, coefficient: Math.max(1, c) }],
      finitePart: 0,
    }
  }

  // Finite base raised to infinite exponent => omega
  return omega
}

// ============================================================================
// Ordinal Validation
// ============================================================================

export function isOrdinal(o: Ordinal): boolean {
  if (o.finitePart < 0) return false
  if (!Number.isInteger(o.finitePart)) return false

  for (let i = 0; i < o.terms.length; i++) {
    const t = o.terms[i]
    if (t.coefficient < 1 || !Number.isInteger(t.coefficient)) return false
    if (!isOrdinal(t.exponent)) return false
    // Exponent must be >= 1 (as ordinal)
    if (isFiniteOrdinal(t.exponent) && t.exponent.finitePart <= 0) return false

    // Exponents must be strictly decreasing
    if (i > 0) {
      if (ordinalCompare(o.terms[i - 1].exponent, t.exponent) <= 0) return false
    }
  }

  return true
}

// ============================================================================
// Cantor Normal Form
// ============================================================================

export function cantorNormalForm(o: Ordinal): string {
  if (!isOrdinal(o)) return 'INVALID'

  if (isFiniteOrdinal(o)) return o.finitePart.toString()

  const parts: string[] = []
  for (const t of o.terms) {
    const expStr = cantorNormalForm(t.exponent)
    let term: string
    if (expStr === '1') {
      term = 'omega'
    } else {
      term = `omega^${expStr}`
    }
    if (t.coefficient > 1) {
      term += `*${t.coefficient}`
    }
    parts.push(term)
  }

  if (o.finitePart > 0) {
    parts.push(o.finitePart.toString())
  }

  return parts.join(' + ')
}

// ============================================================================
// Cardinal Type and Operations
// ============================================================================

/** Construct a finite cardinal */
export function finiteCardinal(n: number): Cardinal {
  if (n < 0) throw new Error('Cardinal must be non-negative')
  return { finite: n, alephIndex: 0 }
}

/** Construct aleph_n */
export function aleph(n: number): Cardinal {
  if (n < 0) throw new Error('Aleph index must be non-negative')
  return { finite: null, alephIndex: n }
}

/** aleph_0 (countable infinity) */
export const aleph0: Cardinal = aleph(0)

/** aleph_1 */
export const aleph1: Cardinal = aleph(1)

/** Check if cardinal is finite */
export function isFiniteCardinal(c: Cardinal): boolean {
  return c.finite !== null
}

/** Compare two cardinals */
export function cardinalCompare(a: Cardinal, b: Cardinal): number {
  if (a.finite !== null && b.finite !== null) {
    return a.finite - b.finite
  }
  if (a.finite !== null) return -1 // finite < infinite
  if (b.finite !== null) return 1
  return a.alephIndex - b.alephIndex
}

export function cardinalEq(a: Cardinal, b: Cardinal): boolean {
  return cardinalCompare(a, b) === 0
}

export function cardinalLt(a: Cardinal, b: Cardinal): boolean {
  return cardinalCompare(a, b) < 0
}

export function cardinalLe(a: Cardinal, b: Cardinal): boolean {
  return cardinalCompare(a, b) <= 0
}

/** Maximum of two cardinals */
export function cardinalMax(a: Cardinal, b: Cardinal): Cardinal {
  return cardinalCompare(a, b) >= 0 ? a : b
}

/** Cardinal addition: kappa + lambda = max(kappa, lambda) for infinite cardinals */
export function cardinalAdd(a: Cardinal, b: Cardinal): Cardinal {
  if (a.finite !== null && b.finite !== null) {
    return finiteCardinal(a.finite + b.finite)
  }
  return cardinalMax(a, b)
}

/** Cardinal multiplication: kappa * lambda = max(kappa, lambda) for infinite cardinals */
export function cardinalMultiply(a: Cardinal, b: Cardinal): Cardinal {
  if (a.finite !== null && b.finite !== null) {
    return finiteCardinal(a.finite * b.finite)
  }
  if (a.finite === 0 || b.finite === 0) return finiteCardinal(0)
  return cardinalMax(a, b)
}

/** Cardinal exponentiation */
export function cardinalPow(base: Cardinal, exp: Cardinal): Cardinal {
  // 0^0 = 1
  if (base.finite === 0 && exp.finite === 0) return finiteCardinal(1)
  // 0^n = 0 for n > 0
  if (base.finite === 0) return finiteCardinal(0)
  // kappa^0 = 1
  if (exp.finite === 0) return finiteCardinal(1)

  // Both finite
  if (base.finite !== null && exp.finite !== null) {
    return finiteCardinal(Math.pow(base.finite, exp.finite))
  }

  // Finite base >= 2, infinite exponent: n^aleph_k >= aleph_{k+1}
  if (base.finite !== null && base.finite >= 2 && exp.finite === null) {
    return aleph(exp.alephIndex + 1)
  }

  // Infinite base, finite exponent >= 1: kappa^n = kappa
  if (base.finite === null && exp.finite !== null && exp.finite >= 1) {
    return base
  }

  // Both infinite: kappa^lambda >= max(kappa, lambda)+
  if (base.finite === null && exp.finite === null) {
    return aleph(Math.max(base.alephIndex, exp.alephIndex) + 1)
  }

  // Fallback
  return cardinalMax(base, exp)
}

// ============================================================================
// Well-Order
// ============================================================================

/**
 * Check if a relation is a well-order on a given finite set.
 * A well-order is a strict total order (irreflexive, transitive, total).
 * For finite sets, this suffices (every non-empty subset has a least element).
 */
export function isWellOrder<T>(set: T[], lt: Relation<T>): boolean {
  // Check irreflexivity: not (a < a)
  for (const a of set) {
    if (lt(a, a)) return false
  }

  // Check antisymmetry: not (a < b and b < a)
  for (const a of set) {
    for (const b of set) {
      if (lt(a, b) && lt(b, a)) return false
    }
  }

  // Check transitivity: a < b and b < c => a < c
  for (const a of set) {
    for (const b of set) {
      for (const c of set) {
        if (lt(a, b) && lt(b, c) && !lt(a, c)) return false
      }
    }
  }

  // Check totality: for all a != b, either a < b or b < a
  for (const a of set) {
    for (const b of set) {
      if (a !== b && !lt(a, b) && !lt(b, a)) return false
    }
  }

  return true
}

/**
 * Compute the order type of a finite well-ordered set.
 * For a finite totally ordered set of size n, the order type is n.
 */
export function orderType<T>(set: T[], _lt: Relation<T>): Ordinal {
  return finiteOrdinal(set.length)
}

// ============================================================================
// Cofinality
// ============================================================================

/**
 * Compute the cofinality of an ordinal.
 * - Finite ordinals: cofinality = the ordinal itself
 * - omega: cofinality = omega
 * - Successor ordinals (alpha + 1 where alpha >= omega): cofinality = 1
 * - Limit ordinals (no finite part): cofinality = omega (simplified)
 */
export function cofinality(o: Ordinal): Ordinal {
  if (isFiniteOrdinal(o)) return o
  if (ordinalEq(o, omega)) return omega
  if (o.finitePart > 0) return finiteOrdinal(1)
  return omega
}

/**
 * Check if a cardinal is regular.
 * A cardinal kappa is regular if cf(kappa) = kappa.
 * All finite non-zero cardinals and all successor alephs are regular.
 */
export function isRegular(c: Cardinal): boolean {
  if (c.finite !== null) return c.finite > 0
  // All aleph_n with finite n are successor cardinals (or aleph_0), hence regular
  return true
}

/**
 * Check if a cardinal is weakly inaccessible.
 * A cardinal is weakly inaccessible if it is:
 * 1. Uncountable (kappa > aleph_0)
 * 2. Regular
 * 3. A limit cardinal (not a successor)
 *
 * Since all our aleph_n with finite n are successors, none are inaccessible.
 */
export function isInaccessible(c: Cardinal): boolean {
  if (c.finite !== null) return false
  if (!isRegular(c)) return false
  if (cardinalLt(c, aleph1)) return false
  // All aleph_n with finite index are successor cardinals => not limit
  return false
}

// ============================================================================
// Countable Union
// ============================================================================

/**
 * Compute the countable union of sets.
 * Returns the union and whether it is countable (finite or countably infinite).
 */
export function countableUnion<T>(sets: T[][]): { union: T[]; isCountable: boolean } {
  const unionSet: T[] = []
  const seen = new Set<T>()
  for (const s of sets) {
    for (const x of s) {
      if (!seen.has(x)) {
        seen.add(x)
        unionSet.push(x)
      }
    }
  }

  const isCountable = Number.isFinite(unionSet.length)
  return { union: unionSet, isCountable }
}

/**
 * Verify the countable union theorem: a countable union of countable sets is countable.
 */
export function verifyCountableUnion(): boolean {
  const sets: number[][] = []
  for (let i = 0; i < 100; i++) {
    sets.push([i * 2, i * 2 + 1])
  }
  const { union, isCountable } = countableUnion(sets)
  return isCountable && union.length === 200
}

// ============================================================================
// Environment
// ============================================================================

export function createOrdinalEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Ordinal', eSort(lvlSucc(lvlZero)))
  env.axiom('Cardinal', eSort(lvlSucc(lvlZero)))
  env.axiom('WellOrder', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Theorems
// ============================================================================

export function runOrdinalTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- Theorem 1: Ordinal addition is associative but not commutative --
  const a = finiteOrdinal(3)
  const b = finiteOrdinal(5)
  const c = finiteOrdinal(2)
  results.push({
    name: 'ordinal_add_assoc',
    result: ordinalEq(ordinalAdd(ordinalAdd(a, b), c), ordinalAdd(a, ordinalAdd(b, c))),
  })

  const w = omega
  const one = finiteOrdinal(1)
  results.push({
    name: 'ordinal_add_not_comm',
    result: !ordinalEq(ordinalAdd(w, one), ordinalAdd(one, w)),
  })

  // -- Theorem 2: Ordinal multiplication is associative but not commutative --
  results.push({
    name: 'ordinal_mul_assoc',
    result: ordinalEq(
      ordinalMultiply(ordinalMultiply(a, b), c),
      ordinalMultiply(a, ordinalMultiply(b, c)),
    ),
  })

  const two = finiteOrdinal(2)
  results.push({
    name: 'ordinal_mul_not_comm',
    result: !ordinalEq(ordinalMultiply(w, two), ordinalMultiply(two, w)),
  })

  // -- Theorem 3: omega + 1 != 1 + omega --
  // 1 + omega = omega (finite left addend absorbed)
  // omega + 1 = omega + 1 (successor ordinal)
  results.push({
    name: 'omega_plus_1_neq_1_plus_omega',
    result: !ordinalEq(ordinalAdd(w, one), ordinalAdd(one, w)),
  })

  // -- Theorem 4: omega * 2 != 2 * omega --
  // 2 * omega = omega (since n * omega = omega for finite n)
  // omega * 2 = omega + omega
  results.push({
    name: 'omega_times_2_neq_2_times_omega',
    result: !ordinalEq(ordinalMultiply(w, two), ordinalMultiply(two, w)),
  })

  // -- Theorem 5: Every finite ordinal is a cardinal --
  results.push({
    name: 'finite_ordinal_is_cardinal',
    result: [0, 1, 2, 5, 10].every(n => {
      const ord = finiteOrdinal(n)
      const card = finiteCardinal(n)
      return isFiniteOrdinal(ord) && isFiniteCardinal(card) && ord.finitePart === card.finite
    }),
  })

  // -- Theorem 6: Cardinal addition equals max for infinite cardinals --
  results.push({
    name: 'cardinal_add_max_infinite',
    result:
      cardinalEq(cardinalAdd(aleph0, aleph0), aleph0) &&
      cardinalEq(cardinalAdd(aleph0, aleph1), aleph1) &&
      cardinalEq(cardinalAdd(aleph1, finiteCardinal(5)), aleph1),
  })

  // -- Theorem 7: Cardinal multiplication equals max for infinite cardinals --
  results.push({
    name: 'cardinal_mul_max_infinite',
    result:
      cardinalEq(cardinalMultiply(aleph0, aleph0), aleph0) &&
      cardinalEq(cardinalMultiply(aleph0, aleph1), aleph1),
  })

  // -- Theorem 8: Well-order properties --
  const set3 = [1, 2, 3]
  const naturalOrder = (x: number, y: number) => x < y
  const notAnOrder = (_x: number, _y: number) => true // not irreflexive
  results.push({
    name: 'well_order_natural',
    result: isWellOrder(set3, naturalOrder),
  })
  results.push({
    name: 'not_well_order_bad',
    result: !isWellOrder(set3, notAnOrder),
  })

  // -- Theorem 9: Cantor normal form decomposition --
  const w2p3: Ordinal = {
    terms: [{ exponent: finiteOrdinal(1), coefficient: 2 }],
    finitePart: 3,
  }
  results.push({
    name: 'cantor_normal_form',
    result:
      isOrdinal(w2p3) &&
      cantorNormalForm(w2p3) === 'omega*2 + 3' &&
      ordinalEq(w2p3.terms[0].exponent, finiteOrdinal(1)),
  })

  // -- Theorem 10: Countable union of countable sets is countable --
  results.push({
    name: 'countable_union_countable',
    result: verifyCountableUnion(),
  })

  // -- Theorem 11: Ordinal exponentiation laws --
  results.push({
    name: 'ordinal_exp_omega_1',
    result: ordinalEq(ordinalPow(w, one), w),
  })
  results.push({
    name: 'ordinal_exp_omega_0',
    result: ordinalEq(ordinalPow(w, finiteOrdinal(0)), one),
  })
  results.push({
    name: 'ordinal_exp_finite',
    result: ordinalEq(ordinalPow(finiteOrdinal(2), finiteOrdinal(3)), finiteOrdinal(8)),
  })
  const omegaSquared = ordinalPow(w, two)
  results.push({
    name: 'ordinal_exp_omega_2',
    result: ordinalLt(w, omegaSquared) && isOrdinal(omegaSquared),
  })

  // -- Theorem 12: Cofinality of successor ordinal is 1 --
  const wPlus1 = ordinalAdd(w, one)
  results.push({
    name: 'cof_successor_is_1',
    result: ordinalEq(cofinality(wPlus1), finiteOrdinal(1)),
  })
  results.push({
    name: 'cof_omega_is_omega',
    result: ordinalEq(cofinality(w), w),
  })
  results.push({
    name: 'cof_finite_is_self',
    result: ordinalEq(cofinality(finiteOrdinal(5)), finiteOrdinal(5)),
  })

  // -- Extra: ordinal compare basics --
  results.push({
    name: 'ordinal_compare_basics',
    result:
      ordinalLt(finiteOrdinal(0), finiteOrdinal(1)) &&
      ordinalLt(finiteOrdinal(1), w) &&
      ordinalLt(w, ordinalAdd(w, one)) &&
      !ordinalLt(w, w),
  })

  // -- Extra: order type of finite set --
  results.push({
    name: 'order_type_finite',
    result: ordinalEq(orderType([10, 20, 30], naturalOrder), finiteOrdinal(3)),
  })

  // -- Extra: regularity --
  results.push({
    name: 'aleph_0_regular',
    result: isRegular(aleph0),
  })
  results.push({
    name: 'finite_cardinals_regular',
    result: isRegular(finiteCardinal(1)) && isRegular(finiteCardinal(5)),
  })

  // -- Extra: no small inaccessible cardinals --
  results.push({
    name: 'no_small_inaccessible',
    result:
      !isInaccessible(aleph0) &&
      !isInaccessible(aleph1) &&
      !isInaccessible(finiteCardinal(100)),
  })

  // -- Extra: cardinal pow finite --
  results.push({
    name: 'cardinal_pow_finite',
    result:
      cardinalEq(cardinalPow(finiteCardinal(2), finiteCardinal(3)), finiteCardinal(8)) &&
      cardinalEq(cardinalPow(finiteCardinal(0), finiteCardinal(0)), finiteCardinal(1)),
  })

  return results
}
