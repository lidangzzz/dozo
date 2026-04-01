/**
 * Set Theory: Ordinal Arithmetic
 * Ordinal addition, multiplication, exponentiation in Cantor Normal Form
 * Inspired by mathlib4's SetTheory.OrdinalArithmetic
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export interface CNFTerm {
  readonly exponent: Ordinal
  readonly coefficient: number
}

export interface Ordinal {
  readonly terms: CNFTerm[]
  readonly finitePart: number
}

export const zeroOrdinal: Ordinal = { terms: [], finitePart: 0 }
export const oneOrdinal: Ordinal = { terms: [], finitePart: 1 }

export function finiteOrdinal(n: number): Ordinal {
  if (n < 0) throw new Error('Finite ordinal must be non-negative')
  return { terms: [], finitePart: n }
}

export function isFiniteOrdinal(o: Ordinal): boolean {
  return o.terms.length === 0
}

export const omega: Ordinal = {
  terms: [{ exponent: finiteOrdinal(1), coefficient: 1 }],
  finitePart: 0,
}

export function omegaPow(n: number): Ordinal {
  if (n <= 0) return finiteOrdinal(1)
  return { terms: [{ exponent: finiteOrdinal(n), coefficient: 1 }], finitePart: 0 }
}

export function ordinalCompare(a: Ordinal, b: Ordinal): number {
  const maxLen = Math.max(a.terms.length, b.terms.length)
  for (let i = 0; i < maxLen; i++) {
    const at = a.terms[i]
    const bt = b.terms[i]
    if (at === undefined && bt === undefined) break
    if (at === undefined) return -1
    if (bt === undefined) return 1
    const expCmp = ordinalCompare(at.exponent, bt.exponent)
    if (expCmp !== 0) return expCmp
    if (at.coefficient !== bt.coefficient) {
      return at.coefficient > bt.coefficient ? 1 : -1
    }
  }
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

export function ordinalGt(a: Ordinal, b: Ordinal): boolean {
  return ordinalCompare(a, b) > 0
}

export function ordinalGe(a: Ordinal, b: Ordinal): boolean {
  return ordinalCompare(a, b) >= 0
}

export function ordinalAdd(a: Ordinal, b: Ordinal): Ordinal {
  if (isFiniteOrdinal(b)) {
    return { terms: [...a.terms], finitePart: a.finitePart + b.finitePart }
  }
  const bLeadingExp = b.terms[0].exponent
  const keptTerms: CNFTerm[] = []
  for (const t of a.terms) {
    if (ordinalCompare(t.exponent, bLeadingExp) > 0) {
      keptTerms.push(t)
    } else {
      break
    }
  }
  const resultTerms = [...keptTerms]
  if (a.terms.length > keptTerms.length) {
    const aMergeTerm = a.terms[keptTerms.length]!
    if (ordinalCompare(aMergeTerm.exponent, bLeadingExp) === 0) {
      resultTerms.push({
        exponent: bLeadingExp,
        coefficient: aMergeTerm.coefficient + b.terms[0].coefficient,
      })
      resultTerms.push(...b.terms.slice(1))
    } else {
      resultTerms.push(...b.terms)
    }
  } else {
    resultTerms.push(...b.terms)
  }
  return { terms: resultTerms, finitePart: b.finitePart }
}

export function ordinalSubtract(a: Ordinal, b: Ordinal): Ordinal | null {
  if (isFiniteOrdinal(a) && isFiniteOrdinal(b)) {
    if (a.finitePart >= b.finitePart) {
      return finiteOrdinal(a.finitePart - b.finitePart)
    }
    return null
  }
  if (isFiniteOrdinal(b) && !isFiniteOrdinal(a)) {
    if (a.finitePart >= b.finitePart) {
      return { terms: [...a.terms], finitePart: a.finitePart - b.finitePart }
    }
  }
  return null
}

export function ordinalMultiply(a: Ordinal, b: Ordinal): Ordinal {
  if (ordinalEq(a, zeroOrdinal) || ordinalEq(b, zeroOrdinal)) return zeroOrdinal
  if (isFiniteOrdinal(b)) {
    if (b.finitePart === 1) return a
    if (b.finitePart === 0) return zeroOrdinal
    let result = zeroOrdinal
    for (let i = 0; i < b.finitePart; i++) {
      result = ordinalAdd(result, a)
    }
    return result
  }
  if (isFiniteOrdinal(a)) {
    if (a.finitePart === 0) return zeroOrdinal
    return b
  }
  const resultTerms: CNFTerm[] = []
  const bLeading = b.terms[0]
  if (a.terms.length > 0) {
    const aLeading = a.terms[0]
    const newExp = ordinalAdd(aLeading.exponent, bLeading.exponent)
    resultTerms.push({
      exponent: newExp,
      coefficient: aLeading.coefficient * bLeading.coefficient,
    })
  }
  for (let i = 1; i < b.terms.length; i++) {
    resultTerms.push(b.terms[i])
  }
  return { terms: resultTerms, finitePart: b.finitePart }
}

export function ordinalPow(base: Ordinal, exp: Ordinal): Ordinal {
  const z = zeroOrdinal
  const one = oneOrdinal
  if (ordinalEq(base, z)) {
    return ordinalEq(exp, z) ? one : z
  }
  if (ordinalEq(exp, z)) return one
  if (ordinalEq(base, omega)) {
    return { terms: [{ exponent: exp, coefficient: 1 }], finitePart: 0 }
  }
  if (isFiniteOrdinal(exp)) {
    let result = one
    for (let i = 0; i < exp.finitePart; i++) {
      result = ordinalMultiply(result, base)
    }
    return result
  }
  if (base.terms.length > 0) {
    const gamma = base.terms[0].exponent
    const c = base.terms[0].coefficient
    const newExp = ordinalMultiply(gamma, exp)
    return { terms: [{ exponent: newExp, coefficient: Math.max(1, c) }], finitePart: 0 }
  }
  return omega
}

export function ordinalLogOmega(o: Ordinal): Ordinal {
  if (isFiniteOrdinal(o)) return zeroOrdinal
  if (o.terms.length > 0) return o.terms[0].exponent
  return zeroOrdinal
}

export function cantorNormalForm(o: Ordinal): string {
  if (isFiniteOrdinal(o)) return o.finitePart.toString()
  const parts: string[] = []
  for (const t of o.terms) {
    const expStr = cantorNormalForm(t.exponent)
    let term = expStr === '1' ? 'omega' : `omega^${expStr}`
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

export function isOrdinal(o: Ordinal): boolean {
  if (o.finitePart < 0 || !Number.isInteger(o.finitePart)) return false
  for (let i = 0; i < o.terms.length; i++) {
    const t = o.terms[i]
    if (t.coefficient < 1 || !Number.isInteger(t.coefficient)) return false
    if (!isOrdinal(t.exponent)) return false
    if (isFiniteOrdinal(t.exponent) && t.exponent.finitePart <= 0) return false
    if (i > 0) {
      if (ordinalCompare(o.terms[i - 1].exponent, t.exponent) <= 0) return false
    }
  }
  return true
}

export function ordinalAddAssociative(a: Ordinal, b: Ordinal, c: Ordinal): boolean {
  return ordinalEq(ordinalAdd(ordinalAdd(a, b), c), ordinalAdd(a, ordinalAdd(b, c)))
}

export function ordinalMulAssociative(a: Ordinal, b: Ordinal, c: Ordinal): boolean {
  return ordinalEq(ordinalMultiply(ordinalMultiply(a, b), c), ordinalMultiply(a, ordinalMultiply(b, c)))
}

export function ordinalLeftDistributive(a: Ordinal, b: Ordinal, c: Ordinal): boolean {
  return ordinalEq(
    ordinalMultiply(a, ordinalAdd(b, c)),
    ordinalAdd(ordinalMultiply(a, b), ordinalMultiply(a, c))
  )
}

export function ordinalAddNotCommutative(): boolean {
  return !ordinalEq(ordinalAdd(omega, oneOrdinal), ordinalAdd(oneOrdinal, omega))
}

export function ordinalMulNotCommutative(): boolean {
  return !ordinalEq(ordinalMultiply(omega, finiteOrdinal(2)), ordinalMultiply(finiteOrdinal(2), omega))
}

export function createOrdinalArithmeticEnv(): Environment {
  const env = Environment.empty()
  env.axiom('OrdinalArithmetic', eSort(lvlSucc(lvlZero)))
  env.axiom('CantorNormalForm', eSort(lvlSucc(lvlZero)))
  env.axiom('OrdinalAddition', eSort(lvlSucc(lvlZero)))
  env.axiom('OrdinalMultiplication', eSort(lvlSucc(lvlZero)))
  env.axiom('OrdinalExponentiation', eSort(lvlSucc(lvlZero)))
  return env
}

export function runOrdinalArithmeticTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const one = oneOrdinal
  const two = finiteOrdinal(2)
  const three = finiteOrdinal(3)
  const five = finiteOrdinal(5)
  const w = omega

  results.push({
    name: 'ordinal_add_associative_finite',
    result: ordinalAddAssociative(three, five, two)
  })
  results.push({
    name: 'ordinal_add_associative_infinite',
    result: ordinalAddAssociative(w, one, two)
  })
  results.push({
    name: 'ordinal_add_not_commutative',
    result: ordinalAddNotCommutative()
  })
  results.push({
    name: 'omega_plus_1_vs_1_plus_omega',
    result: !ordinalEq(ordinalAdd(w, one), ordinalAdd(one, w))
      && ordinalEq(ordinalAdd(one, w), w)
  })
  results.push({
    name: 'ordinal_mul_associative',
    result: ordinalMulAssociative(three, five, two)
  })
  results.push({
    name: 'ordinal_mul_not_commutative',
    result: ordinalMulNotCommutative()
  })
  results.push({
    name: 'omega_times_2_vs_2_times_omega',
    result: !ordinalEq(ordinalMultiply(w, two), ordinalMultiply(two, w))
      && ordinalEq(ordinalMultiply(two, w), w)
  })
  results.push({
    name: 'ordinal_left_distributive',
    result: ordinalLeftDistributive(three, two, five)
  })
  results.push({
    name: 'ordinal_exp_zero',
    result: ordinalEq(ordinalPow(w, zeroOrdinal), one)
  })
  results.push({
    name: 'ordinal_exp_one',
    result: ordinalEq(ordinalPow(w, one), w)
  })
  results.push({
    name: 'ordinal_exp_finite',
    result: ordinalEq(ordinalPow(finiteOrdinal(2), finiteOrdinal(3)), finiteOrdinal(8))
  })
  const omegaSquared = ordinalPow(w, two)
  results.push({
    name: 'ordinal_exp_omega_2',
    result: ordinalLt(w, omegaSquared) && isOrdinal(omegaSquared)
  })
  results.push({
    name: 'ordinal_compare_basics',
    result:
      ordinalLt(finiteOrdinal(0), finiteOrdinal(1)) &&
      ordinalLt(finiteOrdinal(1), w) &&
      ordinalLt(w, ordinalAdd(w, one)) &&
      !ordinalLt(w, w)
  })
  const w2p3: Ordinal = { terms: [{ exponent: finiteOrdinal(1), coefficient: 2 }], finitePart: 3 }
  results.push({
    name: 'cantor_normal_form',
    result: isOrdinal(w2p3) && cantorNormalForm(w2p3) === 'omega*2 + 3'
  })
  results.push({
    name: 'ordinal_log_omega',
    result: ordinalEq(ordinalLogOmega(w), finiteOrdinal(1))
      && ordinalEq(ordinalLogOmega(finiteOrdinal(5)), zeroOrdinal)
  })

  return results
}
