/**
 * Ring Theory: Localization
 * Inspired by mathlib4's RingTheory.Localization.*
 *
 * This module implements:
 * - Localization of a commutative ring at a multiplicative subset
 * - Fraction arithmetic (numerator/denominator pairs)
 * - Localization as a ring homomorphism
 * - Fraction field construction for integral domains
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

export function createLocalizationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LocalizedRing', eSort(lvlSucc(lvlZero)))
  env.axiom('LocalizationMap', eSort(lvlSucc(lvlZero)))
  env.axiom('FractionField', eSort(lvlSucc(lvlZero)))
  env.axiom('IsUnit', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Localized Element Type
// ============================================================================

/**
 * An element of a localized ring, represented as a numerator/denominator pair.
 * Denominator must be in the multiplicative subset (typically non-zero).
 */
export interface LocalizedElement {
  numerator: number
  denominator: number
}

// ============================================================================
// Helper Functions
// ============================================================================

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

function modOp(a: number, n: number): number {
  return ((a % n) + n) % n
}

// ============================================================================
// Localized Element Construction
// ============================================================================

/**
 * Create a localized element with automatic normalization.
 * Reduces the fraction by the gcd and ensures denominator > 0.
 */
export function localizedElement(num: number, den: number, modulus?: number): LocalizedElement {
  const n = modulus ?? 0

  if (n > 0) {
    // Work in Z/nZ
    const d = modOp(den, n)
    if (d === 0) throw new Error('Denominator cannot be zero in localization')
    const numerator = modOp(num, n)
    const g = gcd(numerator, d)
    const gInv = modInverse(g, n)
    if (gInv !== null) {
      return {
        numerator: modOp(numerator * gInv, n),
        denominator: modOp(d * gInv, n)
      }
    }
    return { numerator, denominator: d }
  }

  // Integer arithmetic
  if (den === 0) throw new Error('Denominator cannot be zero')
  const sign = den < 0 ? -1 : 1
  const absNum = Object.is(num * sign, -0) ? 0 : num * sign
  const absDen = Math.abs(den)
  const g = gcd(absNum, absDen)
  if (g === 0) return { numerator: 0, denominator: 1 }
  return {
    numerator: absNum / g,
    denominator: absDen / g
  }
}

function modInverse(a: number, n: number): number | null {
  const aMod = modOp(a, n)
  if (aMod === 0) return null
  for (let i = 1; i < n; i++) {
    if ((aMod * i) % n === 1) return i
  }
  return null
}

/**
 * Create a localized element from a ring element (i.e., with denominator 1).
 */
export function localizeFromRing(a: number, modulus?: number): LocalizedElement {
  return localizedElement(a, 1, modulus)
}

// ============================================================================
// Localized Element Arithmetic
// ============================================================================

/**
 * Add two localized elements.
 */
export function localizeAdd(
  a: LocalizedElement,
  b: LocalizedElement,
  modulus?: number
): LocalizedElement {
  const n = modulus ?? 0
  const num = a.numerator * b.denominator + b.numerator * a.denominator
  const den = a.denominator * b.denominator
  return localizedElement(num, den, n)
}

/**
 * Multiply two localized elements.
 */
export function localizeMul(
  a: LocalizedElement,
  b: LocalizedElement,
  modulus?: number
): LocalizedElement {
  const n = modulus ?? 0
  const num = a.numerator * b.numerator
  const den = a.denominator * b.denominator
  return localizedElement(num, den, n)
}

/**
 * Negate a localized element.
 */
export function localizeNeg(a: LocalizedElement, modulus?: number): LocalizedElement {
  const n = modulus ?? 0
  if (n > 0) {
    return localizedElement(n - modOp(a.numerator, n), a.denominator, n)
  }
  return localizedElement(-a.numerator, a.denominator, n)
}

/**
 * Subtract two localized elements.
 */
export function localizeSub(
  a: LocalizedElement,
  b: LocalizedElement,
  modulus?: number
): LocalizedElement {
  return localizeAdd(a, localizeNeg(b, modulus), modulus)
}

/**
 * Compute the multiplicative inverse of a localized element.
 */
export function localizeInv(a: LocalizedElement, modulus?: number): LocalizedElement | null {
  const n = modulus ?? 0
  if (n > 0) {
    if (modOp(a.numerator, n) === 0) return null
    return localizedElement(a.denominator, a.numerator, n)
  }
  if (a.numerator === 0) return null
  return localizedElement(a.denominator, a.numerator, n)
}

// ============================================================================
// Localized Element Comparison
// ============================================================================

/**
 * Check if two localized elements are equal.
 */
export function localizeEq(
  a: LocalizedElement,
  b: LocalizedElement,
  modulus?: number
): boolean {
  const n = modulus ?? 0
  if (n > 0) {
    const na = a.numerator * b.denominator
    const nb = b.numerator * a.denominator
    return modOp(na - nb, n) === 0
  }
  // Cross multiply
  return a.numerator * b.denominator === b.numerator * a.denominator
}

// ============================================================================
// Unit Checking
// ============================================================================

/**
 * Check if a ring element is a unit in the localized ring.
 */
export function isUnit(a: number, modulus: number): boolean {
  if (modulus <= 1) return false
  const aMod = modOp(a, modulus)
  if (aMod === 0) return false
  const inv = modInverse(aMod, modulus)
  return inv !== null
}

// ============================================================================
// Norm / Valuation
// ============================================================================

/**
 * Compute a simple norm of a localized element (numerator * denominator).
 * Useful for sorting and comparing.
 */
export function localizeNorm(a: LocalizedElement): number {
  return Math.abs(a.numerator * a.denominator)
}

// ============================================================================
// Fraction Field
// ============================================================================

/**
 * Create the fraction field of Z/nZ (if n is prime, this is Z/nZ itself).
 * Returns all elements of the fraction field as numerator/denominator pairs.
 */
export function fractionField(modulus: number): LocalizedElement[] {
  if (modulus <= 1) return []
  const elements: LocalizedElement[] = []
  const seen = new Set<number>()

  for (let num = 0; num < modulus; num++) {
    for (let den = 1; den < modulus; den++) {
      const denInv = modInverse(den, modulus)
      if (denInv === null) continue // den is not a unit
      const canonical = modOp(num * denInv, modulus)
      if (!seen.has(canonical)) {
        seen.add(canonical)
        elements.push(localizedElement(canonical, 1, modulus))
      }
    }
  }

  return elements
}

/**
 * Construct rational numbers from integers: n -> n/1.
 * Returns the canonical injection Z -> Q.
 */
export function rationalsFromInts(n: number): LocalizedElement {
  return localizedElement(n, 1)
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runLocalizationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Basic localized element creation
  {
    const el = localizedElement(6, 4)
    results.push({
      name: 'localized_element_reduction',
      result: el.numerator === 3 && el.denominator === 2
    })
  }

  // 2. Negative denominator normalization
  {
    const el = localizedElement(3, -4)
    results.push({
      name: 'negative_denominator',
      result: el.numerator === -3 && el.denominator === 4
    })
  }

  // 3. Zero element
  {
    const el = localizedElement(0, 5)
    results.push({
      name: 'zero_element',
      result: el.numerator === 0 && el.denominator === 1
    })
  }

  // 4. Addition of fractions: 1/2 + 1/3 = 5/6
  {
    const a = localizedElement(1, 2)
    const b = localizedElement(1, 3)
    const sum = localizeAdd(a, b)
    results.push({
      name: 'add_fractions',
      result: sum.numerator === 5 && sum.denominator === 6
    })
  }

  // 5. Multiplication of fractions: 2/3 * 3/4 = 1/2
  {
    const a = localizedElement(2, 3)
    const b = localizedElement(3, 4)
    const prod = localizeMul(a, b)
    results.push({
      name: 'mul_fractions',
      result: prod.numerator === 1 && prod.denominator === 2
    })
  }

  // 6. Negation: -(3/4) = -3/4
  {
    const a = localizedElement(3, 4)
    const neg = localizeNeg(a)
    results.push({
      name: 'neg_fraction',
      result: neg.numerator === -3 && neg.denominator === 4
    })
  }

  // 7. Subtraction: 3/4 - 1/4 = 1/2
  {
    const a = localizedElement(3, 4)
    const b = localizedElement(1, 4)
    const diff = localizeSub(a, b)
    results.push({
      name: 'sub_fractions',
      result: diff.numerator === 1 && diff.denominator === 2
    })
  }

  // 8. Inverse: (3/4)^(-1) = 4/3
  {
    const a = localizedElement(3, 4)
    const inv = localizeInv(a)
    results.push({
      name: 'inv_fraction',
      result: inv !== null && inv.numerator === 4 && inv.denominator === 3
    })
  }

  // 9. Zero has no inverse
  {
    const zero = localizedElement(0, 1)
    const inv = localizeInv(zero)
    results.push({
      name: 'zero_no_inverse',
      result: inv === null
    })
  }

  // 10. Equality: 2/4 = 1/2
  {
    const a = localizedElement(2, 4)
    const b = localizedElement(1, 2)
    results.push({
      name: 'fraction_equality',
      result: localizeEq(a, b)
    })
  }

  // 11. Inequality: 1/2 != 1/3
  {
    const a = localizedElement(1, 2)
    const b = localizedElement(1, 3)
    results.push({
      name: 'fraction_inequality',
      result: !localizeEq(a, b)
    })
  }

  // 12. localizeFromRing: n -> n/1
  {
    const el = localizeFromRing(5)
    results.push({
      name: 'localize_from_ring',
      result: el.numerator === 5 && el.denominator === 1
    })
  }

  // 13. isUnit: 3 is a unit in Z/7Z
  {
    results.push({
      name: 'is_unit_3_z7',
      result: isUnit(3, 7) === true
    })
  }

  // 14. Not a unit: 2 is not a unit in Z/4Z (gcd(2,4)=2)
  {
    results.push({
      name: 'not_unit_2_z4',
      result: isUnit(2, 4) === false
    })
  }

  // 15. 1 is always a unit
  {
    results.push({
      name: 'one_is_unit',
      result: isUnit(1, 7) === true && isUnit(1, 12) === true
    })
  }

  // 16. 0 is never a unit
  {
    results.push({
      name: 'zero_not_unit',
      result: isUnit(0, 7) === false && isUnit(0, 12) === false
    })
  }

  // 17. Fraction field of Z/5Z (prime, so fraction field = Z/5Z itself, 5 elements)
  {
    const ff = fractionField(5)
    results.push({
      name: 'fraction_field_z5_size',
      result: ff.length === 5
    })
  }

  // 18. Rationals from ints
  {
    const r = rationalsFromInts(7)
    results.push({
      name: 'rationals_from_ints',
      result: r.numerator === 7 && r.denominator === 1
    })
  }

  // 19. Addition over Z/5Z
  {
    const a = localizedElement(1, 2, 5)
    const b = localizedElement(1, 3, 5)
    const sum = localizeAdd(a, b, 5)
    // 1/2 + 1/3 = 5/6 = 0/1 mod 5 since 6 ≡ 1 mod 5, 5 ≡ 0 mod 5 => 0/1
    results.push({
      name: 'add_fractions_mod5',
      result: sum.numerator === 0 && sum.denominator === 1
    })
  }

  // 20. Multiplication over Z/5Z
  {
    const a = localizedElement(2, 3, 5)
    const b = localizedElement(3, 4, 5)
    const prod = localizeMul(a, b, 5)
    // (2*3)/(3*4) = 6/12 = 1/2 mod 5
    results.push({
      name: 'mul_fractions_mod5',
      result: prod.numerator === 1 && prod.denominator === 2
    })
  }

  // 21. Equality over Z/5Z
  {
    const a = localizedElement(2, 4, 5)
    const b = localizedElement(3, 6, 5)
    results.push({
      name: 'equality_mod5',
      result: localizeEq(a, b, 5)
    })
  }

  // 22. Localize norm
  {
    const a = localizedElement(3, 5)
    results.push({
      name: 'localize_norm',
      result: localizeNorm(a) === 15
    })
  }

  // 23. Associativity of addition
  {
    const a = localizedElement(1, 2)
    const b = localizedElement(1, 3)
    const c = localizedElement(1, 6)
    const sum1 = localizeAdd(localizeAdd(a, b), c)
    const sum2 = localizeAdd(a, localizeAdd(b, c))
    results.push({
      name: 'add_associativity',
      result: localizeEq(sum1, sum2)
    })
  }

  // 24. Associativity of multiplication
  {
    const a = localizedElement(1, 2)
    const b = localizedElement(2, 3)
    const c = localizedElement(3, 4)
    const prod1 = localizeMul(localizeMul(a, b), c)
    const prod2 = localizeMul(a, localizeMul(b, c))
    results.push({
      name: 'mul_associativity',
      result: localizeEq(prod1, prod2)
    })
  }

  // 25. Inverse of inverse
  {
    const a = localizedElement(3, 7)
    const inv = localizeInv(a)
    const invInv = inv !== null ? localizeInv(inv) : null
    results.push({
      name: 'inverse_of_inverse',
      result: invInv !== null && localizeEq(invInv, a)
    })
  }

  // 26. Environment check
  {
    const env = createLocalizationEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('LocalizedRing') && env.has('LocalizationMap') &&
              env.has('FractionField') && env.has('IsUnit')
    })
  }

  // 27. Distributivity: a * (b + c) = a*b + a*c
  {
    const a = localizedElement(1, 2)
    const b = localizedElement(1, 3)
    const c = localizedElement(1, 4)
    const lhs = localizeMul(a, localizeAdd(b, c))
    const rhs = localizeAdd(localizeMul(a, b), localizeMul(a, c))
    results.push({
      name: 'distributivity',
      result: localizeEq(lhs, rhs)
    })
  }

  // 28. Identity element
  {
    const a = localizedElement(3, 5)
    const one = localizedElement(1, 1)
    const prod = localizeMul(a, one)
    results.push({
      name: 'mul_identity',
      result: localizeEq(prod, a)
    })
  }

  // 29. Additive identity
  {
    const a = localizedElement(3, 5)
    const zero = localizedElement(0, 1)
    const sum = localizeAdd(a, zero)
    results.push({
      name: 'add_identity',
      result: localizeEq(sum, a)
    })
  }

  // 30. Fraction field of Z/3Z (prime, so fraction field = Z/3Z itself, 3 elements)
  {
    const ff = fractionField(3)
    results.push({
      name: 'fraction_field_z3_size',
      result: ff.length === 3
    })
  }

  return results
}
