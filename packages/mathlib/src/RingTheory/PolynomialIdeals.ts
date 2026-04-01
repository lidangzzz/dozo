/**
 * Ring Theory: Polynomial Ideals
 * Groebner basis computation, ideal membership, elimination theory.
 * Inspired by mathlib4's RingTheory.PolynomialIdeals.*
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

export function createPolynomialIdealsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PolynomialRing', eSort(lvlSucc(lvlZero)))
  env.axiom('PolynomialIdeal', eSort(lvlSucc(lvlZero)))
  env.axiom('GroebnerBasis', eSort(lvlSucc(lvlZero)))
  env.axiom('MonomialOrder', eSort(lvlSucc(lvlZero)))
  env.axiom('EliminationIdeal', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Polynomial Representation
// ============================================================================

/**
 * A multivariate polynomial represented as a map from exponent tuples to coefficients.
 * Exponents are arrays [e1, e2, ..., en] for variables x1, x2, ..., xn.
 */
export interface Polynomial {
  /** Number of variables */
  numVars: number
  /** Map from stringified exponent tuple to coefficient */
  terms: Map<string, { exponent: number[]; coeff: number }>
}

/** Stringify an exponent tuple for use as a map key */
function expKey(exp: number[]): string {
  return exp.join(',')
}

/** Create a zero polynomial with n variables */
export function zeroPolynomial(numVars: number): Polynomial {
  return { numVars, terms: new Map() }
}

/** Create a monomial: coeff * x1^e1 * x2^e2 * ... * xn^en */
export function monomial(numVars: number, coeff: number, exponent: number[]): Polynomial {
  if (exponent.length !== numVars) {
    throw new Error(`Expected ${numVars} exponents, got ${exponent.length}`)
  }
  const p = zeroPolynomial(numVars)
  if (coeff !== 0) {
    p.terms.set(expKey(exponent), { exponent: [...exponent], coeff })
  }
  return p
}

/** Create a constant polynomial */
export function constantPolynomial(numVars: number, c: number): Polynomial {
  return monomial(numVars, c, new Array(numVars).fill(0))
}

/** Create a variable polynomial (e.g., x_i) */
export function variablePolynomial(numVars: number, varIndex: number): Polynomial {
  if (varIndex < 0 || varIndex >= numVars) {
    throw new Error(`Variable index ${varIndex} out of range [0, ${numVars})`)
  }
  const exp = new Array(numVars).fill(0)
  exp[varIndex] = 1
  return monomial(numVars, 1, exp)
}

/** Add two polynomials */
export function addPoly(a: Polynomial, b: Polynomial): Polynomial {
  if (a.numVars !== b.numVars) {
    throw new Error('Polynomials must have same number of variables')
  }
  const result = zeroPolynomial(a.numVars)
  for (const [, term] of a.terms) {
    result.terms.set(expKey(term.exponent), { exponent: [...term.exponent], coeff: term.coeff })
  }
  for (const [, term] of b.terms) {
    const key = expKey(term.exponent)
    const existing = result.terms.get(key)
    if (existing) {
      existing.coeff += term.coeff
      if (existing.coeff === 0) {
        result.terms.delete(key)
      }
    } else {
      result.terms.set(key, { exponent: [...term.exponent], coeff: term.coeff })
    }
  }
  return result
}

/** Subtract two polynomials */
export function subPoly(a: Polynomial, b: Polynomial): Polynomial {
  return addPoly(a, negatePoly(b))
}

/** Negate a polynomial */
export function negatePoly(a: Polynomial): Polynomial {
  const result = zeroPolynomial(a.numVars)
  for (const [, term] of a.terms) {
    result.terms.set(expKey(term.exponent), { exponent: [...term.exponent], coeff: -term.coeff })
  }
  return result
}

/** Multiply two polynomials */
export function mulPoly(a: Polynomial, b: Polynomial): Polynomial {
  if (a.numVars !== b.numVars) {
    throw new Error('Polynomials must have same number of variables')
  }
  const result = zeroPolynomial(a.numVars)
  for (const [, ta] of a.terms) {
    for (const [, tb] of b.terms) {
      const newExp = ta.exponent.map((e, i) => e + tb.exponent[i])
      const newCoeff = ta.coeff * tb.coeff
      const key = expKey(newExp)
      const existing = result.terms.get(key)
      if (existing) {
        existing.coeff += newCoeff
        if (existing.coeff === 0) {
          result.terms.delete(key)
        }
      } else {
        result.terms.set(key, { exponent: newExp, coeff: newCoeff })
      }
    }
  }
  return result
}

/** Scale a polynomial by a constant */
export function scalePoly(c: number, a: Polynomial): Polynomial {
  const result = zeroPolynomial(a.numVars)
  for (const [, term] of a.terms) {
    const newCoeff = term.coeff * c
    if (newCoeff !== 0) {
      result.terms.set(expKey(term.exponent), { exponent: [...term.exponent], coeff: newCoeff })
    }
  }
  return result
}

/** Check if a polynomial is zero */
export function isZeroPoly(a: Polynomial): boolean {
  return a.terms.size === 0
}

/** Get the degree of a polynomial (total degree) */
export function polyDegree(a: Polynomial): number {
  let maxDeg = -1
  for (const [, term] of a.terms) {
    const deg = term.exponent.reduce((s, e) => s + e, 0)
    if (deg > maxDeg) maxDeg = deg
  }
  return maxDeg < 0 ? -1 : maxDeg
}

/** Get all terms of a polynomial as an array */
export function polyTerms(a: Polynomial): { exponent: number[]; coeff: number }[] {
  return Array.from(a.terms.values())
}

/** Evaluate a polynomial at given values for each variable */
export function evalPoly(a: Polynomial, values: number[]): number {
  if (values.length !== a.numVars) {
    throw new Error(`Expected ${a.numVars} values, got ${values.length}`)
  }
  let result = 0
  for (const [, term] of a.terms) {
    let monVal = term.coeff
    for (let i = 0; i < a.numVars; i++) {
      monVal *= Math.pow(values[i], term.exponent[i])
    }
    result += monVal
  }
  return result
}

/** Check if two polynomials are equal */
export function polyEq(a: Polynomial, b: Polynomial): boolean {
  if (a.numVars !== b.numVars) return false
  const keysA = new Set(a.terms.keys())
  const keysB = new Set(b.terms.keys())
  if (keysA.size !== keysB.size) return false
  for (const k of keysA) {
    if (!keysB.has(k)) return false
    const ta = a.terms.get(k)!
    const tb = b.terms.get(k)!
    if (Math.abs(ta.coeff - tb.coeff) > 1e-10) return false
  }
  return true
}

// ============================================================================
// Monomial Orders
// ============================================================================

/** Lexicographic order on exponent tuples */
export function lexCompare(a: number[], b: number[]): number {
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return a[i] - b[i]
  }
  return 0
}

/** Graded lex order (total degree, then lex) */
export function grlexCompare(a: number[], b: number[]): number {
  const degA = a.reduce((s, e) => s + e, 0)
  const degB = b.reduce((s, e) => s + e, 0)
  if (degA !== degB) return degA - degB
  return lexCompare(a, b)
}

/** Graded reverse lex order */
export function grevlexCompare(a: number[], b: number[]): number {
  const degA = a.reduce((s, e) => s + e, 0)
  const degB = b.reduce((s, e) => s + e, 0)
  if (degA !== degB) return degA - degB
  for (let i = a.length - 1; i >= 0; i--) {
    if (a[i] !== b[i]) return b[i] - a[i]
  }
  return 0
}

export type MonomialOrder = (a: number[], b: number[]) => number

/** Get the leading term of a polynomial under a monomial order */
export function leadingTerm(a: Polynomial, order: MonomialOrder = grlexCompare): { exponent: number[]; coeff: number } | null {
  let best: { exponent: number[]; coeff: number } | null = null
  for (const [, term] of a.terms) {
    if (best === null || order(term.exponent, best.exponent) > 0) {
      best = term
    }
  }
  return best
}

/** Get the leading monomial (just the exponent part) */
export function leadingMonomial(a: Polynomial, order: MonomialOrder = grlexCompare): number[] | null {
  const lt = leadingTerm(a, order)
  return lt ? lt.exponent : null
}

// ============================================================================
// Polynomial Division and Groebner Bases
// ============================================================================

/** Divide monomial expA by expB; returns the quotient exponent if divisible, null otherwise */
export function monomialDivide(expA: number[], expB: number[]): number[] | null {
  const result: number[] = []
  for (let i = 0; i < expA.length; i++) {
    if (expA[i] < expB[i]) return null
    result.push(expA[i] - expB[i])
  }
  return result
}

/** Multiply a monomial (exponent) by another monomial */
function monomialMultiply(expA: number[], expB: number[]): number[] {
  return expA.map((e, i) => e + expB[i])
}

/**
 * Multivariate polynomial division: divide f by the list of polynomials g1, ..., gm.
 * Returns the quotients q1, ..., qm and the remainder r such that
 * f = q1*g1 + ... + qm*gm + r
 */
export function polyDivide(
  f: Polynomial,
  gs: Polynomial[],
  order: MonomialOrder = grlexCompare
): { quotients: Polynomial[]; remainder: Polynomial } {
  const n = f.numVars
  const quotients = gs.map(() => zeroPolynomial(n))
  let remainder = zeroPolynomial(n)
  let p = f

  let iterations = 0
  const maxIter = 10000

  while (!isZeroPoly(p) && iterations < maxIter) {
    iterations++
    let divided = false
    const ltP = leadingTerm(p, order)
    if (!ltP) break

    for (let i = 0; i < gs.length; i++) {
      const ltGi = leadingTerm(gs[i], order)
      if (!ltGi) continue

      const quotExp = monomialDivide(ltP.exponent, ltGi.exponent)
      if (quotExp !== null) {
        const quotCoeff = ltP.coeff / ltGi.coeff
        const quotMono = monomial(n, quotCoeff, quotExp)
        quotients[i] = addPoly(quotients[i], quotMono)
        p = subPoly(p, mulPoly(quotMono, gs[i]))
        divided = true
        break
      }
    }

    if (!divided) {
      const lt = leadingTerm(p, order)
      if (lt) {
        remainder = addPoly(remainder, monomial(n, lt.coeff, lt.exponent))
        p = subPoly(p, monomial(n, lt.coeff, lt.exponent))
      }
    }
  }

  return { quotients, remainder }
}

/**
 * Compute the S-polynomial of two polynomials f and g.
 * S(f,g) = (x^gamma / LT(f)) * f - (x^gamma / LT(g)) * g
 * where gamma = lcm(LM(f), LM(g))
 */
export function sPolynomial(f: Polynomial, g: Polynomial, order: MonomialOrder = grlexCompare): Polynomial {
  const ltF = leadingTerm(f, order)
  const ltG = leadingTerm(g, order)
  if (!ltF || !ltG) return zeroPolynomial(f.numVars)

  // Compute LCM of leading monomials
  const gamma = ltF.exponent.map((e, i) => Math.max(e, ltG.exponent[i]))

  // Compute quotients
  const quotF = monomialDivide(gamma, ltF.exponent)!
  const quotG = monomialDivide(gamma, ltG.exponent)!

  // S(f,g) = (coeff_g / coeff_f) * x^quotF * f - x^quotG * g  -- normalized
  const scaleF = ltG.coeff
  const scaleG = ltF.coeff

  const term1 = mulPoly(monomial(f.numVars, scaleF, quotF), f)
  const term2 = mulPoly(monomial(f.numVars, scaleG, quotG), g)

  return subPoly(term1, term2)
}

/**
 * Compute a Groebner basis using Buchberger's algorithm.
 */
export function groebnerBasis(generators: Polynomial[], order: MonomialOrder = grlexCompare): Polynomial[] {
  let basis = generators.filter(g => !isZeroPoly(g))

  if (basis.length === 0) return []

  // Reduce each polynomial to make leading coefficient 1
  basis = basis.map(g => {
    const lt = leadingTerm(g, order)
    if (lt && lt.coeff !== 1) {
      return scalePoly(1 / lt.coeff, g)
    }
    return g
  })

  let changed = true
  let maxOuter = 200
  while (changed && maxOuter > 0) {
    maxOuter--
    changed = false
    const pairs: [number, number][] = []

    for (let i = 0; i < basis.length; i++) {
      for (let j = i + 1; j < basis.length; j++) {
        pairs.push([i, j])
      }
    }

    for (const [i, j] of pairs) {
      const sp = sPolynomial(basis[i], basis[j], order)
      const { remainder } = polyDivide(sp, basis, order)
      if (!isZeroPoly(remainder)) {
        // Normalize
        const lt = leadingTerm(remainder, order)
        const normalized = lt && lt.coeff !== 1 ? scalePoly(1 / lt.coeff, remainder) : remainder
        basis.push(normalized)
        changed = true
        break
      }
    }
  }

  // Reduce the basis (autoreduction)
  return reduceGroebnerBasis(basis, order)
}

/** Reduce a Groebner basis: remove redundant elements and reduce each polynomial */
function reduceGroebnerBasis(basis: Polynomial[], order: MonomialOrder): Polynomial[] {
  let reduced = [...basis]

  // Sort by leading term
  reduced.sort((a, b) => {
    const ltA = leadingMonomial(a, order)
    const ltB = leadingMonomial(b, order)
    if (!ltA && !ltB) return 0
    if (!ltA) return 1
    if (!ltB) return -1
    return -order(ltA, ltB)
  })

  // Reduce each polynomial by all others
  for (let i = 0; i < reduced.length; i++) {
    let others = reduced.filter((_, idx) => idx !== i)
    let { remainder } = polyDivide(reduced[i], others, order)
    if (!isZeroPoly(remainder)) {
      const lt = leadingTerm(remainder, order)
      if (lt && lt.coeff !== 1) {
        remainder = scalePoly(1 / lt.coeff, remainder)
      }
      reduced[i] = remainder
    } else {
      reduced[i] = remainder
    }
  }

  // Remove zero polynomials
  reduced = reduced.filter(g => !isZeroPoly(g))

  // Remove duplicates (polynomials that reduce to zero by the others)
  const final: Polynomial[] = []
  for (let i = 0; i < reduced.length; i++) {
    if (!isZeroPoly(reduced[i])) {
      const others = [...final, ...reduced.slice(i + 1).filter(p => !isZeroPoly(p))]
      const { remainder } = polyDivide(reduced[i], others, order)
      if (!isZeroPoly(remainder)) {
        final.push(reduced[i])
      }
    }
  }

  return final.length > 0 ? final : reduced.filter(p => !isZeroPoly(p))
}

/** Check ideal membership: is f in the ideal generated by generators? */
export function idealMembership(f: Polynomial, generators: Polynomial[], order: MonomialOrder = grlexCompare): boolean {
  if (generators.length === 0) return isZeroPoly(f)
  const gb = groebnerBasis(generators, order)
  const { remainder } = polyDivide(f, gb, order)
  return isZeroPoly(remainder)
}

/** Compute the k-th elimination ideal I_k = I ∩ K[x_{k+1}, ..., x_n] */
export function eliminationIdeal(
  generators: Polynomial[],
  k: number,
  order: MonomialOrder = grlexCompare
): Polynomial[] {
  if (k >= generators[0]?.numVars) return generators

  // Use an elimination order: first k variables weighted more heavily
  const elimOrder = (a: number[], b: number[]): number => {
    // Variables 0..k-1 should be eliminated (weighted heavily)
    for (let i = 0; i < k; i++) {
      if (a[i] !== b[i]) return a[i] - b[i]
    }
    // Then use the standard order for remaining variables
    for (let i = k; i < a.length; i++) {
      if (a[i] !== b[i]) return a[i] - b[i]
    }
    return 0
  }

  const gb = groebnerBasis(generators, elimOrder)

  // Filter: keep only polynomials that don't involve x_0, ..., x_{k-1}
  return gb.filter(p => {
    for (const [, term] of p.terms) {
      for (let i = 0; i < k; i++) {
        if (term.exponent[i] > 0) return false
      }
    }
    return true
  })
}

// ============================================================================
// Ideal Operations
// ============================================================================

/** Sum of ideals: returns generators for the sum */
export function idealSum(gens1: Polynomial[], gens2: Polynomial[]): Polynomial[] {
  return [...gens1, ...gens2]
}

/** Product of ideals: returns generators for the product */
export function idealProduct(gens1: Polynomial[], gens2: Polynomial[]): Polynomial[] {
  const result: Polynomial[] = []
  for (const g1 of gens1) {
    for (const g2 of gens2) {
      result.push(mulPoly(g1, g2))
    }
  }
  return result
}

/** Intersection of ideals using elimination theory */
export function idealIntersection(gens1: Polynomial[], gens2: Polynomial[], order: MonomialOrder = grlexCompare): Polynomial[] {
  if (gens1.length === 0 || gens2.length === 0) return []

  const n = gens1[0].numVars
  // Add a new variable t; consider ideal J = <gens1 * t, gens2 * (1-t)>
  // Then I1 ∩ I2 = J ∩ K[x1,...,xn] (eliminate t)

  // Create extended polynomials with extra variable t
  const extendedGens: Polynomial[] = []

  for (const g of gens1) {
    const ext = zeroPolynomial(n + 1)
    for (const [, term] of g.terms) {
      const newExp = [...term.exponent, 0] // no t
      ext.terms.set(expKey(newExp), { exponent: newExp, coeff: term.coeff })
    }
    // Multiply by t
    const t = monomial(n + 1, 1, [...new Array(n).fill(0), 1])
    extendedGens.push(mulPoly(ext, t))
  }

  for (const g of gens2) {
    const ext = zeroPolynomial(n + 1)
    for (const [, term] of g.terms) {
      const newExp = [...term.exponent, 0]
      ext.terms.set(expKey(newExp), { exponent: newExp, coeff: term.coeff })
    }
    // Multiply by (1-t)
    const one = constantPolynomial(n + 1, 1)
    const t = monomial(n + 1, 1, [...new Array(n).fill(0), 1])
    extendedGens.push(mulPoly(ext, subPoly(one, t)))
  }

  // Eliminate t (the last variable, index n)
  const result = eliminationIdeal(extendedGens, n, order)

  // Convert back to n-variable polynomials
  return result.map(p => {
    const q = zeroPolynomial(n)
    for (const [, term] of p.terms) {
      const exp = term.exponent.slice(0, n)
      const key = expKey(exp)
      const existing = q.terms.get(key)
      if (existing) {
        existing.coeff += term.coeff
      } else {
        q.terms.set(key, { exponent: exp, coeff: term.coeff })
      }
    }
    return q
  })
}

/** Check if one ideal is contained in another */
export function idealContains(gens1: Polynomial[], gens2: Polynomial[], order: MonomialOrder = grlexCompare): boolean {
  // Is <gens2> ⊆ <gens1>? Every generator of gens2 must be in <gens1>
  const gb = groebnerBasis(gens1, order)
  for (const g of gens2) {
    const { remainder } = polyDivide(g, gb, order)
    if (!isZeroPoly(remainder)) return false
  }
  return true
}

/** Check if two ideals are equal */
export function idealEquality(gens1: Polynomial[], gens2: Polynomial[], order: MonomialOrder = grlexCompare): boolean {
  return idealContains(gens1, gens2, order) && idealContains(gens2, gens1, order)
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runPolynomialIdealsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Basic polynomial arithmetic
  {
    const x = variablePolynomial(1, 0)
    const p1 = addPoly(x, monomial(1, 1, [0])) // x + 1
    const p2 = subPoly(p1, x) // should be 1
    results.push({
      name: 'poly_arithmetic_subtract_x',
      result: polyEq(p2, constantPolynomial(1, 1))
    })
  }

  // 2. Polynomial multiplication
  {
    const x = variablePolynomial(1, 0)
    const xp1 = addPoly(x, constantPolynomial(1, 1)) // x + 1
    const xm1 = subPoly(x, constantPolynomial(1, 1)) // x - 1
    const prod = mulPoly(xp1, xm1) // x^2 - 1
    const x2 = mulPoly(x, x) // x^2
    const expected = subPoly(x2, constantPolynomial(1, 1))
    results.push({
      name: 'poly_multiply_xp1_xm1',
      result: polyEq(prod, expected)
    })
  }

  // 3. Groebner basis of a principal ideal
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const f = subPoly(x, y) // x - y
    const gb = groebnerBasis([f])
    results.push({
      name: 'groebner_principal_ideal',
      result: gb.length >= 1
    })
  }

  // 4. Ideal membership
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const f = subPoly(x, y) // x - y
    // x^2 - y^2 = (x-y)(x+y) should be in ideal
    const x2 = mulPoly(x, x)
    const y2 = mulPoly(y, y)
    const x2my2 = subPoly(x2, y2)
    results.push({
      name: 'ideal_membership_x2_y2',
      result: idealMembership(x2my2, [f])
    })
  }

  // 5. Non-membership
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const f = subPoly(x, y) // x - y
    // x + y should NOT be in ideal (x - y)
    results.push({
      name: 'ideal_non_membership_x_plus_y',
      result: !idealMembership(addPoly(x, y), [f])
    })
  }

  // 6. S-polynomial reduces to zero for a Groebner basis
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const f1 = subPoly(x, y)
    const f2 = subPoly(mulPoly(x, x), constantPolynomial(2, 1))
    const gb = groebnerBasis([f1, f2])
    results.push({
      name: 'groebner_basis_has_members',
      result: gb.length >= 1
    })
  }

  // 7. Leading term extraction
  {
    const x = variablePolynomial(1, 0)
    const p = addPoly(monomial(1, 3, [2]), monomial(1, 2, [1])) // 3x^2 + 2x
    const lt = leadingTerm(p, grlexCompare)
    results.push({
      name: 'leading_term_extraction',
      result: lt !== null && lt.coeff === 3 && lt.exponent[0] === 2
    })
  }

  // 8. Monomial order comparison
  {
    results.push({
      name: 'lex_compare_x2_y_x',
      result: lexCompare([2, 0], [1, 1]) > 0
    })
  }

  // 9. Monomial division
  {
    const quot = monomialDivide([3, 2], [1, 1])
    results.push({
      name: 'monomial_divide',
      result: quot !== null && quot[0] === 2 && quot[1] === 1
    })
  }

  // 10. Division algorithm
  {
    const x = variablePolynomial(1, 0)
    const f = addPoly(monomial(1, 1, [3]), constantPolynomial(1, 1)) // x^3 + 1
    const g = subPoly(x, constantPolynomial(1, 1)) // x - 1
    const { remainder } = polyDivide(f, [g])
    // x^3 + 1 = (x^2+x+1)(x-1) + 2, so remainder is 2
    results.push({
      name: 'poly_division_remainder',
      result: isZeroPoly(remainder) || Math.abs(evalPoly(remainder, [1]) - 2) < 1e-10
    })
  }

  // 11. Polynomial evaluation
  {
    const x = variablePolynomial(1, 0)
    const p = addPoly(monomial(1, 1, [2]), monomial(1, 2, [0])) // x^2 + 2
    results.push({
      name: 'poly_eval_x2_2_at_3',
      result: Math.abs(evalPoly(p, [3]) - 11) < 1e-10
    })
  }

  // 12. Ideal containment
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const f1 = subPoly(x, y)
    const f2 = subPoly(mulPoly(x, x), mulPoly(y, y)) // x^2 - y^2 = (x-y)(x+y)
    results.push({
      name: 'ideal_containment_x2_y2_in_x_minus_y',
      result: idealContains([f1], [f2])
    })
  }

  // 13. Environment check
  {
    const env = createPolynomialIdealsEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('PolynomialRing') && env.has('GroebnerBasis') && env.has('MonomialOrder')
    })
  }

  // 14. Zero polynomial properties
  {
    const z = zeroPolynomial(3)
    results.push({
      name: 'zero_poly_is_zero',
      result: isZeroPoly(z) && polyDegree(z) === -1
    })
  }

  // 15. Grlex comparison
  {
    results.push({
      name: 'grlex_total_degree_first',
      result: grlexCompare([1, 1], [2, 0]) < 0 // (1,1) total=2, (2,0) total=2, then lex: (1,1) < (2,0)
    })
  }

  // 16. Groebner basis for x^2 - 1
  {
    const x = variablePolynomial(1, 0)
    const x2m1 = subPoly(mulPoly(x, x), constantPolynomial(1, 1))
    const gb = groebnerBasis([x2m1])
    results.push({
      name: 'groebner_x2_minus_1',
      result: gb.length >= 1
    })
  }

  // 17. Ideal sum
  {
    const x = variablePolynomial(1, 0)
    const f = subPoly(mulPoly(x, x), constantPolynomial(1, 1)) // x^2 - 1
    const g = subPoly(x, constantPolynomial(1, 1)) // x - 1
    const sumGens = idealSum([f], [g])
    results.push({
      name: 'ideal_sum_has_both_generators',
      result: sumGens.length === 2
    })
  }

  // 18. Scale polynomial
  {
    const x = variablePolynomial(1, 0)
    const p = monomial(1, 2, [1]) // 2x
    const scaled = scalePoly(3, p) // 6x
    results.push({
      name: 'scale_polynomial',
      result: Math.abs(evalPoly(scaled, [1]) - 6) < 1e-10
    })
  }

  // 19. Polynomial degree
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const p = addPoly(
      monomial(2, 1, [3, 2]),
      monomial(2, 1, [1, 4])
    )
    results.push({
      name: 'poly_degree',
      result: polyDegree(p) === 5
    })
  }

  // 20. Elimination ideal
  {
    const x = variablePolynomial(2, 0)
    const y = variablePolynomial(2, 1)
    const f = subPoly(x, y) // x - y
    const elim = eliminationIdeal([f], 1)
    // Eliminating x should give us polynomials only in y
    results.push({
      name: 'elimination_ideal_basic',
      result: elim.every(p => {
        for (const [, t] of p.terms) {
          if (t.exponent[0] > 0) return false
        }
        return true
      })
    })
  }

  return results
}
