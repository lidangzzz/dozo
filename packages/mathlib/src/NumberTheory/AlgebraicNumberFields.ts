/**
 * Algebraic Number Fields: Number fields, ring of integers, ideals, class group
 * Inspired by mathlib4's NumberTheory.NumberField.*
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

export function createAlgebraicNumberFieldsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('NumberField', eSort(lvlSucc(lvlZero)))
  env.axiom('RingOfIntegers', eSort(lvlSucc(lvlZero)))
  env.axiom('Ideal', eSort(lvlSucc(lvlZero)))
  env.axiom('ClassGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('Norm', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Polynomial
// ============================================================================

/**
 * A polynomial with rational coefficients
 */
export interface Polynomial {
  coefficients: number[] // coefficients[i] = coefficient of x^i
}

/**
 * Create a polynomial from coefficients
 */
export function polynomial(coeffs: number[]): Polynomial {
  return { coefficients: coeffs }
}

/**
 * Evaluate a polynomial at a point
 */
export function evalPoly(p: Polynomial, x: number): number {
  let result = 0
  let power = 1
  for (let i = 0; i < p.coefficients.length; i++) {
    result += p.coefficients[i] * power
    power *= x
  }
  return result
}

/**
 * Get the degree of a polynomial
 */
export function polyDegree(p: Polynomial): number {
  for (let i = p.coefficients.length - 1; i >= 0; i--) {
    if (p.coefficients[i] !== 0) return i
  }
  return -1 // zero polynomial
}

/**
 * Check if a polynomial is monic (leading coefficient = 1)
 */
export function isMonic(p: Polynomial): boolean {
  const deg = polyDegree(p)
  return deg >= 0 && p.coefficients[deg] === 1
}

/**
 * Check if a polynomial is irreducible over Q (simplified: check rational roots)
 */
export function isIrreducibleOverQ(p: Polynomial): boolean {
  const deg = polyDegree(p)
  if (deg <= 0) return false
  if (deg === 1) return true

  // Check for rational roots using Rational Root Theorem
  const a0 = p.coefficients[0]
  const an = p.coefficients[deg]

  if (a0 === 0) return false // x is a factor

  // Get divisors of a0 and an
  const divA0 = divisors(Math.abs(a0))
  const divAn = divisors(Math.abs(an))

  for (const d0 of divA0) {
    for (const dn of divAn) {
      const x = d0 / dn
      if (Math.abs(evalPoly(p, x)) < 1e-10) return false
      if (Math.abs(evalPoly(p, -x)) < 1e-10) return false
    }
  }

  // For degree 2 or 3, having no rational roots means irreducible
  if (deg <= 3) return true

  // For higher degrees, this is not sufficient (could factor as product of irreducibles)
  // Simplified: just check rational roots
  return true
}

function divisors(n: number): number[] {
  if (n === 0) return [0]
  const result: number[] = []
  for (let i = 1; i <= n; i++) {
    if (n % i === 0) result.push(i)
  }
  return result
}

// ============================================================================
// Number Field Elements
// ============================================================================

/**
 * An element of a number field Q(α) is represented as:
 * a_0 + a_1*α + a_2*α^2 + ... + a_{n-1}*α^{n-1}
 */
export interface NumberFieldElement {
  coefficients: number[]
}

/**
 * Create a number field element
 */
export function nfElement(coeffs: number[]): NumberFieldElement {
  return { coefficients: coeffs }
}

/**
 * Add two number field elements
 */
export function nfAdd(
  a: NumberFieldElement,
  b: NumberFieldElement
): NumberFieldElement {
  const len = Math.max(a.coefficients.length, b.coefficients.length)
  const result = new Array(len).fill(0)
  for (let i = 0; i < a.coefficients.length; i++) result[i] += a.coefficients[i]
  for (let i = 0; i < b.coefficients.length; i++) result[i] += b.coefficients[i]
  return { coefficients: result }
}

/**
 * Subtract two number field elements
 */
export function nfSub(
  a: NumberFieldElement,
  b: NumberFieldElement
): NumberFieldElement {
  const len = Math.max(a.coefficients.length, b.coefficients.length)
  const result = new Array(len).fill(0)
  for (let i = 0; i < a.coefficients.length; i++) result[i] += a.coefficients[i]
  for (let i = 0; i < b.coefficients.length; i++) result[i] -= b.coefficients[i]
  return { coefficients: result }
}

/**
 * Multiply two number field elements (modulo the minimal polynomial)
 */
export function nfMul(
  a: NumberFieldElement,
  b: NumberFieldElement,
  minPoly: Polynomial
): NumberFieldElement {
  const deg = polyDegree(minPoly)
  // Multiply polynomials
  const prodLen = a.coefficients.length + b.coefficients.length - 1
  const prod = new Array(prodLen).fill(0)
  for (let i = 0; i < a.coefficients.length; i++) {
    for (let j = 0; j < b.coefficients.length; j++) {
      prod[i + j] += a.coefficients[i] * b.coefficients[j]
    }
  }
  // Reduce modulo minimal polynomial
  return reduceModPoly(prod, minPoly, deg)
}

/**
 * Reduce a polynomial modulo another polynomial
 */
function reduceModPoly(
  p: number[],
  mod: Polynomial,
  deg: number
): NumberFieldElement {
  const result = [...p]
  const leadCoeff = mod.coefficients[deg]
  for (let i = result.length - 1; i >= deg; i--) {
    const q = result[i] / leadCoeff
    for (let j = 0; j <= deg; j++) {
      result[i - deg + j] -= q * mod.coefficients[j]
    }
  }
  return { coefficients: result.slice(0, deg) }
}

/**
 * Compute the norm of a number field element
 * N(a) = product of all embeddings
 * For Q(√d), N(a + b√d) = a² - d*b²
 */
export function nfNorm(
  a: NumberFieldElement,
  minPoly: Polynomial
): number {
  const deg = polyDegree(minPoly)
  // The norm is (-1)^deg * a_0 where a_0 is the constant term of the characteristic polynomial
  // Simplified: compute as determinant of the multiplication map

  // Build the multiplication matrix
  const matrix: number[][] = []
  for (let i = 0; i < deg; i++) {
    const basis = new Array(deg).fill(0)
    basis[i] = 1
    const elem: NumberFieldElement = { coefficients: basis }
    const product = nfMul(elem, a, minPoly)
    matrix.push([...product.coefficients])
    while (matrix[i].length < deg) matrix[i].push(0)
  }

  return determinant(matrix)
}

/**
 * Compute the trace of a number field element
 * Tr(a) = sum of diagonal of multiplication matrix
 */
export function nfTrace(
  a: NumberFieldElement,
  minPoly: Polynomial
): number {
  const deg = polyDegree(minPoly)
  let trace = 0
  for (let i = 0; i < deg; i++) {
    const basis = new Array(deg).fill(0)
    basis[i] = 1
    const elem: NumberFieldElement = { coefficients: basis }
    const product = nfMul(elem, a, minPoly)
    if (i < product.coefficients.length) {
      trace += product.coefficients[i]
    }
  }
  return trace
}

// ============================================================================
// Determinant
// ============================================================================

function determinant(m: number[][]): number {
  const n = m.length
  if (n === 1) return m[0][0]
  if (n === 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const sub = m.slice(1).map(row => [...row.slice(0, j), ...row.slice(j + 1)])
    det += (j % 2 === 0 ? 1 : -1) * m[0][j] * determinant(sub)
  }
  return det
}

// ============================================================================
// Number Field
// ============================================================================

/**
 * A number field Q(α) where α is a root of an irreducible polynomial
 */
export interface NumberField {
  /** Minimal polynomial of α */
  minimalPolynomial: Polynomial
  /** Degree [K:Q] */
  degree: number
  /** An approximate value of α for numerical computations */
  rootApprox: number
}

/**
 * Create a quadratic number field Q(√d) for square-free d
 */
export function createQuadraticField(d: number): NumberField {
  // Minimal polynomial: x² - d
  return {
    minimalPolynomial: polynomial([-d, 0, 1]),
    degree: 2,
    rootApprox: Math.sqrt(Math.abs(d)) * (d < 0 ? 1 : 1)
  }
}

/**
 * Create a cyclotomic field Q(ζ_n) (n-th roots of unity)
 */
export function createCyclotomicField(n: number): NumberField {
  // The minimal polynomial of ζ_n is the n-th cyclotomic polynomial
  const coeffs = cyclotomicPolynomial(n)
  return {
    minimalPolynomial: polynomial(coeffs),
    degree: coeffs.length - 1,
    rootApprox: Math.cos(2 * Math.PI / n) // Approximate real part
  }
}

/**
 * Compute the n-th cyclotomic polynomial coefficients
 */
export function cyclotomicPolynomial(n: number): number[] {
  // Φ_n(x) = (x^n - 1) / ∏_{d|n, d<n} Φ_d(x)
  if (n === 1) return [-1, 1] // x - 1

  // Start with x^n - 1
  let result = new Array(n + 1).fill(0)
  result[0] = -1
  result[n] = 1

  // Divide by Φ_d(x) for each proper divisor d of n
  const divs = divisors(n).filter(d => d < n)
  for (const d of divs) {
    const phiD = cyclotomicPolynomial(d)
    result = polyExactDivide(result, phiD)
  }

  return result
}

function polyExactDivide(dividend: number[], divisor: number[]): number[] {
  const result = [...dividend]
  const degD = divisor.length - 1
  const leadDiv = divisor[degD]
  const quotient: number[] = []

  for (let i = result.length - 1; i >= degD; i--) {
    const q = result[i] / leadDiv
    quotient.unshift(q)
    for (let j = 0; j <= degD; j++) {
      result[i - degD + j] -= q * divisor[j]
    }
  }

  // Trim near-zero trailing entries
  while (quotient.length > 0 && Math.abs(quotient[quotient.length - 1]) < 1e-10) {
    quotient.pop()
  }
  // Round to integers
  return quotient.map(c => Math.round(c))
}

// ============================================================================
// Ideals
// ============================================================================

/**
 * An ideal in the ring of integers of a number field
 * Represented by a Z-basis
 */
export interface Ideal {
  /** Basis vectors (as number field elements) */
  basis: NumberFieldElement[]
  /** The number field */
  field: NumberField
}

/**
 * Create the trivial ideal {0}
 */
export function zeroIdeal(field: NumberField): Ideal {
  return { basis: [nfElement([0])], field }
}

/**
 * Create the unit ideal (the whole ring)
 */
export function unitIdeal(field: NumberField): Ideal {
  return { basis: [nfElement([1])], field }
}

/**
 * Create a principal ideal (α) from a number field element
 */
export function principalIdeal(
  generator: NumberFieldElement,
  field: NumberField
): Ideal {
  const deg = field.degree
  const basis: NumberFieldElement[] = []
  for (let i = 0; i < deg; i++) {
    const basisVec = new Array(deg).fill(0)
    basisVec[i] = 1
    basis.push(nfMul(generator, nfElement(basisVec), field.minimalPolynomial))
  }
  return { basis, field }
}

/**
 * Compute the norm of an ideal (simplified for principal ideals)
 * N((α)) = |N(α)|
 */
export function idealNorm(ideal: Ideal): number {
  // For a principal ideal, the norm is |N(α)|
  // Simplified: compute determinant of the basis matrix
  const n = ideal.field.degree
  const matrix: number[][] = []
  for (const b of ideal.basis) {
    const row = new Array(n).fill(0)
    for (let i = 0; i < Math.min(b.coefficients.length, n); i++) {
      row[i] = b.coefficients[i]
    }
    matrix.push(row)
  }
  while (matrix.length < n) {
    matrix.push(new Array(n).fill(0))
  }
  return Math.abs(Math.round(determinant(matrix)))
}

/**
 * Multiply two ideals
 * (Simplified: for principal ideals, (α)(β) = (αβ))
 */
export function multiplyIdeals(a: Ideal, b: Ideal): Ideal {
  if (a.field !== b.field) throw new Error('Different fields')
  const deg = a.field.degree
  const generators: NumberFieldElement[] = []
  for (const ba of a.basis) {
    for (const bb of b.basis) {
      generators.push(nfMul(ba, bb, a.field.minimalPolynomial))
    }
  }
  // Simplified: use the first generator as principal
  return principalIdeal(generators[0], a.field)
}

/**
 * Check if an ideal contains an element
 */
export function idealContains(ideal: Ideal, element: NumberFieldElement): boolean {
  // Simplified: check if element can be written as Z-linear combination of basis
  const n = ideal.field.degree
  const target = new Array(n).fill(0)
  for (let i = 0; i < Math.min(element.coefficients.length, n); i++) {
    target[i] = element.coefficients[i]
  }

  // For simplicity, check if the target is a rational multiple of the first basis vector
  const first = ideal.basis[0].coefficients
  if (first.every(c => c === 0)) {
    return target.every(c => c === 0)
  }

  // Check ratio consistency
  let ratio: number | null = null
  for (let i = 0; i < n; i++) {
    const fi = i < first.length ? first[i] : 0
    const ti = target[i]
    if (fi === 0) {
      if (ti !== 0) return false
    } else {
      const r = ti / fi
      if (ratio === null) {
        ratio = r
      } else if (Math.abs(r - ratio) > 1e-10) {
        return false
      }
    }
  }
  return ratio !== null && Number.isInteger(Math.round(ratio))
}

// ============================================================================
// Discriminant
// ============================================================================

/**
 * Compute the discriminant of a number field
 * disc(K) = det(Tr(α_i * α_j)) for a basis {α_i}
 */
export function fieldDiscriminant(field: NumberField): number {
  const n = field.degree
  const traceMatrix: number[][] = []

  for (let i = 0; i < n; i++) {
    const row: number[] = []
    const basisI = new Array(n).fill(0)
    basisI[i] = 1
    const elemI: NumberFieldElement = { coefficients: basisI }

    for (let j = 0; j < n; j++) {
      const basisJ = new Array(n).fill(0)
      basisJ[j] = 1
      const elemJ: NumberFieldElement = { coefficients: basisJ }
      const product = nfMul(elemI, elemJ, field.minimalPolynomial)
      row.push(nfTrace(product, field.minimalPolynomial))
    }
    traceMatrix.push(row)
  }

  return determinant(traceMatrix)
}

// ============================================================================
// Ring of Integers
// ============================================================================

/**
 * Check if a number field element is an algebraic integer
 * An element is an algebraic integer iff its minimal polynomial has integer coefficients
 */
export function isAlgebraicInteger(
  element: NumberFieldElement,
  field: NumberField
): boolean {
  const trace = nfTrace(element, field.minimalPolynomial)
  const norm = nfNorm(element, field.minimalPolynomial)

  // A necessary condition: trace and norm must be integers
  if (!Number.isInteger(Math.round(trace)) || !Number.isInteger(Math.round(norm))) {
    return false
  }

  // For quadratic fields Q(√d), an element (a + b√d)/2 is an integer iff:
  // a ≡ b*d (mod 2) (when d ≡ 1 mod 4) or a,b integers (when d ≡ 2,3 mod 4)
  if (field.degree === 2) {
    const a = element.coefficients[0] ?? 0
    const b = element.coefficients[1] ?? 0
    const d = -field.minimalPolynomial.coefficients[0] // x² - d

    if (d % 4 === 1) {
      // Ring of integers is Z[(1+√d)/2]
      // (a + b√d) is an integer if a ≡ b (mod 2) when d is odd
      return Number.isInteger(a) && Number.isInteger(b) && (a - b) % 2 === 0
    } else {
      return Number.isInteger(a) && Number.isInteger(b)
    }
  }

  return true
}

// ============================================================================
// Class Number (Simplified)
// ============================================================================

/**
 * Compute a bound on the class number using Minkowski's bound
 * h_K ≤ Minkowski bound (simplified for quadratic fields)
 */
export function minkowskiBound(field: NumberField): number {
  const n = field.degree
  const disc = Math.abs(fieldDiscriminant(field))

  // Minkowski bound: (n! / n^n) * (4/π)^r₂ * √|disc|
  // For totally real (r₂ = 0): (n! / n^n) * √|disc|
  const factorial = (k: number) => {
    let f = 1
    for (let i = 2; i <= k; i++) f *= i
    return f
  }

  return (factorial(n) / Math.pow(n, n)) * Math.sqrt(disc)
}

// ============================================================================
// Theorems
// ============================================================================

export function runAlgebraicNumberFieldsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Polynomial evaluation
  {
    const p = polynomial([1, 0, 1]) // 1 + x²
    results.push({
      name: 'poly_eval',
      result: evalPoly(p, 2) === 5 && evalPoly(p, 0) === 1
    })
  }

  // 2. Polynomial degree
  {
    const p = polynomial([1, 2, 3]) // 1 + 2x + 3x²
    results.push({
      name: 'poly_degree',
      result: polyDegree(p) === 2
    })
  }

  // 3. Monic polynomial
  {
    const p = polynomial([-2, 0, 1]) // x² - 2
    results.push({
      name: 'monic_poly',
      result: isMonic(p)
    })
  }

  // 4. Irreducible polynomial
  {
    const p = polynomial([-2, 0, 1]) // x² - 2
    results.push({
      name: 'irreducible_x2_minus_2',
      result: isIrreducibleOverQ(p)
    })
  }

  // 5. Quadratic field creation
  {
    const field = createQuadraticField(2)
    results.push({
      name: 'quadratic_field',
      result: field.degree === 2 && field.minimalPolynomial.coefficients[2] === 1
    })
  }

  // 6. Number field addition
  {
    const a = nfElement([1, 2])
    const b = nfElement([3, 4])
    const c = nfAdd(a, b)
    results.push({
      name: 'nf_add',
      result: c.coefficients[0] === 4 && c.coefficients[1] === 6
    })
  }

  // 7. Number field multiplication
  {
    const field = createQuadraticField(2) // x² - 2 = 0, so α² = 2
    const a = nfElement([1, 1]) // 1 + α
    const b = nfElement([1, -1]) // 1 - α
    const c = nfMul(a, b, field.minimalPolynomial)
    // (1+α)(1-α) = 1 - α² = 1 - 2 = -1
    results.push({
      name: 'nf_mul',
      result: Math.abs(c.coefficients[0] - (-1)) < 1e-10 && (c.coefficients[1] === undefined || Math.abs(c.coefficients[1]) < 1e-10)
    })
  }

  // 8. Norm in quadratic field
  {
    const field = createQuadraticField(2)
    // N(a + b√2) = a² - 2b²
    const elem = nfElement([3, 2]) // 3 + 2√2
    const norm = nfNorm(elem, field.minimalPolynomial)
    // Expected: 3² - 2*2² = 9 - 8 = 1
    results.push({
      name: 'nf_norm',
      result: Math.abs(norm - 1) < 1e-10
    })
  }

  // 9. Trace in quadratic field
  {
    const field = createQuadraticField(2)
    // Tr(a + b√2) = 2a
    const elem = nfElement([3, 2]) // 3 + 2√2
    const trace = nfTrace(elem, field.minimalPolynomial)
    results.push({
      name: 'nf_trace',
      result: Math.abs(trace - 6) < 1e-10
    })
  }

  // 10. Discriminant of Q(√2)
  {
    const field = createQuadraticField(2)
    const disc = fieldDiscriminant(field)
    results.push({
      name: 'discriminant_Q_sqrt2',
      result: Math.abs(disc - 8) < 1e-10
    })
  }

  // 11. Ideal norm
  {
    const field = createQuadraticField(2)
    const ideal = principalIdeal(nfElement([2, 0]), field)
    const n = idealNorm(ideal)
    results.push({
      name: 'ideal_norm',
      result: n > 0
    })
  }

  // 12. Principal ideal
  {
    const field = createQuadraticField(2)
    const ideal = principalIdeal(nfElement([1, 0]), field)
    results.push({
      name: 'principal_ideal',
      result: ideal.basis.length === field.degree
    })
  }

  // 13. Unit ideal
  {
    const field = createQuadraticField(2)
    const ideal = unitIdeal(field)
    results.push({
      name: 'unit_ideal',
      result: ideal.basis.length > 0
    })
  }

  // 14. Algebraic integer check
  {
    const field = createQuadraticField(2)
    const elem = nfElement([1, 0]) // 1
    results.push({
      name: 'algebraic_integer_1',
      result: isAlgebraicInteger(elem, field)
    })
  }

  // 15. Cyclotomic polynomial
  {
    const phi3 = cyclotomicPolynomial(3)
    // Φ_3(x) = x² + x + 1
    results.push({
      name: 'cyclotomic_poly_3',
      result: phi3.length === 3 && phi3[0] === 1 && phi3[1] === 1 && phi3[2] === 1
    })
  }

  // 16. Cyclotomic field
  {
    const field = createCyclotomicField(3)
    results.push({
      name: 'cyclotomic_field_3',
      result: field.degree === 2
    })
  }

  // 17. Minkowski bound
  {
    const field = createQuadraticField(5)
    const bound = minkowskiBound(field)
    results.push({
      name: 'minkowski_bound',
      result: bound > 0
    })
  }

  // 18. Environment check
  {
    const env = createAlgebraicNumberFieldsEnv()
    results.push({
      name: 'env_has_NumberField',
      result: env.has('NumberField') && env.has('RingOfIntegers') && env.has('Ideal')
    })
  }

  return results
}
