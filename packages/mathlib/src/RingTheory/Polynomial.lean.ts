/**
 * Ring Theory: Polynomial Ring Operations
 * Inspired by mathlib4's RingTheory.Polynomial.*
 *
 * This module implements:
 * - Polynomial arithmetic over Z/nZ rings
 * - GCD, irreducibility, and factorization
 * - Polynomial evaluation, derivatives, integrals
 * - Composition, powering, and root-based construction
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

export function createPolynomialRingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PolynomialRing', eSort(lvlSucc(lvlZero)))
  env.axiom('Coeff', eSort(lvlSucc(lvlZero)))
  env.axiom('Degree', eSort(lvlSucc(lvlZero)))
  env.axiom('Irreducible', eSort(lvlSucc(lvlZero)))
  env.axiom('Monic', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Polynomial Type
// ============================================================================

/**
 * Polynomial represented as an array of coefficients where index = degree.
 * coeffs[i] is the coefficient of x^i.
 * Operations are performed modulo n (0 means integer ring, no modular reduction).
 */
export type Polynomial = number[]

// ============================================================================
// Polynomial Construction
// ============================================================================

/**
 * Create a polynomial from an array of coefficients (index = degree).
 * Trims trailing zeros.
 */
export function polyFromCoeffs(coeffs: number[], modulus?: number): Polynomial {
  const n = modulus ?? 0
  const result = coeffs.map(c => n > 0 ? ((c % n) + n) % n : c)
  return trimPoly(result)
}

/**
 * Create a constant polynomial.
 */
export function constantPoly(c: number, modulus?: number): Polynomial {
  const n = modulus ?? 0
  const val = n > 0 ? ((c % n) + n) % n : c
  if (val === 0) return []
  return [val]
}

/**
 * Create the variable polynomial p(x) = x.
 */
export function variablePoly(modulus?: number): Polynomial {
  return [0, 1]
}

/**
 * Create a polynomial from its roots: (x - r1)(x - r2)...(x - rn)
 * Over Z/modulusZ if modulus is provided.
 */
export function polyFromRoots(roots: number[], modulus?: number): Polynomial {
  const n = modulus ?? 0
  let result: Polynomial = [1] // start with 1

  for (const r of roots) {
    // Multiply by (x - r)
    const negR = n > 0 ? ((-r % n) + n) % n : -r
    const factor: Polynomial = [negR, 1] // x - r
    result = polyMul(result, factor, modulus)
  }

  return result
}

// ============================================================================
// Helper Functions
// ============================================================================

function trimPoly(p: Polynomial): Polynomial {
  let i = p.length - 1
  while (i >= 0 && p[i] === 0) i--
  return p.slice(0, i + 1)
}

function modOp(a: number, n: number): number {
  if (n <= 0) return a
  return ((a % n) + n) % n
}

function modInverse(a: number, n: number): number | null {
  if (n <= 0) return null
  const aMod = modOp(a, n)
  if (aMod === 0) return null
  for (let i = 1; i < n; i++) {
    if ((aMod * i) % n === 1) return i
  }
  return null
}

// ============================================================================
// Polynomial Properties
// ============================================================================

/**
 * Get the degree of a polynomial. Returns -1 for the zero polynomial.
 */
export function polyDegree(p: Polynomial): number {
  const trimmed = trimPoly(p)
  if (trimmed.length === 0) return -1
  return trimmed.length - 1
}

/**
 * Get the leading coefficient of a polynomial.
 */
export function leadingCoeff(p: Polynomial): number {
  const trimmed = trimPoly(p)
  if (trimmed.length === 0) return 0
  return trimmed[trimmed.length - 1]
}

/**
 * Check if a polynomial is monic (leading coefficient is 1).
 */
export function isMonic(p: Polynomial, modulus?: number): boolean {
  const lc = leadingCoeff(p)
  const n = modulus ?? 0
  if (n > 0) {
    return modOp(lc, n) === 1
  }
  return lc === 1
}

/**
 * Convert polynomial to string representation.
 */
export function polyToString(p: Polynomial): string {
  const trimmed = trimPoly(p)
  if (trimmed.length === 0) return '0'

  const terms: string[] = []
  for (let i = trimmed.length - 1; i >= 0; i--) {
    const c = trimmed[i]
    if (c === 0) continue

    if (i === 0) {
      terms.push(`${c}`)
    } else if (i === 1) {
      if (c === 1) terms.push('x')
      else if (c === -1) terms.push('-x')
      else terms.push(`${c}x`)
    } else {
      if (c === 1) terms.push(`x^${i}`)
      else if (c === -1) terms.push(`-x^${i}`)
      else terms.push(`${c}x^${i}`)
    }
  }

  if (terms.length === 0) return '0'

  let result = terms[0]
  for (let i = 1; i < terms.length; i++) {
    if (terms[i].startsWith('-')) {
      result += ' - ' + terms[i].substring(1)
    } else {
      result += ' + ' + terms[i]
    }
  }
  return result
}

// ============================================================================
// Polynomial Arithmetic
// ============================================================================

/**
 * Add two polynomials.
 */
export function polyAdd(a: Polynomial, b: Polynomial, modulus?: number): Polynomial {
  const n = modulus ?? 0
  const maxLen = Math.max(a.length, b.length)
  const result: Polynomial = []

  for (let i = 0; i < maxLen; i++) {
    const ca = i < a.length ? a[i] : 0
    const cb = i < b.length ? b[i] : 0
    result.push(n > 0 ? modOp(ca + cb, n) : ca + cb)
  }

  return trimPoly(result)
}

/**
 * Subtract polynomial b from polynomial a.
 */
export function polySub(a: Polynomial, b: Polynomial, modulus?: number): Polynomial {
  const n = modulus ?? 0
  const maxLen = Math.max(a.length, b.length)
  const result: Polynomial = []

  for (let i = 0; i < maxLen; i++) {
    const ca = i < a.length ? a[i] : 0
    const cb = i < b.length ? b[i] : 0
    result.push(n > 0 ? modOp(ca - cb, n) : ca - cb)
  }

  return trimPoly(result)
}

/**
 * Multiply two polynomials.
 */
export function polyMul(a: Polynomial, b: Polynomial, modulus?: number): Polynomial {
  const n = modulus ?? 0
  if (a.length === 0 || b.length === 0) return []

  const result: Polynomial = new Array(a.length + b.length - 1).fill(0)

  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) {
      result[i + j] += a[i] * b[j]
      if (n > 0) {
        result[i + j] = modOp(result[i + j], n)
      }
    }
  }

  return trimPoly(result)
}

/**
 * Divide polynomial a by polynomial b, returning [quotient, remainder].
 * Works over Z/nZ if modulus provided; otherwise over Q (uses integer arithmetic when possible).
 */
export function polyDiv(a: Polynomial, b: Polynomial, modulus?: number): [Polynomial, Polynomial] {
  const n = modulus ?? 0
  const trimmedA = trimPoly(a)
  const trimmedB = trimPoly(b)

  if (trimmedB.length === 0) {
    throw new Error('Division by zero polynomial')
  }

  let remainder = [...trimmedA]
  const quotient: Polynomial = new Array(Math.max(0, trimmedA.length - trimmedB.length + 1)).fill(0)

  while (remainder.length >= trimmedB.length) {
    const degDiff = remainder.length - trimmedB.length
    const leadRem = remainder[remainder.length - 1]
    const leadDiv = trimmedB[trimmedB.length - 1]

    let coeff: number
    if (n > 0) {
      const inv = modInverse(leadDiv, n)
      if (inv === null) break
      coeff = modOp(leadRem * inv, n)
    } else {
      if (leadRem % leadDiv !== 0) break
      coeff = leadRem / leadDiv
    }

    quotient[degDiff] = coeff

    for (let i = 0; i < trimmedB.length; i++) {
      remainder[degDiff + i] -= coeff * trimmedB[i]
      if (n > 0) {
        remainder[degDiff + i] = modOp(remainder[degDiff + i], n)
      }
    }

    remainder = trimPoly(remainder)
  }

  return [trimPoly(quotient), trimPoly(remainder)]
}

/**
 * Compute polynomial modulus: a mod b = remainder of a / b.
 */
export function polyMod(a: Polynomial, b: Polynomial, modulus?: number): Polynomial {
  const [, rem] = polyDiv(a, b, modulus)
  return rem
}

/**
 * Compute GCD of two polynomials using the Euclidean algorithm.
 */
export function polyGCD(a: Polynomial, b: Polynomial, modulus?: number): Polynomial {
  let p = trimPoly(a)
  let q = trimPoly(b)

  while (q.length > 0) {
    const rem = polyMod(p, q, modulus)
    p = q
    q = rem
  }

  // Make monic if possible
  if (modulus && modulus > 0) {
    const lc = leadingCoeff(p)
    const inv = modInverse(lc, modulus)
    if (inv !== null) {
      p = p.map(c => modOp(c * inv, modulus))
    }
  }

  return trimPoly(p)
}

// ============================================================================
// Polynomial Evaluation & Calculus
// ============================================================================

/**
 * Evaluate polynomial at a given point using Horner's method.
 */
export function polyEval(p: Polynomial, x: number, modulus?: number): number {
  const n = modulus ?? 0
  const trimmed = trimPoly(p)

  if (trimmed.length === 0) return n > 0 ? 0 : 0

  let result = trimmed[trimmed.length - 1]
  for (let i = trimmed.length - 2; i >= 0; i--) {
    result = result * x + trimmed[i]
    if (n > 0) result = modOp(result, n)
  }

  return n > 0 ? modOp(result, n) : result
}

/**
 * Compute the formal derivative of a polynomial.
 */
export function polyDerivative(p: Polynomial, modulus?: number): Polynomial {
  const n = modulus ?? 0
  if (p.length <= 1) return []

  const result: Polynomial = []
  for (let i = 1; i < p.length; i++) {
    result.push(n > 0 ? modOp(i * p[i], n) : i * p[i])
  }

  return trimPoly(result)
}

/**
 * Compute the formal integral of a polynomial (constant of integration = 0).
 * Only works over Q (no modulus).
 */
export function polyIntegral(p: Polynomial): Polynomial {
  const trimmed = trimPoly(p)
  if (trimmed.length === 0) return []

  const result: Polynomial = [0] // constant of integration
  for (let i = 0; i < trimmed.length; i++) {
    result.push(trimmed[i] / (i + 1))
  }

  return trimPoly(result)
}

/**
 * Compose two polynomials: (f ∘ g)(x) = f(g(x)).
 */
export function polyCompose(f: Polynomial, g: Polynomial, modulus?: number): Polynomial {
  const n = modulus ?? 0
  const trimmedF = trimPoly(f)

  if (trimmedF.length === 0) return []

  let result: Polynomial = [trimmedF[0]]

  for (let i = trimmedF.length - 1; i >= 1; i--) {
    result = polyMul(result, g, modulus)
    result = polyAdd(result, [trimmedF[i - 1] ?? 0], modulus) // wrong, need f[i] not f[i-1]
  }

  // Redo correctly: result = f[deg]*(g^0) then multiply and add from high to low
  // Actually let me redo this with Horner's method properly
  result = []
  for (let i = 0; i < trimmedF.length; i++) {
    // result += f[i] * g^i
    let gPow: Polynomial = [1]
    for (let j = 0; j < i; j++) {
      gPow = polyMul(gPow, g, modulus)
    }
    const term = gPow.map(c => n > 0 ? modOp(c * trimmedF[i], n) : c * trimmedF[i])
    result = polyAdd(result, trimPoly(term), modulus)
  }

  return trimPoly(result)
}

/**
 * Raise a polynomial to a non-negative integer power.
 */
export function polyPow(p: Polynomial, n: number, modulus?: number): Polynomial {
  if (n < 0) throw new Error('Negative exponent not supported')
  if (n === 0) return [1]
  if (n === 1) return trimPoly(p)

  // Binary exponentiation
  let result: Polynomial = [1]
  let base = trimPoly(p)
  let exp = n

  while (exp > 0) {
    if (exp % 2 === 1) {
      result = polyMul(result, base, modulus)
    }
    base = polyMul(base, base, modulus)
    exp = Math.floor(exp / 2)
  }

  return result
}

// ============================================================================
// Irreducibility
// ============================================================================

/**
 * Check if a polynomial is irreducible over Z/nZ.
 * Uses brute-force trial division for small polynomials.
 */
export function isIrreducible(p: Polynomial, modulus: number): boolean {
  if (modulus <= 1) throw new Error('Modulus must be at least 2')

  const trimmed = trimPoly(p)
  const deg = polyDegree(trimmed)

  if (deg <= 0) return false // constants are not irreducible
  if (deg === 1) return true // all degree-1 polynomials are irreducible

  // Make sure it's not a zero polynomial
  if (trimmed.length === 0) return false

  // Try all monic polynomials of degree 1 to deg/2
  for (let d = 1; d <= Math.floor(deg / 2); d++) {
    // Enumerate all polynomials of degree d over Z/modulusZ
    const divisors = enumPolysOfDegree(d, modulus)
    for (const div of divisors) {
      const [, rem] = polyDiv(trimmed, div, modulus)
      if (rem.length === 0) {
        return false // found a factor
      }
    }
  }

  return true
}

/**
 * Enumerate all polynomials of exact degree d over Z/nZ.
 */
function enumPolysOfDegree(d: number, n: number): Polynomial[] {
  if (d < 0) return []
  if (d === 0) {
    const result: Polynomial[] = []
    for (let c = 1; c < n; c++) {
      result.push([c])
    }
    return result
  }

  // Generate all polynomials of length d+1 with leading coefficient != 0
  const result: Polynomial[] = []
  const current = new Array(d + 1).fill(0)

  function generate(pos: number): void {
    if (pos === d) {
      // Leading coefficient must be non-zero
      for (let c = 1; c < n; c++) {
        current[pos] = c
        result.push([...current])
      }
      return
    }
    for (let c = 0; c < n; c++) {
      current[pos] = c
      generate(pos + 1)
    }
  }

  generate(0)
  return result
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runPolynomialRingTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const p5 = 5 // Z/5Z

  // 1. Polynomial degree
  {
    const poly = [1, 2, 3] // 1 + 2x + 3x^2
    results.push({
      name: 'poly_degree',
      result: polyDegree(poly) === 2
    })
  }

  // 2. Leading coefficient
  {
    const poly = [1, 2, 3]
    results.push({
      name: 'leading_coeff',
      result: leadingCoeff(poly) === 3
    })
  }

  // 3. Zero polynomial degree
  {
    results.push({
      name: 'zero_poly_degree',
      result: polyDegree([]) === -1
    })
  }

  // 4. Polynomial addition
  {
    const a = [1, 2, 3] // 1 + 2x + 3x^2
    const b = [4, 5, 6] // 4 + 5x + 6x^2
    const sum = polyAdd(a, b)
    results.push({
      name: 'poly_add',
      result: sum[0] === 5 && sum[1] === 7 && sum[2] === 9
    })
  }

  // 5. Polynomial subtraction
  {
    const a = [4, 5, 6]
    const b = [1, 2, 3]
    const diff = polySub(a, b)
    results.push({
      name: 'poly_sub',
      result: diff[0] === 3 && diff[1] === 3 && diff[2] === 3
    })
  }

  // 6. Polynomial multiplication: (1+x)(1-x) = 1 - x^2
  {
    const a = [1, 1] // 1 + x
    const b = [1, -1] // 1 - x
    const prod = polyMul(a, b)
    results.push({
      name: 'poly_mul',
      result: polyDegree(prod) === 2 && prod[0] === 1 && prod[1] === 0 && prod[2] === -1
    })
  }

  // 7. Polynomial division: (x^2 - 1) / (x - 1) = x + 1
  {
    const a = [-1, 0, 1] // x^2 - 1
    const b = [-1, 1] // x - 1
    const [q, r] = polyDiv(a, b)
    results.push({
      name: 'poly_div',
      result: r.length === 0 && q[0] === 1 && q[1] === 1
    })
  }

  // 8. Polynomial mod: (x^2 + 1) mod (x + 1) = 2
  {
    const a = [1, 0, 1] // x^2 + 1
    const b = [1, 1] // x + 1
    const rem = polyMod(a, b)
    results.push({
      name: 'poly_mod',
      result: rem.length === 1 && rem[0] === 2
    })
  }

  // 9. Polynomial GCD: gcd(x^2 - 1, x - 1) = x - 1
  {
    const a = [-1, 0, 1] // x^2 - 1
    const b = [-1, 1] // x - 1
    const g = polyGCD(a, b)
    results.push({
      name: 'poly_gcd',
      result: polyDegree(g) === 1
    })
  }

  // 10. Polynomial evaluation
  {
    const poly = [1, 2, 3] // 1 + 2x + 3x^2
    const val = polyEval(poly, 2) // 1 + 4 + 12 = 17
    results.push({
      name: 'poly_eval',
      result: val === 17
    })
  }

  // 11. Polynomial derivative: d/dx(3 + 2x + x^2) = 2 + 2x
  {
    const poly = [3, 2, 1] // 3 + 2x + x^2
    const deriv = polyDerivative(poly)
    results.push({
      name: 'poly_derivative',
      result: deriv[0] === 2 && deriv[1] === 2
    })
  }

  // 12. Polynomial integral: integral of (3 + 2x) = 3x + x^2
  {
    const poly = [3, 2] // 3 + 2x
    const integ = polyIntegral(poly)
    results.push({
      name: 'poly_integral',
      result: integ[0] === 0 && integ[1] === 3 && integ[2] === 1
    })
  }

  // 13. Polynomial compose: f(x) = 1 + x^2, g(x) = 1 + x, f(g(x)) = 1 + (1+x)^2 = 2 + 2x + x^2
  {
    const f = [1, 0, 1] // 1 + x^2
    const g = [1, 1] // 1 + x
    const comp = polyCompose(f, g)
    results.push({
      name: 'poly_compose',
      result: comp[0] === 2 && comp[1] === 2 && comp[2] === 1
    })
  }

  // 14. Polynomial power: (1+x)^3 = 1 + 3x + 3x^2 + x^3
  {
    const poly = [1, 1] // 1 + x
    const powered = polyPow(poly, 3)
    results.push({
      name: 'poly_pow',
      result: powered[0] === 1 && powered[1] === 3 && powered[2] === 3 && powered[3] === 1
    })
  }

  // 15. Is irreducible: x^2 + 1 is irreducible over Z/3Z
  {
    const poly = [1, 0, 1] // x^2 + 1 over Z/3Z
    results.push({
      name: 'is_irreducible_x2_1_mod3',
      result: isIrreducible(poly, 3) === true
    })
  }

  // 16. Not irreducible: x^2 - 1 = (x-1)(x+1) over Z/5Z
  {
    const poly = [-1, 0, 1] // x^2 - 1 over Z/5Z
    // Need to convert to mod 5: -1 ≡ 4
    const polyMod5 = polyFromCoeffs([-1, 0, 1], 5) // [4, 0, 1]
    results.push({
      name: 'is_not_irreducible_x2_1_mod5',
      result: isIrreducible(polyMod5, 5) === false
    })
  }

  // 17. Is monic
  {
    const poly = [2, 1] // 2 + x, monic
    results.push({
      name: 'is_monic',
      result: isMonic(poly) === true
    })
  }

  // 18. Not monic
  {
    const poly = [2, 3] // 2 + 3x, not monic
    results.push({
      name: 'is_not_monic',
      result: isMonic(poly) === false
    })
  }

  // 19. Constant poly
  {
    const c = constantPoly(5)
    results.push({
      name: 'constant_poly',
      result: c.length === 1 && c[0] === 5
    })
  }

  // 20. Variable poly
  {
    const v = variablePoly()
    results.push({
      name: 'variable_poly',
      result: v[0] === 0 && v[1] === 1
    })
  }

  // 21. Poly from roots: roots [1, -1] => (x-1)(x+1) = x^2 - 1
  {
    const p = polyFromRoots([1, -1])
    results.push({
      name: 'poly_from_roots',
      result: p[0] === -1 && p[1] === 0 && p[2] === 1
    })
  }

  // 22. Poly toString
  {
    const poly = [1, 2, 3] // 1 + 2x + 3x^2
    const s = polyToString(poly)
    results.push({
      name: 'poly_to_string',
      result: s === '3x^2 + 2x + 1'
    })
  }

  // 23. Polynomial operations over Z/5Z: addition
  {
    const a = polyFromCoeffs([3, 4], 5) // 3 + 4x in Z/5Z
    const b = polyFromCoeffs([2, 3], 5) // 2 + 3x in Z/5Z
    const sum = polyAdd(a, b, 5) // 5 + 7x = 0 + 2x in Z/5Z
    results.push({
      name: 'poly_add_mod5',
      result: sum[0] === 0 && sum[1] === 2
    })
  }

  // 24. Polynomial operations over Z/5Z: multiplication
  {
    const a = polyFromCoeffs([1, 1], 5) // 1 + x
    const b = polyFromCoeffs([1, -1], 5) // 1 - x = 1 + 4x in Z/5Z
    const prod = polyMul(a, b, 5) // (1+x)(1+4x) = 1 + 5x + 4x^2 = 1 + 4x^2 in Z/5Z
    results.push({
      name: 'poly_mul_mod5',
      result: prod[0] === 1 && prod[1] === 0 && prod[2] === 4
    })
  }

  // 25. Polynomial eval over Z/5Z
  {
    const poly = polyFromCoeffs([1, 2, 3], 5) // 1 + 2x + 3x^2
    const val = polyEval(poly, 2, 5) // 1 + 4 + 12 = 17 mod 5 = 2
    results.push({
      name: 'poly_eval_mod5',
      result: val === 2
    })
  }

  // 26. Polynomial div over Z/5Z
  {
    const a = polyFromCoeffs([1, 0, 1], 5) // 1 + x^2
    const b = polyFromCoeffs([1, 1], 5) // 1 + x
    const [q, r] = polyDiv(a, b, 5)
    // (1 + x^2) / (1 + x) = x + 4 remainder 2 in Z/5Z
    // Check: (x+4)(1+x) + 2 = x + x^2 + 4 + 4x + 2 = x^2 + 5x + 6 = x^2 + 0x + 1 mod 5
    results.push({
      name: 'poly_div_mod5',
      result: r.length > 0 && r[0] === 2 && q.length === 2 && q[0] === 4 && q[1] === 1
    })
  }

  // 27. Polynomial GCD over Z/5Z
  {
    const a = polyFromCoeffs([-1, 0, 1], 5) // 4 + x^2 in Z/5Z
    const b = polyFromCoeffs([-1, 1], 5) // 4 + x in Z/5Z
    const g = polyGCD(a, b, 5)
    results.push({
      name: 'poly_gcd_mod5',
      result: polyDegree(g) >= 0
    })
  }

  // 28. Environment check
  {
    const env = createPolynomialRingEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('PolynomialRing') && env.has('Coeff') && env.has('Degree') &&
              env.has('Irreducible') && env.has('Monic')
    })
  }

  // 29. Irreducible degree-1 polynomial over Z/2Z
  {
    const poly = polyFromCoeffs([1, 1], 2) // 1 + x in Z/2Z
    results.push({
      name: 'irreducible_deg1_z2',
      result: isIrreducible(poly, 2) === true
    })
  }

  // 30. x^2 + x + 1 is irreducible over Z/2Z
  {
    const poly = polyFromCoeffs([1, 1, 1], 2) // 1 + x + x^2 in Z/2Z
    results.push({
      name: 'irreducible_x2_x_1_z2',
      result: isIrreducible(poly, 2) === true
    })
  }

  // 31. x^2 + 1 is NOT irreducible over Z/2Z (it equals (x+1)^2)
  {
    const poly = polyFromCoeffs([1, 0, 1], 2) // x^2 + 1 in Z/2Z
    results.push({
      name: 'not_irreducible_x2_1_z2',
      result: isIrreducible(poly, 2) === false
    })
  }

  return results
}
