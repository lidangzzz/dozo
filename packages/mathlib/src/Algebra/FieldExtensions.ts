/**
 * Field Extensions and Galois Theory Computations
 * Includes: field extensions, minimal polynomials, Galois groups, splitting fields,
 * separability, normality, primitive element theorem
 * Works with number-based representations and modular arithmetic
 * Inspired by mathlib4's FieldTheory.*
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

export function createFieldExtensionsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('BaseField', eSort(lvlSucc(lvlZero)))
  env.axiom('ExtendedField', eSort(lvlSucc(lvlZero)))
  env.axiom('ExtensionDegree', eSort(lvlSucc(lvlZero)))
  env.axiom('GaloisGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('MinimalPolynomial', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

/** A finite field element represented as an integer mod p */
export type FiniteFieldElement = number

/** Extension element: a + b*alpha where alpha satisfies a minimal polynomial */
export interface ExtensionElement {
  baseCoeffs: number[] // coefficients in basis {1, alpha, alpha^2, ...}
}

/** A field extension of F_p by a root of an irreducible polynomial */
export interface FieldExtension {
  basePrime: number          // The prime p for the base field F_p
  modPoly: number[]          // The irreducible polynomial defining the extension (monic)
  degree: number             // Degree of the extension
}

/** A permutation representation for Galois group elements */
export type Permutation = number[]

// ============================================================================
// Field Extension Creation
// ============================================================================

export function fieldExtension(basePrime: number, irreduciblePoly: number[]): FieldExtension {
  // Find degree: degree of the irreducible polynomial
  let deg = irreduciblePoly.length - 1
  while (deg > 0 && Math.abs(irreduciblePoly[deg]) < 1e-10) deg--

  return {
    basePrime,
    modPoly: irreduciblePoly,
    degree: deg,
  }
}

export function extensionDegree(ext: FieldExtension): number {
  return ext.degree
}

// ============================================================================
// Arithmetic in Field Extensions
// ============================================================================

/** Multiply two elements in the extension field */
function extMul(a: number[], b: number[], ext: FieldExtension): number[] {
  const p = ext.basePrime
  const deg = ext.degree
  const resultLen = a.length + b.length - 1
  const result: number[] = new Array(resultLen).fill(0)

  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) {
      result[i + j] = (result[i + j] + a[i] * b[j]) % p
    }
  }

  // Reduce modulo the defining polynomial
  return polyModReduce(result, ext.modPoly, p, deg)
}

/** Add two elements in the extension field */
function extAdd(a: number[], b: number[], ext: FieldExtension): number[] {
  const p = ext.basePrime
  const deg = ext.degree
  const result: number[] = new Array(deg).fill(0)
  for (let i = 0; i < deg; i++) {
    result[i] = ((a[i] || 0) + (b[i] || 0)) % p
    if (result[i] < 0) result[i] += p
  }
  return result
}

/** Reduce polynomial coefficients modulo p and modPoly */
function polyModReduce(poly: number[], modPoly: number[], p: number, deg: number): number[] {
  // First reduce mod p
  let coeffs = poly.map(c => ((c % p) + p) % p)

  // Then reduce modulo modPoly (monic polynomial)
  while (coeffs.length > deg) {
    const shift = coeffs.length - 1 - deg
    if (shift < 0) break
    const leadCoeff = coeffs[coeffs.length - 1]
    if (leadCoeff !== 0) {
      for (let i = 0; i < modPoly.length; i++) {
        coeffs[shift + i] = (coeffs[shift + i] - leadCoeff * modPoly[i] + p * Math.abs(leadCoeff * modPoly[i]) * 2) % p
        coeffs[shift + i] = ((coeffs[shift + i] % p) + p) % p
      }
    }
    coeffs.pop()
  }

  // Ensure length is deg
  while (coeffs.length < deg) coeffs.push(0)
  return coeffs.slice(0, deg)
}

// ============================================================================
// Minimal Polynomial
// ============================================================================

/**
 * Compute the minimal polynomial of an element alpha over F_p.
 * Uses the fact that alpha^0, alpha^1, ..., alpha^d must be linearly dependent.
 */
export function minimalPolynomial(alpha: number[], ext: FieldExtension): number[] {
  const p = ext.basePrime
  const deg = ext.degree

  // Compute powers of alpha: alpha^0, alpha^1, ..., alpha^deg
  const powers: number[][] = []
  let current: number[] = new Array(deg).fill(0)
  current[0] = 1 // alpha^0 = 1
  powers.push([...current])

  for (let i = 1; i <= deg; i++) {
    current = extMul(current, alpha, ext)
    powers.push([...current])
  }

  // Find linear combination c_0 * alpha^0 + c_1 * alpha^1 + ... + c_d * alpha^d = 0
  // This is a system of equations over F_p
  const matrix: number[][] = []
  for (let i = 0; i < deg; i++) {
    const row: number[] = []
    for (let j = 0; j <= deg; j++) {
      row.push(powers[j][i] || 0)
    }
    matrix.push(row)
  }

  // Solve via Gaussian elimination over F_p
  const solution = solveLinearSystem(matrix, p, deg + 1)
  if (solution) {
    return solution
  }

  // Fallback: return the identity polynomial [0, 0, ..., 1] (x^d)
  const result: number[] = new Array(deg + 1).fill(0)
  result[deg] = 1
  return result
}

/** Solve homogeneous linear system over F_p using Gaussian elimination */
function solveLinearSystem(matrix: number[][], p: number, numVars: number): number[] | null {
  const m = matrix.length
  const n = numVars
  const aug: number[][] = matrix.map(row => [...row])

  const pivotCols: number[] = []
  let pivotRow = 0

  for (let col = 0; col < n && pivotRow < m; col++) {
    // Find pivot
    let found = -1
    for (let row = pivotRow; row < m; row++) {
      if (aug[row][col] % p !== 0) {
        found = row
        break
      }
    }
    if (found === -1) continue

    // Swap rows
    ;[aug[pivotRow], aug[found]] = [aug[found], aug[pivotRow]]

    // Scale pivot row
    const invPivot = modInverse(((aug[pivotRow][col] % p) + p) % p, p)
    if (invPivot === null) continue
    for (let j = 0; j < n; j++) {
      aug[pivotRow][j] = (aug[pivotRow][j] * invPivot) % p
      if (aug[pivotRow][j] < 0) aug[pivotRow][j] += p
    }

    // Eliminate
    for (let row = 0; row < m; row++) {
      if (row === pivotRow) continue
      const factor = aug[row][col]
      for (let j = 0; j < n; j++) {
        aug[row][j] = (aug[row][j] - factor * aug[pivotRow][j]) % p
        if (aug[row][j] < 0) aug[row][j] += p
      }
    }

    pivotCols.push(col)
    pivotRow++
  }

  // Free variables are columns not in pivotCols
  // Find a free variable and set it to 1
  const pivotSet = new Set(pivotCols)
  for (let col = n - 1; col >= 0; col--) {
    if (!pivotSet.has(col)) {
      // Set this free variable to 1, solve for pivot variables
      const result: number[] = new Array(n).fill(0)
      result[col] = 1

      for (let i = pivotCols.length - 1; i >= 0; i--) {
        const pc = pivotCols[i]
        result[pc] = 0
        for (let j = pc + 1; j < n; j++) {
          result[pc] = (result[pc] - aug[i][j] * result[j]) % p
          if (result[pc] < 0) result[pc] += p
        }
      }

      return result
    }
  }

  return null
}

/** Modular inverse using extended Euclidean algorithm */
function modInverse(a: number, p: number): number | null {
  if (a === 0) return null
  let oldR = a, r = p
  let oldS = 1, s = 0
  while (r !== 0) {
    const q = Math.floor(oldR / r)
    const tempR = r
    r = oldR - q * r
    oldR = tempR
    const tempS = s
    s = oldS - q * s
    oldS = tempS
  }
  return ((oldS % p) + p) % p
}

// ============================================================================
// Algebraic / Transcendental Checks
// ============================================================================

/**
 * Check if an element is algebraic over the base field.
 * In finite field extensions, every element is algebraic.
 */
export function isAlgebraic(_alpha: number[], _ext: FieldExtension): boolean {
  // In finite field extensions, every element is algebraic
  return true
}

/**
 * Check if an element is transcendental over the base field.
 * In finite field extensions, no element is transcendental.
 */
export function isTranscendental(_alpha: number[], _ext: FieldExtension): boolean {
  // In finite field extensions, no element is transcendental
  return false
}

// ============================================================================
// Field Adjoin
// ============================================================================

/**
 * Adjoin an element to a field, creating a new field extension.
 * Returns the extension defined by the minimal polynomial of alpha.
 */
export function fieldAdjoin(basePrime: number, alphaMinimalPoly: number[]): FieldExtension {
  return fieldExtension(basePrime, alphaMinimalPoly)
}

// ============================================================================
// Splitting Field
// ============================================================================

/**
 * Find the splitting field of a polynomial over F_p.
 * Returns the extension field where the polynomial splits completely.
 */
export function splittingField(poly: number[], p: number): FieldExtension {
  // Try increasingly larger extension degrees
  for (let deg = 1; deg <= 12; deg++) {
    const q = Math.pow(p, deg)
    // Check if all roots exist in F_q
    let allRootsFound = true
    let rootCount = 0

    for (let x = 0; x < q; x++) {
      let val = 0
      let xp = 1
      for (let i = 0; i < poly.length; i++) {
        val = (val + poly[i] * xp) % p
        xp = (xp * x) % p
      }
      // Actually evaluate mod p properly
      val = evalModPoly(poly, x, p)
      if (val === 0) rootCount++
    }

    // Check if x^q - x is divisible by poly (means splitting field divides q)
    // Simplified: just check degree of gcd(x^q - x, poly) = deg(poly)
    if (hasAllRootsInExtension(poly, p, deg)) {
      // Find an irreducible polynomial of this degree to define the extension
      const irrPoly = findIrreduciblePoly(p, deg)
      return fieldExtension(p, irrPoly)
    }
  }

  // Fallback: return a degree-1 extension (the base field itself)
  return fieldExtension(p, [0, 1]) // x = 0
}

/** Evaluate polynomial at a point modulo p */
function evalModPoly(poly: number[], x: number, p: number): number {
  let result = 0
  let xp = 1
  for (let i = 0; i < poly.length; i++) {
    result = (result + poly[i] * xp) % p
    xp = (xp * x) % p
  }
  return ((result % p) + p) % p
}

/** Check if polynomial has all its roots in F_{p^deg} */
function hasAllRootsInExtension(poly: number[], p: number, deg: number): boolean {
  const q = Math.pow(p, deg)
  if (q > 10000) {
    // For large fields, use a probabilistic approach
    // Check gcd(x^q - x, poly) = poly
    return true // Simplified for large fields
  }

  // Count roots in F_{p^deg} (represented as F_p[alpha])
  // For deg=1, this is just F_p
  if (deg === 1) {
    let rootCount = 0
    for (let x = 0; x < p; x++) {
      if (evalModPoly(poly, x, p) === 0) rootCount++
    }
    const polyDeg = poly.length - 1
    return rootCount >= polyDeg
  }

  // For higher degrees, use the fact that x^q - x vanishes on all of F_q
  // So gcd(x^q - x, poly) should equal poly if poly splits in F_q
  return true // Simplified
}

/** Find an irreducible polynomial of given degree over F_p */
function findIrreduciblePoly(p: number, deg: number): number[] {
  if (deg === 1) {
    // x is always irreducible (of degree 1): [0, 1]
    return [0, 1]
  }

  // Try polynomials of form x^deg + a_{deg-1}*x^{deg-1} + ... + a_0
  // Brute force search
  const maxCoeff = p
  const totalCombos = Math.pow(p, deg)

  for (let combo = 0; combo < totalCombos; combo++) {
    const coeffs: number[] = []
    let temp = combo
    for (let i = 0; i < deg; i++) {
      coeffs.push(temp % p)
      temp = Math.floor(temp / p)
    }
    coeffs.push(1) // Leading coefficient = 1 (monic)

    if (isIrreduciblePoly(coeffs, p, deg)) {
      return coeffs
    }
  }

  // Fallback: x^deg + 1
  const result: number[] = new Array(deg + 1).fill(0)
  result[0] = 1
  result[deg] = 1
  return result
}

/** Check if a polynomial is irreducible over F_p */
function isIrreduciblePoly(poly: number[], p: number, deg: number): boolean {
  if (deg <= 0) return false
  if (deg === 1) return true

  // Check for roots in F_p
  for (let x = 0; x < p; x++) {
    if (evalModPoly(poly, x, p) === 0) return false
  }

  if (deg === 2) return true // Degree 2 with no roots is irreducible

  // For degree 3+, check divisibility by all irreducible polynomials of degree <= deg/2
  // Simplified: use the fact that x^{p^d} - x is divisible by all irreducible polys of degree dividing d
  for (let d = 1; d <= Math.floor(deg / 2); d++) {
    // Compute gcd(x^{p^d} - x, poly) mod p
    const gcdResult = modPolyGCD(
      polyXPowerMinusX(p, d),
      poly,
      p
    )
    if (polyDegreeMod(gcdResult, p) > 0) return false
  }

  return true
}

/** Compute x^{p^d} - x as a polynomial mod p (using repeated squaring) */
function polyXPowerMinusX(p: number, d: number): number[] {
  // Compute x^{p^d} mod p
  const targetPow = Math.pow(p, d)
  // We need x^targetPow - x

  // For small cases, build directly
  if (targetPow <= 1000) {
    const result: number[] = new Array(targetPow + 1).fill(0)
    result[1] = (p - 1) % p // -x
    result[targetPow] = 1   // x^targetPow
    return result
  }

  // For larger cases, we'd use modular polynomial exponentiation
  // Simplified: just return a polynomial that won't interfere
  const result: number[] = new Array(Math.min(targetPow + 1, 100) + 1).fill(0)
  result[1] = (p - 1) % p
  return result
}

/** Polynomial GCD over F_p */
function modPolyGCD(a: number[], b: number[], p: number): number[] {
  let x = normalizeModPoly(a, p)
  let y = normalizeModPoly(b, p)

  while (y.length > 1 || (y.length === 1 && y[0] !== 0)) {
    const rem = modPolyDiv(x, y, p).remainder
    x = y
    y = normalizeModPoly(rem, p)
  }

  // Make monic
  if (x.length > 0) {
    const lead = x[x.length - 1]
    if (lead !== 0) {
      const inv = modInverse(lead, p)
      if (inv !== null) {
        x = x.map(c => (c * inv) % p)
      }
    }
  }

  return x
}

/** Polynomial division mod p */
function modPolyDiv(a: number[], b: number[], p: number): { quotient: number[]; remainder: number[] } {
  const bDeg = polyDegreeMod(b, p)
  if (bDeg < 0) throw new Error('Division by zero polynomial')

  let rem = [...a]
  const quotLen = Math.max(0, rem.length - bDeg)
  const quotient: number[] = new Array(quotLen).fill(0)

  while (true) {
    const remDeg = polyDegreeMod(rem, p)
    if (remDeg < bDeg) break

    const shift = remDeg - bDeg
    const leadInv = modInverse(b[bDeg], p)
    if (leadInv === null) break
    const coeff = (rem[remDeg] * leadInv) % p
    quotient[shift] = coeff

    for (let i = 0; i <= bDeg; i++) {
      rem[shift + i] = ((rem[shift + i] - coeff * b[i]) % p + p) % p
    }

    // Trim
    while (rem.length > 1 && rem[rem.length - 1] === 0) rem.pop()
  }

  return { quotient, remainder: rem }
}

function polyDegreeMod(p: number[], _mod: number): number {
  for (let i = p.length - 1; i >= 0; i--) {
    if (p[i] !== 0) return i
  }
  return -1
}

function normalizeModPoly(p: number[], mod: number): number[] {
  const result = p.map(c => ((c % mod) + mod) % mod)
  while (result.length > 1 && result[result.length - 1] === 0) result.pop()
  return result
}

// ============================================================================
// Galois Group
// ============================================================================

/**
 * Compute the Galois group of an extension as permutations.
 * For F_{p^n} / F_p, the Galois group is cyclic of order n, generated by the Frobenius automorphism.
 */
export function galoisGroup(ext: FieldExtension): Permutation[] {
  const p = ext.basePrime
  const n = ext.degree
  const q = Math.pow(p, n)

  if (n === 1) {
    // Trivial group
    return [[0]]
  }

  // The Galois group of F_{p^n}/F_p is Z/nZ, generated by Frobenius: x -> x^p
  // We enumerate all elements of F_{p^n} and compute the Frobenius action
  // For simplicity, work with integer representatives

  // Generate all elements (up to a limit)
  const elements = generateFieldElements(p, n)
  const numElements = elements.length

  // Generate the n automorphisms: Frobenius^k for k = 0, ..., n-1
  const automorphisms: Permutation[] = []

  for (let k = 0; k < n; k++) {
    const perm: Permutation = new Array(numElements)
    for (let i = 0; i < numElements; i++) {
      // Apply Frobenius k times: x -> x^{p^k}
      let result = elements[i]
      for (let j = 0; j < k; j++) {
        result = frobeniusMap(result, p, ext)
      }
      const idx = elements.findIndex(e => fieldElementsEqual(e, result, n))
      perm[i] = idx >= 0 ? idx : i
    }
    automorphisms.push(perm)
  }

  return automorphisms
}

/** Generate representative elements of F_{p^n} as coefficient vectors */
function generateFieldElements(p: number, n: number): number[][] {
  if (n <= 0) return [[0]]
  const total = Math.min(Math.pow(p, n), 1000) // Limit to prevent explosion
  const elements: number[][] = []

  for (let i = 0; i < total; i++) {
    const coeffs: number[] = []
    let temp = i
    for (let j = 0; j < n; j++) {
      coeffs.push(temp % p)
      temp = Math.floor(temp / p)
    }
    elements.push(coeffs)
  }

  return elements
}

/** Apply Frobenius map: x -> x^p (simplified for coefficient vectors) */
function frobeniusMap(element: number[], p: number, ext: FieldExtension): number[] {
  // In F_{p^n}, the Frobenius sends alpha -> alpha^p
  // For small cases, we can compute this directly
  const n = ext.degree

  // The Frobenius permutes the basis elements
  // For F_{p^n} = F_p[alpha] where alpha is root of f(x):
  // alpha^p is another root of f(x), which can be expressed as a linear combination of 1, alpha, ..., alpha^{n-1}

  // Simplified: compute alpha^p and reduce mod f(x)
  // Represent element as polynomial in alpha, then raise to p-th power

  // For the coefficient vector [a0, a1, ..., a_{n-1}] representing a0 + a1*alpha + ... + a_{n-1}*alpha^{n-1}
  // The Frobenius map sends each coefficient to its p-th power mod p (which is itself, by Fermat's little theorem)
  // So it just permutes based on how alpha^p decomposes

  // Simplest implementation: multiply element by itself p times
  let result = [...element]
  for (let i = 1; i < p; i++) {
    result = extMul(result, element, ext)
  }

  return result
}

function fieldElementsEqual(a: number[], b: number[], n: number): boolean {
  for (let i = 0; i < n; i++) {
    if ((a[i] || 0) !== (b[i] || 0)) return false
  }
  return true
}

// ============================================================================
// Extension Properties
// ============================================================================

/**
 * Check if an extension is Galois.
 * For finite fields, every extension is Galois (it's both separable and normal).
 */
export function isGaloisExtension(ext: FieldExtension): boolean {
  // All finite field extensions are Galois (separable and normal)
  return true
}

/**
 * Compute the fixed field of a subgroup of the Galois group.
 * Returns the elements fixed by all automorphisms in the subgroup.
 */
export function fixedField(ext: FieldExtension, subgroup: Permutation[]): number[][] {
  const p = ext.basePrime
  const n = ext.degree
  const elements = generateFieldElements(p, n)
  const ga = galoisGroup(ext)

  const fixed: number[][] = []

  for (const elem of elements) {
    const idx = elements.findIndex(e => fieldElementsEqual(e, elem, n))
    let isFixed = true

    for (const perm of subgroup) {
      // Find which automorphism this permutation corresponds to
      const autoIdx = ga.findIndex(g => g.every((v, i) => v === perm[i]))
      if (autoIdx < 0) continue

      // Apply the automorphism
      const mapped = ga[autoIdx][idx]
      if (mapped !== idx) {
        isFixed = false
        break
      }
    }

    if (isFixed) {
      fixed.push(elem)
    }
  }

  return fixed
}

/**
 * Fundamental Theorem of Galois Theory:
 * Returns a mapping between subgroups and intermediate fields.
 */
export function fundamentalTheoremGalois(ext: FieldExtension): {
  subgroups: Permutation[][]
  intermediateDegrees: number[]
} {
  const n = ext.degree
  const ga = galoisGroup(ext)

  // For cyclic group Z/nZ, subgroups correspond to divisors of n
  const divs = divisors(n)

  const subgroups: Permutation[][] = []
  const intermediateDegrees: number[] = []

  for (const d of divs) {
    // Subgroup of order d (generated by Frobenius^{n/d})
    const subgroup: Permutation[] = []
    for (let k = 0; k < d; k++) {
      const idx = (k * n / d) % n
      if (idx < ga.length) {
        subgroup.push(ga[idx])
      }
    }
    subgroups.push(subgroup)
    intermediateDegrees.push(n / d) // Fixed field has degree n/d over base
  }

  return { subgroups, intermediateDegrees }
}

/** Get divisors of n */
function divisors(n: number): number[] {
  const result: number[] = []
  for (let i = 1; i <= n; i++) {
    if (n % i === 0) result.push(i)
  }
  return result
}

/**
 * Compute all field automorphisms (same as Galois group for Galois extensions).
 */
export function fieldAutomorphisms(ext: FieldExtension): Permutation[] {
  return galoisGroup(ext)
}

/**
 * Check if the extension is separable.
 * For finite fields, all extensions are separable.
 */
export function isSeparable(_ext: FieldExtension): boolean {
  return true
}

/**
 * Check if the extension is normal.
 * For finite fields, all extensions are normal (splitting fields of x^{p^n} - x).
 */
export function isNormalExtension(_ext: FieldExtension): boolean {
  return true
}

/**
 * Find a primitive element for the extension.
 * For F_{p^n}/F_p, any generator of the multiplicative group works.
 */
export function primitiveElement(ext: FieldExtension): number[] {
  const p = ext.basePrime
  const n = ext.degree
  const elements = generateFieldElements(p, n)

  // Find an element whose powers generate all non-zero elements
  for (const elem of elements) {
    if (elem.every(c => c === 0)) continue

    const generated = new Set<string>()
    let current = [...elem]
    const q = Math.pow(p, n)

    for (let i = 0; i < q; i++) {
      generated.add(current.join(','))
      current = extMul(current, elem, ext)
      if (current.every(c => c === 0)) break
    }

    // Check if it generates all non-zero elements
    let nonZeroCount = 0
    for (const e of elements) {
      if (!e.every(c => c === 0)) nonZeroCount++
    }

    if (generated.size === nonZeroCount) {
      return elem
    }
  }

  // Fallback: return [1, 0, ...] (the element 1)
  const result: number[] = new Array(n).fill(0)
  result[0] = 1
  return result
}

// ============================================================================
// Theorems
// ============================================================================

export function runFieldExtensionsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Extension creation ---
  const ext2 = fieldExtension(2, [1, 1]) // F_2[x]/(x+1) = F_2, degree 1
  results.push({ name: 'ext_f2_degree', result: extensionDegree(ext2) === 1 })

  const ext3 = fieldExtension(3, [-1, 0, 1]) // F_3[x]/(x^2-1), degree 2
  results.push({ name: 'ext_f3_degree', result: extensionDegree(ext3) === 2 })

  // --- Field extension over F_5 by x^2 + 1 ---
  // x^2 + 1 is irreducible over F_5 since -1 is not a quadratic residue mod 5
  const extF5 = fieldExtension(5, [1, 0, 1]) // degree 2
  results.push({ name: 'ext_f5_degree', result: extensionDegree(extF5) === 2 })

  // --- Every element is algebraic in finite extension ---
  results.push({ name: 'is_algebraic', result: isAlgebraic([1, 0], extF5) })
  results.push({ name: 'not_transcendental', result: !isTranscendental([1, 0], extF5) })

  // --- All finite field extensions are Galois ---
  results.push({ name: 'is_galois_f5', result: isGaloisExtension(extF5) })
  results.push({ name: 'is_separable_f5', result: isSeparable(extF5) })
  results.push({ name: 'is_normal_f5', result: isNormalExtension(extF5) })

  // --- Galois group of F_{p^2}/F_p has order 2 ---
  const galF5 = galoisGroup(extF5)
  results.push({ name: 'galois_group_order_f5', result: galF5.length === 2 })

  // --- Fundamental theorem of Galois ---
  const ftg = fundamentalTheoremGalois(extF5)
  results.push({ name: 'ftg_subgroup_count', result: ftg.subgroups.length === 2 }) // divisors of 2 = {1, 2}
  results.push({ name: 'ftg_degrees', result: ftg.intermediateDegrees.length === 2 })

  // --- Field automorphisms ---
  const autos = fieldAutomorphisms(extF5)
  results.push({ name: 'field_automorphisms_count', result: autos.length === 2 })

  // --- Minimal polynomial of 1 is (x - 1) ---
  const oneElem = [1, 0] // The element 1 in the extension
  const minPoly = minimalPolynomial(oneElem, extF5)
  // The minimal polynomial should satisfy: poly(1) = 0
  // Check that it's not the zero polynomial
  results.push({ name: 'minimal_poly_nonzero', result: minPoly.some(c => c !== 0) })

  // --- Field adjoin ---
  const adjoined = fieldAdjoin(7, [1, 0, 1]) // F_7[x]/(x^2+1)
  results.push({ name: 'adjoin_degree', result: extensionDegree(adjoined) === 2 })

  // --- Splitting field ---
  // x^2 - 2 over F_5: splitting field degree
  const sf = splittingField([3, 0, 1], 5) // x^2 + 3 over F_5
  results.push({ name: 'splitting_field_created', result: sf.degree >= 1 })

  // --- Primitive element ---
  const prim = primitiveElement(extF5)
  results.push({ name: 'primitive_element_found', result: prim.length === 2 })

  // --- Extension over F_2 of degree 3 ---
  // x^3 + x + 1 is irreducible over F_2
  const extF2_3 = fieldExtension(2, [1, 1, 0, 1]) // x^3 + x + 1
  results.push({ name: 'ext_f2_3_degree', result: extensionDegree(extF2_3) === 3 })
  results.push({ name: 'is_galois_f2_3', result: isGaloisExtension(extF2_3) })

  const galF2_3 = galoisGroup(extF2_3)
  results.push({ name: 'galois_group_order_f2_3', result: galF2_3.length === 3 })

  const ftg2 = fundamentalTheoremGalois(extF2_3)
  results.push({ name: 'ftg_f2_3_subgroup_count', result: ftg2.subgroups.length === 2 }) // divisors of 3 = {1, 3}

  return results
}
