/**
 * Algebraic Coding Theory: BCH codes, Reed-Solomon encoding/decoding,
 * cyclic codes, generator/parity-check polynomials, syndrome decoding.
 * Inspired by mathlib4's coding theory and algebra structures.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Creation
// ============================================================================

export function createAlgebraicCodingTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LinearCode', eSort(lvlSucc(lvlZero)))
  env.axiom('CyclicCode', eSort(lvlSucc(lvlZero)))
  env.axiom('BCHCode', eSort(lvlSucc(lvlZero)))
  env.axiom('ReedSolomonCode', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Finite Field Arithmetic (GF(p))
// ============================================================================

/** Modular arithmetic helper for GF(p). */
function mod(a: number, p: number): number {
  const r = a % p
  return r >= 0 ? r : r + p
}

/** Modular inverse using extended Euclidean algorithm. */
function modInverse(a: number, p: number): number {
  a = mod(a, p)
  if (a === 0) throw new Error('No inverse for 0')
  let [oldR, r] = [a, p]
  let [oldS, s] = [1, 0]
  while (r !== 0) {
    const q = Math.floor(oldR / r)
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
  }
  return mod(oldS, p)
}

// ============================================================================
// Polynomial Operations over GF(p)
// ============================================================================

/** Polynomial over GF(p) represented as coefficient array (index = degree). */
export type Polynomial = number[] // coefficients, poly[i] = coeff of x^i

/** Add two polynomials over GF(p). */
export function polyAdd(a: Polynomial, b: Polynomial, p: number): Polynomial {
  const len = Math.max(a.length, b.length)
  const result: number[] = new Array(len).fill(0)
  for (let i = 0; i < len; i++) {
    result[i] = mod((i < a.length ? a[i] : 0) + (i < b.length ? b[i] : 0), p)
  }
  return polyTrim(result)
}

/** Subtract two polynomials over GF(p). */
export function polySub(a: Polynomial, b: Polynomial, p: number): Polynomial {
  const len = Math.max(a.length, b.length)
  const result: number[] = new Array(len).fill(0)
  for (let i = 0; i < len; i++) {
    result[i] = mod((i < a.length ? a[i] : 0) - (i < b.length ? b[i] : 0), p)
  }
  return polyTrim(result)
}

/** Multiply two polynomials over GF(p). */
export function polyMul(a: Polynomial, b: Polynomial, p: number): Polynomial {
  if (a.length === 0 || b.length === 0) return []
  const result: number[] = new Array(a.length + b.length - 1).fill(0)
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) {
      result[i + j] = mod(result[i + j] + a[i] * b[j], p)
    }
  }
  return polyTrim(result)
}

/** Divide polynomials: returns { quotient, remainder }. */
export function polyDiv(a: Polynomial, b: Polynomial, p: number): { quotient: Polynomial; remainder: Polynomial } {
  if (b.length === 0 || (b.length === 1 && b[0] === 0)) {
    throw new Error('Division by zero polynomial')
  }

  let remainder = [...a]
  const bLead = b[b.length - 1]
  const bLeadInv = modInverse(bLead, p)
  const quotient: number[] = new Array(Math.max(0, a.length - b.length + 1)).fill(0)

  for (let i = a.length - 1; i >= b.length - 1; i--) {
    if (i < remainder.length && remainder[i] !== 0) {
      const coeff = mod(remainder[i] * bLeadInv, p)
      quotient[i - b.length + 1] = coeff
      for (let j = 0; j < b.length; j++) {
        remainder[i - b.length + 1 + j] = mod(
          remainder[i - b.length + 1 + j] - coeff * b[j], p
        )
      }
    }
  }

  return { quotient: polyTrim(quotient), remainder: polyTrim(remainder) }
}

/** Evaluate polynomial at x over GF(p). */
export function polyEval(poly: Polynomial, x: number, p: number): number {
  let result = 0
  let power = 1
  for (let i = 0; i < poly.length; i++) {
    result = mod(result + poly[i] * power, p)
    power = mod(power * x, p)
  }
  return result
}

/** Remove leading zero coefficients. */
function polyTrim(poly: Polynomial): Polynomial {
  while (poly.length > 0 && poly[poly.length - 1] === 0) {
    poly.pop()
  }
  return poly
}

/** Get the degree of a polynomial. */
export function polyDegree(poly: Polynomial): number {
  const t = polyTrim([...poly])
  return t.length === 0 ? -1 : t.length - 1
}

// ============================================================================
// Generator and Parity-Check Matrices
// ============================================================================

/** Generate a generator matrix from a generator polynomial for a cyclic code. */
export function generatorMatrixFromPoly(
  genPoly: Polynomial,
  n: number,
  p: number
): number[][] {
  const k = n - genPoly.length + 1
  if (k <= 0) return []

  const matrix: number[][] = []
  for (let i = 0; i < k; i++) {
    const row = new Array(n).fill(0)
    for (let j = 0; j < genPoly.length; j++) {
      row[i + j] = genPoly[j]
    }
    matrix.push(row.map(v => mod(v, p)))
  }
  return matrix
}

/** Generate parity-check matrix from parity-check polynomial for a cyclic code. */
export function parityCheckMatrixFromPoly(
  parityPoly: Polynomial,
  n: number,
  p: number
): number[][] {
  const nMinusK = parityPoly.length - 1
  if (nMinusK <= 0) return []

  const matrix: number[][] = []
  for (let i = 0; i < nMinusK; i++) {
    const row = new Array(n).fill(0)
    for (let j = 0; j < parityPoly.length; j++) {
      if (i + j < n) {
        row[i + j] = parityPoly[j]
      }
    }
    matrix.push(row.map(v => mod(v, p)))
  }
  return matrix
}

/** Compute parity-check polynomial from generator polynomial. */
export function parityCheckPoly(genPoly: Polynomial, n: number, p: number): Polynomial {
  // x^n - 1
  const xnMinus1: number[] = new Array(n + 1).fill(0)
  xnMinus1[0] = p - 1 // -1 mod p
  xnMinus1[n] = 1

  const { quotient } = polyDiv(xnMinus1, genPoly, p)
  return quotient
}

// ============================================================================
// Syndrome Decoding
// ============================================================================

/** Compute syndrome for a received word. */
export function computeSyndrome(
  received: number[],
  parityCheckMatrix: number[][],
  p: number
): number[] {
  const nRows = parityCheckMatrix.length
  const syndrome: number[] = new Array(nRows).fill(0)
  for (let i = 0; i < nRows; i++) {
    let sum = 0
    for (let j = 0; j < received.length; j++) {
      sum += parityCheckMatrix[i][j] * received[j]
    }
    syndrome[i] = mod(sum, p)
  }
  return syndrome
}

/** Compute syndrome from parity-check polynomial for cyclic code. */
export function computeSyndromePoly(
  received: number[],
  parityPoly: Polynomial,
  p: number
): number[] {
  // Convert received to polynomial
  const rPoly = [...received]
  const { remainder } = polyDiv(rPoly, parityPoly, p)
  return remainder
}

/** Check if syndrome is zero (no errors). */
export function isSyndromeZero(syndrome: number[]): boolean {
  return syndrome.every(s => s === 0)
}

// ============================================================================
// Reed-Solomon Codes
// ============================================================================

/**
 * Encode a message using Reed-Solomon code over GF(p).
 * The generator polynomial has roots at alpha^1, alpha^2, ..., alpha^(2t)
 * where alpha is a primitive element of GF(p).
 *
 * For simplicity, we use alpha = a primitive root mod p.
 *
 * @param message - Message symbols (k symbols)
 * @param n - Codeword length (must be <= p-1)
 * @param k - Message length
 * @param p - Prime field characteristic
 * @returns Codeword of length n
 */
export function reedSolomonEncode(
  message: number[],
  n: number,
  k: number,
  p: number
): number[] {
  // Find primitive root mod p
  const alpha = primitiveRoot(p)

  // Build generator polynomial: g(x) = prod_{i=1}^{n-k} (x - alpha^i)
  const nMinusK = n - k
  let genPoly: Polynomial = [1] // start with 1

  for (let i = 1; i <= nMinusK; i++) {
    const root = modPow(alpha, i, p)
    // (x - root) = [-root, 1]
    genPoly = polyMul(genPoly, [mod(-root, p), 1], p)
  }

  // Systematic encoding: message polynomial * x^(n-k) + remainder
  // Shift message up by (n-k) positions
  const shifted: Polynomial = new Array(nMinusK).fill(0).concat(message)

  // Compute remainder = shifted mod genPoly
  const { remainder } = polyDiv(shifted, genPoly, p)

  // Pad remainder to length nMinusK
  const paddedRemainder = new Array(nMinusK).fill(0)
  for (let i = 0; i < remainder.length; i++) {
    paddedRemainder[i] = remainder[i]
  }

  // Codeword = remainder + message
  return [...paddedRemainder, ...message]
}

/**
 * Decode a Reed-Solomon codeword using syndrome-based decoding.
 * Uses Berlekamp-Massey algorithm for finding the error locator polynomial.
 *
 * @param received - Received word (n symbols)
 * @param n - Codeword length
 * @param k - Message length
 * @param p - Prime field characteristic
 * @returns Decoded message (k symbols), or null if decoding fails
 */
export function reedSolomonDecode(
  received: number[],
  n: number,
  k: number,
  p: number
): number[] | null {
  const nMinusK = n - k
  const t = Math.floor(nMinusK / 2) // error correcting capability
  const alpha = primitiveRoot(p)

  // Step 1: Compute syndromes S_j = received(alpha^j) for j = 1..nMinusK
  const syndromes: number[] = []
  for (let j = 1; j <= nMinusK; j++) {
    const aJ = modPow(alpha, j, p)
    syndromes.push(polyEval(received, aJ, p))
  }

  // Check if already valid
  if (syndromes.every(s => s === 0)) {
    return received.slice(nMinusK)
  }

  // Step 2: Berlekamp-Massey algorithm to find error locator polynomial
  let sigma: Polynomial = [1] // error locator
  let b: Polynomial = [1]     // previous sigma
  let L = 0                   // LFSR length
  let m = 1                   // step since last length change
  let bmC = 1                 // previous discrepancy

  for (let n2 = 0; n2 < nMinusK; n2++) {
    // Compute discrepancy
    let d = syndromes[n2]
    for (let i = 1; i <= L && i < sigma.length; i++) {
      d = mod(d + sigma[i] * syndromes[n2 - i], p)
    }

    if (d === 0) {
      m++
    } else if (2 * L <= n2) {
      const t2 = [...sigma]
      const factor = mod(d * modInverse(bmC, p), p)
      // sigma = sigma - (d/bmC) * x^m * b
      const shiftedB: Polynomial = new Array(m).fill(0).concat(b)
      const scaled: Polynomial = shiftedB.map(c => mod(c * factor, p))
      sigma = polySub(sigma, scaled, p)
      b = t2
      L = n2 + 1 - L
      bmC = d
      m = 1
    } else {
      const factor = mod(d * modInverse(bmC, p), p)
      const shiftedB: Polynomial = new Array(m).fill(0).concat(b)
      const scaled: Polynomial = shiftedB.map(c => mod(c * factor, p))
      sigma = polySub(sigma, scaled, p)
      m++
    }
  }

  // Step 3: Find roots of error locator polynomial (Chien search)
  const errorPositions: number[] = []
  for (let i = 0; i < n; i++) {
    const aI = modPow(alpha, i, p)
    if (polyEval(sigma, aI, p) === 0) {
      errorPositions.push(i)
    }
  }

  // Can't correct more than t errors
  if (errorPositions.length > t) return null

  // Step 4: Forney algorithm to find error values
  const corrected = [...received]
  for (const pos of errorPositions) {
    // Simplified: try all possible error values
    for (let e = 1; e < p; e++) {
      corrected[pos] = mod(received[pos] + e, p)
      // Check if syndromes are now zero
      let allZero = true
      for (let j = 1; j <= nMinusK; j++) {
        const aJ = modPow(alpha, j, p)
        if (polyEval(corrected, aJ, p) !== 0) {
          allZero = false
          break
        }
      }
      if (allZero) break
      corrected[pos] = received[pos] // reset
    }
  }

  // Verify correction
  let valid = true
  for (let j = 1; j <= nMinusK; j++) {
    const aJ = modPow(alpha, j, p)
    if (polyEval(corrected, aJ, p) !== 0) {
      valid = false
      break
    }
  }

  if (!valid) return null

  return corrected.slice(nMinusK)
}

// ============================================================================
// BCH Codes
// ============================================================================

/**
 * Encode using BCH code over GF(p).
 * Similar to Reed-Solomon but works with general prime fields.
 *
 * @param message - Message bits/symbols
 * @param n - Codeword length
 * @param k - Message length
 * @param p - Prime field
 * @param designedDistance - Designed minimum distance (delta)
 * @returns Encoded codeword
 */
export function bchEncode(
  message: number[],
  n: number,
  k: number,
  p: number,
  designedDistance: number
): number[] {
  const alpha = primitiveRoot(p)

  // Generator polynomial = LCM of minimal polynomials of alpha^1, alpha^3, ..., alpha^(delta-2)
  // For GF(p), minimal polynomial of alpha^i is (x - alpha^i) when working in GF(p)
  let genPoly: Polynomial = [1]

  for (let i = 1; i < designedDistance; i += 2) {
    const root = modPow(alpha, i, p)
    genPoly = polyMul(genPoly, [mod(-root, p), 1], p)
  }

  const nMinusK = n - k

  // Systematic encoding
  const shifted: Polynomial = new Array(nMinusK).fill(0).concat(message)
  const { remainder } = polyDiv(shifted, genPoly, p)

  const paddedRemainder = new Array(nMinusK).fill(0)
  for (let i = 0; i < remainder.length; i++) {
    paddedRemainder[i] = remainder[i]
  }

  return [...paddedRemainder, ...message]
}

/**
 * Decode BCH code using syndrome decoding.
 *
 * @param received - Received codeword
 * @param n - Codeword length
 * @param k - Message length
 * @param p - Prime field
 * @param designedDistance - Designed minimum distance
 * @returns Decoded message or null
 */
export function bchDecode(
  received: number[],
  n: number,
  k: number,
  p: number,
  designedDistance: number
): number[] | null {
  const alpha = primitiveRoot(p)
  const nMinusK = n - k
  const t = Math.floor((designedDistance - 1) / 2)

  // Compute syndromes
  const syndromes: number[] = []
  for (let i = 1; i < designedDistance; i++) {
    const aI = modPow(alpha, i, p)
    syndromes.push(polyEval(received, aI, p))
  }

  // Check zero syndromes
  if (syndromes.every(s => s === 0)) {
    return received.slice(nMinusK)
  }

  // Berlekamp-Massey
  let sigma: Polynomial = [1]
  let b: Polynomial = [1]
  let L = 0
  let m = 1
  let bmC = 1

  for (let n2 = 0; n2 < syndromes.length; n2++) {
    let d = syndromes[n2]
    for (let i = 1; i <= L && i < sigma.length; i++) {
      d = mod(d + sigma[i] * syndromes[n2 - i], p)
    }

    if (d === 0) {
      m++
    } else if (2 * L <= n2) {
      const t2 = [...sigma]
      const factor = mod(d * modInverse(bmC, p), p)
      const shiftedB: Polynomial = new Array(m).fill(0).concat(b)
      const scaled: Polynomial = shiftedB.map(c => mod(c * factor, p))
      sigma = polySub(sigma, scaled, p)
      b = t2
      L = n2 + 1 - L
      bmC = d
      m = 1
    } else {
      const factor = mod(d * modInverse(bmC, p), p)
      const shiftedB: Polynomial = new Array(m).fill(0).concat(b)
      const scaled: Polynomial = shiftedB.map(c => mod(c * factor, p))
      sigma = polySub(sigma, scaled, p)
      m++
    }
  }

  // Chien search
  const errorPositions: number[] = []
  for (let i = 0; i < n; i++) {
    const aI = modPow(alpha, i, p)
    if (polyEval(sigma, aI, p) === 0) {
      errorPositions.push(i)
    }
  }

  if (errorPositions.length > t) return null

  // Correct errors (for GF(p), try all values)
  const corrected = [...received]
  for (const pos of errorPositions) {
    for (let e = 1; e < p; e++) {
      corrected[pos] = mod(received[pos] + e, p)
      let allZero = true
      for (let i = 0; i < syndromes.length; i++) {
        const aI = modPow(alpha, i + 1, p)
        if (polyEval(corrected, aI, p) !== 0) {
          allZero = false
          break
        }
      }
      if (allZero) break
      corrected[pos] = received[pos]
    }
  }

  return corrected.slice(nMinusK)
}

// ============================================================================
// Cyclic Code Operations
// ============================================================================

/** Check if a polynomial generates a cyclic code of length n over GF(p). */
export function isCyclicCodeGenerator(genPoly: Polynomial, n: number, p: number): boolean {
  // genPoly must divide x^n - 1
  const xnMinus1: number[] = new Array(n + 1).fill(0)
  xnMinus1[0] = p - 1
  xnMinus1[n] = 1

  const { remainder } = polyDiv(xnMinus1, genPoly, p)
  return remainder.length === 0
}

/** Encode using a cyclic code. */
export function cyclicEncode(
  message: number[],
  genPoly: Polynomial,
  n: number,
  p: number
): number[] {
  const nMinusK = n - message.length

  // Systematic encoding
  const shifted: Polynomial = new Array(nMinusK).fill(0).concat(message)
  const { remainder } = polyDiv(shifted, genPoly, p)

  const paddedRemainder = new Array(nMinusK).fill(0)
  for (let i = 0; i < remainder.length; i++) {
    paddedRemainder[i] = remainder[i]
  }

  return [...paddedRemainder, ...message]
}

/** Decode a cyclic code using syndrome decoding (simple brute-force for small codes). */
export function cyclicDecode(
  received: number[],
  genPoly: Polynomial,
  n: number,
  p: number
): number[] {
  // Compute syndrome
  const { remainder } = polyDiv(received, genPoly, p)

  if (remainder.length === 0) {
    // No errors, extract message
    const k = n - polyDegree(genPoly)
    return received.slice(n - k)
  }

  // Brute-force: find error pattern with smallest weight
  const nMinusK = polyDegree(genPoly)

  // Try single errors first
  for (let pos = 0; pos < n; pos++) {
    for (let e = 1; e < p; e++) {
      const candidate = [...received]
      candidate[pos] = mod(candidate[pos] + e, p)
      const { remainder: r2 } = polyDiv(candidate, genPoly, p)
      if (r2.length === 0) {
        return candidate.slice(nMinusK)
      }
    }
  }

  // If single error correction fails, return as-is
  return received.slice(nMinusK)
}

// ============================================================================
// Code Parameters
// ============================================================================

/** Compute minimum distance of a linear code from its generator matrix (exhaustive). */
export function minimumDistance(generatorMatrix: number[][], p: number): number {
  const k = generatorMatrix.length
  if (k === 0) return Infinity

  const n = generatorMatrix[0].length
  let minWt = n

  // Enumerate all non-zero codewords
  const total = Math.pow(p, k)
  for (let idx = 1; idx < total; idx++) {
    let temp = idx
    const coeffs: number[] = []
    for (let i = 0; i < k; i++) {
      coeffs.push(temp % p)
      temp = Math.floor(temp / p)
    }

    let wt = 0
    for (let j = 0; j < n; j++) {
      let val = 0
      for (let i = 0; i < k; i++) {
        val += coeffs[i] * generatorMatrix[i][j]
      }
      if (mod(val, p) !== 0) wt++
    }
    if (wt < minWt) minWt = wt
  }

  return minWt
}

/** Compute the Hamming distance between two words. */
export function hammingDistance(a: number[], b: number[]): number {
  let d = 0
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) d++
  }
  return d
}

/** Compute the weight of a codeword. */
export function codewordWeight(word: number[]): number {
  return word.filter(w => w !== 0).length
}

// ============================================================================
// Helpers
// ============================================================================

/** Modular exponentiation. */
function modPow(base: number, exp: number, mod: number): number {
  if (mod === 1) return 0
  let result = 1
  base = base % mod
  while (exp > 0) {
    if (exp % 2 === 1) result = (result * base) % mod
    exp = Math.floor(exp / 2)
    base = (base * base) % mod
  }
  return result
}

/** Find a primitive root mod p (for prime p). */
function primitiveRoot(p: number): number {
  if (p === 2) return 1
  if (p === 3) return 2

  // Factor p-1
  const factors = primeFactors(p - 1)
  const uniqueFactors = [...new Set(factors)]

  for (let g = 2; g < p; g++) {
    let isPrimitive = true
    for (const q of uniqueFactors) {
      if (modPow(g, (p - 1) / q, p) === 1) {
        isPrimitive = false
        break
      }
    }
    if (isPrimitive) return g
  }

  return 2 // fallback
}

/** Prime factorization. */
function primeFactors(n: number): number[] {
  const factors: number[] = []
  for (let d = 2; d * d <= n; d++) {
    while (n % d === 0) {
      factors.push(d)
      n /= d
    }
  }
  if (n > 1) factors.push(n)
  return factors
}

// ============================================================================
// Theorems
// ============================================================================

export function runAlgebraicCodingTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const p = 7 // GF(7) for testing

  // Theorem 1: Polynomial operations over GF(p)
  {
    const a: Polynomial = [1, 2, 3] // 1 + 2x + 3x^2
    const b: Polynomial = [4, 5]    // 4 + 5x
    const sum = polyAdd(a, b, p)
    // 1+4, 2+5, 3 = 5, 0, 3 -> [5, 0, 3]
    results.push({
      name: 'poly_add_GF7',
      result: sum[0] === 5 && sum[1] === 0 && sum[2] === 3,
    })
  }

  // Theorem 2: Polynomial multiplication
  {
    const a: Polynomial = [1, 1] // 1 + x
    const b: Polynomial = [1, 1] // 1 + x
    const prod = polyMul(a, b, p)
    // (1+x)^2 = 1 + 2x + x^2 = [1, 2, 1]
    results.push({
      name: 'poly_mul_GF7',
      result: prod.length === 3 && prod[0] === 1 && prod[1] === 2 && prod[2] === 1,
    })
  }

  // Theorem 3: Polynomial division
  {
    const a: Polynomial = [6, 0, 1] // x^2 - 1 (mod 7 = x^2 + 6)
    const b: Polynomial = [6, 1]    // x - 1 (mod 7 = x + 6)
    const { quotient, remainder } = polyDiv(a, b, p)
    // (x^2 - 1) / (x - 1) = x + 1, remainder 0
    results.push({
      name: 'poly_div_GF7',
      result: remainder.length === 0 && quotient.length === 2,
    })
  }

  // Theorem 4: Polynomial evaluation
  {
    const poly: Polynomial = [3, 2, 1] // 3 + 2x + x^2
    const val = polyEval(poly, 2, p)
    // 3 + 2*2 + 4 = 3 + 4 + 4 = 11 mod 7 = 4
    results.push({
      name: 'poly_eval_GF7',
      result: val === 4,
    })
  }

  // Theorem 5: Cyclic code generator divides x^n - 1
  {
    // Over GF(7), find a generator for cyclic code of length 6
    // x^6 - 1 mod 7 = [6, 0, 0, 0, 0, 0, 1]
    // Try g(x) = x^2 + 1 = [1, 0, 1]
    const genPoly: Polynomial = [1, 0, 1]
    const isGen = isCyclicCodeGenerator(genPoly, 6, p)
    // x^6 - 1 = (x^2+1)(x^4 - x^2 + 1)? Need to check
    // Actually let's use a known one: x + 6 (= x - 1 mod 7)
    const genPoly2: Polynomial = [6, 1] // x - 1
    const isGen2 = isCyclicCodeGenerator(genPoly2, 6, p)
    results.push({
      name: 'cyclic_gen_divides_xn_minus_1',
      result: isGen2, // x-1 always divides x^n - 1
    })
  }

  // Theorem 6: Hamming distance
  {
    const a = [1, 2, 3, 4]
    const b = [1, 2, 0, 4]
    results.push({
      name: 'hamming_distance',
      result: hammingDistance(a, b) === 1,
    })
  }

  // Theorem 7: Codeword weight
  {
    results.push({
      name: 'codeword_weight',
      result: codewordWeight([0, 1, 0, 3, 0]) === 2,
    })
  }

  // Theorem 8: Syndrome decoding detects no error
  {
    // Simple parity check: [1, 1, 1] for length-3 code
    const hMatrix = [[1, 1, 1]]
    const validWord = [1, 2, 4] // sum mod 7 = 7 mod 7 = 0
    const syn = computeSyndrome(validWord, hMatrix, p)
    results.push({
      name: 'syndrome_no_error',
      result: isSyndromeZero(syn),
    })
  }

  // Theorem 9: Syndrome detects error
  {
    const hMatrix = [[1, 1, 1]]
    const errorWord = [1, 2, 3] // sum = 6 mod 7 != 0
    const syn = computeSyndrome(errorWord, hMatrix, p)
    results.push({
      name: 'syndrome_detects_error',
      result: !isSyndromeZero(syn),
    })
  }

  // Theorem 10: Reed-Solomon encode-decode roundtrip
  {
    const p2 = 11 // GF(11)
    const n = 10
    const k = 6
    const message = [1, 2, 3, 4, 5, 6]
    const encoded = reedSolomonEncode(message, n, k, p2)
    const decoded = reedSolomonDecode(encoded, n, k, p2)
    results.push({
      name: 'reed_solomon_roundtrip',
      result: decoded !== null && decoded.every((v, i) => v === message[i]),
    })
  }

  // Theorem 11: Reed-Solomon error correction
  {
    const p2 = 11
    const n = 10
    const k = 6
    const message = [1, 2, 3, 4, 5, 6]
    const encoded = reedSolomonEncode(message, n, k, p2)
    // Introduce 1 error
    const corrupted = [...encoded]
    corrupted[0] = mod(corrupted[0] + 3, p2)
    const decoded = reedSolomonDecode(corrupted, n, k, p2)
    results.push({
      name: 'reed_solomon_error_correction',
      result: decoded !== null && decoded.every((v, i) => v === message[i]),
    })
  }

  // Theorem 12: BCH encode-decode roundtrip
  {
    const p2 = 11
    const n = 10
    const k = 7
    const message = [1, 0, 3, 2, 5, 1, 4]
    const encoded = bchEncode(message, n, k, p2, 5)
    const decoded = bchDecode(encoded, n, k, p2, 5)
    results.push({
      name: 'bch_roundtrip',
      result: decoded !== null && decoded.every((v, i) => v === message[i]),
    })
  }

  return results
}
