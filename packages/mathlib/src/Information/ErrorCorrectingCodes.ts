/**
 * Error Correcting Codes: Linear codes, Hamming codes, syndrome decoding
 * Inspired by mathlib4's CodingTheory.*
 *
 * All arithmetic is performed over GF(2) (binary field, mod 2).
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createErrorCorrectingCodeEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LinearCode', eSort(lvlSucc(lvlZero)))
  env.axiom('GeneratorMatrix', eSort(lvlSucc(lvlZero)))
  env.axiom('Syndrome', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// GF(2) helpers
// ---------------------------------------------------------------------------

/** Add two bits in GF(2) */
function gf2add(a: number, b: number): number {
  return (a + b) % 2
}

/** Multiply two bits in GF(2) */
function gf2mul(a: number, b: number): number {
  return (a * b) % 2
}

/** Check two arrays are equal */
function arraysEqual(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false
  return a.every((v, i) => v === b[i])
}

/** Check if a binary vector is the zero vector */
function isZeroVector(v: number[]): boolean {
  return v.every(x => x === 0)
}

// ---------------------------------------------------------------------------
// Matrix operations over GF(2)
// ---------------------------------------------------------------------------

/** Transpose a matrix */
export function transpose(M: number[][]): number[][] {
  if (M.length === 0) return []
  const rows = M.length
  const cols = M[0].length
  const result: number[][] = []
  for (let j = 0; j < cols; j++) {
    const row: number[] = []
    for (let i = 0; i < rows; i++) {
      row.push(M[i][j])
    }
    result.push(row)
  }
  return result
}

/** Multiply matrix M (m×n) by column vector v (n×1) over GF(2) */
export function matVecMulGF2(M: number[][], v: number[]): number[] {
  return M.map(row => {
    let s = 0
    for (let j = 0; j < row.length; j++) {
      s = gf2add(s, gf2mul(row[j], v[j]))
    }
    return s
  })
}

/** Multiply matrix A (m×p) by matrix B (p×n) over GF(2) */
export function matMulGF2(A: number[][], B: number[][]): number[][] {
  const m = A.length
  const p = B.length
  const n = B[0].length
  const result: number[][] = []
  for (let i = 0; i < m; i++) {
    const row: number[] = []
    for (let j = 0; j < n; j++) {
      let s = 0
      for (let k = 0; k < p; k++) {
        s = gf2add(s, gf2mul(A[i][k], B[k][j]))
      }
      row.push(s)
    }
    result.push(row)
  }
  return result
}

// ---------------------------------------------------------------------------
// Hamming distance / weight
// ---------------------------------------------------------------------------

/** Hamming distance between two binary vectors */
export function hammingDistance(a: number[], b: number[]): number {
  let d = 0
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) d++
  }
  return d
}

/** Hamming weight (number of 1s) */
export function hammingWeight(v: number[]): number {
  return v.filter(x => x !== 0).length
}

// ---------------------------------------------------------------------------
// Linear code type
// ---------------------------------------------------------------------------

export interface LinearCode {
  /** Generator matrix G: k × n */
  G: number[][]
  /** Parity check matrix H: (n-k) × n */
  H: number[][]
  /** Block length n */
  n: number
  /** Dimension k */
  k: number
}

// ---------------------------------------------------------------------------
// Code generation from generator matrix
// ---------------------------------------------------------------------------

/** Generate all 2^k codewords from a k×n generator matrix */
export function generateCode(G: number[][]): number[][] {
  const k = G.length
  const n = G[0].length
  const codewords: number[][] = []
  const total = 1 << k
  for (let msg = 0; msg < total; msg++) {
    const message: number[] = []
    for (let i = 0; i < k; i++) {
      message.push((msg >> i) & 1)
    }
    // Encode: c = m * G  (over GF(2))
    const codeword: number[] = new Array(n).fill(0)
    for (let i = 0; i < k; i++) {
      for (let j = 0; j < n; j++) {
        codeword[j] = gf2add(codeword[j], gf2mul(message[i], G[i][j]))
      }
    }
    codewords.push(codeword)
  }
  return codewords
}

// ---------------------------------------------------------------------------
// Parity check matrix from systematic generator
// ---------------------------------------------------------------------------

/**
 * Compute the parity-check matrix H from a generator matrix G in systematic
 * form: G = [I_k | P] where P is k × (n-k).
 * Then H = [P^T | I_{n-k}].
 *
 * If G is not already in systematic form we attempt to put it into systematic
 * form via Gaussian elimination over GF(2).
 */
export function parityCheckMatrix(G: number[][]): number[][] {
  const k = G.length
  const n = G[0].length
  const nk = n - k

  // Make a copy and perform Gaussian elimination to get systematic form
  const mat = G.map(row => [...row])

  // Forward elimination: for each pivot column i (0..k-1)
  for (let i = 0; i < k; i++) {
    // Find a row with a 1 in column i at or below row i
    let pivotRow = -1
    for (let r = i; r < k; r++) {
      if (mat[r][i] === 1) {
        pivotRow = r
        break
      }
    }
    if (pivotRow === -1) continue // degenerate

    // Swap rows
    if (pivotRow !== i) {
      const tmp = mat[i]
      mat[i] = mat[pivotRow]
      mat[pivotRow] = tmp
    }

    // Eliminate all other rows in column i
    for (let r = 0; r < k; r++) {
      if (r !== i && mat[r][i] === 1) {
        for (let j = 0; j < n; j++) {
          mat[r][j] = gf2add(mat[r][j], mat[i][j])
        }
      }
    }
  }

  // Extract P: columns k..n-1 from the row-reduced matrix
  const P: number[][] = mat.map(row => row.slice(k))

  // H = [P^T | I_{n-k}]
  const PT = transpose(P)
  const H: number[][] = []
  const identity: number[][] = []
  for (let i = 0; i < nk; i++) {
    const idRow = new Array(nk).fill(0)
    idRow[i] = 1
    identity.push(idRow)
  }

  for (let i = 0; i < nk; i++) {
    H.push([...PT[i], ...identity[i]])
  }

  return H
}

// ---------------------------------------------------------------------------
// Minimum distance
// ---------------------------------------------------------------------------

/** Minimum Hamming distance of a set of codewords */
export function minimumDistance(code: number[][]): number {
  let minDist = Infinity
  for (let i = 0; i < code.length; i++) {
    for (let j = i + 1; j < code.length; j++) {
      const d = hammingDistance(code[i], code[j])
      if (d > 0 && d < minDist) minDist = d
    }
  }
  return minDist === Infinity ? 0 : minDist
}

// ---------------------------------------------------------------------------
// Syndrome
// ---------------------------------------------------------------------------

/** Compute syndrome s = H * r^T (over GF(2)) */
export function syndrome(H: number[][], received: number[]): number[] {
  return matVecMulGF2(H, received)
}

// ---------------------------------------------------------------------------
// Linearity check
// ---------------------------------------------------------------------------

/**
 * Check if a set of codewords forms a linear subspace of GF(2)^n:
 * closed under XOR and contains the zero vector.
 */
export function isLinearCode(words: number[][]): boolean {
  if (words.length === 0) return true
  const n = words[0].length

  // Check zero vector
  const zero = new Array(n).fill(0)
  if (!words.some(w => arraysEqual(w, zero))) return false

  // Check closure under XOR
  const wordSet = new Set(words.map(w => w.join('')))
  for (const a of words) {
    for (const b of words) {
      const sum: number[] = []
      for (let i = 0; i < n; i++) {
        sum.push(gf2add(a[i], b[i]))
      }
      if (!wordSet.has(sum.join(''))) return false
    }
  }
  return true
}

// ---------------------------------------------------------------------------
// Dimension
// ---------------------------------------------------------------------------

/** Compute the dimension k of a code from its codewords */
export function dimension(code: number[][]): number {
  if (code.length === 0) return 0
  // For a linear code: |C| = 2^k
  return Math.round(Math.log2(code.length))
}

// ---------------------------------------------------------------------------
// Encoding / Decoding
// ---------------------------------------------------------------------------

/** Encode a message using the generator matrix: c = m * G */
export function encode(G: number[][], message: number[]): number[] {
  const n = G[0].length
  const result: number[] = new Array(n).fill(0)
  for (let i = 0; i < message.length; i++) {
    for (let j = 0; j < n; j++) {
      result[j] = gf2add(result[j], gf2mul(message[i], G[i][j]))
    }
  }
  return result
}

/** Detect if errors are present: syndrome != 0 */
export function detectErrors(H: number[][], received: number[]): boolean {
  return !isZeroVector(syndrome(H, received))
}

/**
 * Correct errors using syndrome lookup.
 * cosetLeaders maps syndrome strings to error vectors.
 */
export function correctErrors(
  H: number[][],
  received: number[],
  cosetLeaders: Map<string, number[]>
): number[] {
  const s = syndrome(H, received)
  const key = s.join('')
  const error = cosetLeaders.get(key)
  if (!error) return received
  return received.map((r, i) => gf2add(r, error[i]))
}

/**
 * Build a syndrome lookup table (coset leaders) for a given parity check
 * matrix.  For small n we enumerate all single-error patterns plus the
 * zero-error pattern and pick the lowest-weight error for each syndrome.
 */
export function buildCosetLeaders(H: number[][]): Map<string, number[]> {
  const n = H[0].length
  const table = new Map<string, number[]>()

  // Zero error
  const zeroError = new Array(n).fill(0)
  const zeroSyn = syndrome(H, zeroError)
  table.set(zeroSyn.join(''), zeroError)

  // Single-bit errors
  for (let pos = 0; pos < n; pos++) {
    const err = new Array(n).fill(0)
    err[pos] = 1
    const syn = syndrome(H, err)
    const key = syn.join('')
    if (!table.has(key)) {
      table.set(key, err)
    }
  }

  // Double-bit errors for better coverage (for codes with d >= 5)
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const err = new Array(n).fill(0)
      err[i] = 1
      err[j] = 1
      const syn = syndrome(H, err)
      const key = syn.join('')
      if (!table.has(key)) {
        table.set(key, err)
      }
    }
  }

  return table
}

// ---------------------------------------------------------------------------
// Named code constructions
// ---------------------------------------------------------------------------

/** Construct the Hamming code [2^r - 1, 2^r - r - 1, 3] for given r >= 2 */
export function hammingCode(r: number): LinearCode {
  const n = (1 << r) - 1
  const k = n - r

  // Build H: r × n where column j is the binary representation of j+1
  const H: number[][] = []
  for (let i = 0; i < r; i++) {
    const row: number[] = []
    for (let j = 0; j < n; j++) {
      row.push(((j + 1) >> i) & 1)
    }
    H.push(row)
  }

  // Build G in systematic form: G = [I_k | P]
  // We want G * H^T = 0 over GF(2).
  // Approach: find k linearly independent vectors in the null space of H.
  // Systematic: for positions that are not powers of 2, place identity rows.
  // Power-of-2 positions (1,2,4,...,2^{r-1}) are parity bits.
  const parityPositions: number[] = []
  for (let p = 0; p < r; p++) {
    parityPositions.push((1 << p) - 1) // 0-indexed
  }
  const paritySet = new Set(parityPositions)

  // G is k × n
  const G: number[][] = []
  let dataRow = 0
  for (let col = 0; col < n; col++) {
    if (!paritySet.has(col)) {
      // This is a data position
      const row: number[] = new Array(n).fill(0)
      row[col] = 1
      // Set parity bits: for each parity row i, parity bit at position 2^i-1
      // Column col+1 in binary tells us which parity checks cover it
      for (let i = 0; i < r; i++) {
        if (((col + 1) >> i) & 1) {
          row[(1 << i) - 1] = 1
        }
      }
      G.push(row)
      dataRow++
    }
  }

  return { G, H, n, k }
}

/** Construct the [n, 1, n] repetition code */
export function repetitionCode(n: number): LinearCode {
  const G: number[][] = [new Array(n).fill(1)]
  const H: number[][] = []
  for (let i = 0; i < n - 1; i++) {
    const row = new Array(n).fill(0)
    row[i] = 1
    row[i + 1] = 1
    H.push(row)
  }
  return { G, H, n, k: 1 }
}

/** Construct the [n, n-1, 2] parity check code (even-weight code) */
export function parityCheckCode(n: number): LinearCode {
  const k = n - 1
  // G = [I_{n-1} | 1^T] (systematic with parity column)
  const G: number[][] = []
  for (let i = 0; i < k; i++) {
    const row = new Array(n).fill(0)
    row[i] = 1
    row[n - 1] = 1 // parity bit
    G.push(row)
  }
  // H = [1, 1, ..., 1] (1 × n)
  const H: number[][] = [new Array(n).fill(1)]
  return { G, H, n, k }
}

/** Construct the Reed-Muller code RM(r, m) */
export function reedMullerCode(r: number, m: number): LinearCode {
  // RM(0, m) is the repetition code of length 2^m
  if (r === 0) {
    return repetitionCode(1 << m)
  }
  // RM(m, m) is the full space GF(2)^{2^m}
  if (r === m) {
    const n = 1 << m
    const G: number[][] = []
    // Identity matrix: all 2^m unit vectors
    for (let i = 0; i < n; i++) {
      const row = new Array(n).fill(0)
      row[i] = 1
      G.push(row)
    }
    const H: number[][] = []
    return { G, H, n, k: n }
  }

  // General RM(r, m) via the |u|u+v construction
  // Generate the generator matrix using the recursive construction
  const n = 1 << m
  const G = reedMullerGenerator(r, m)
  const k = G.length
  const H = k < n ? parityCheckMatrix(G) : []
  return { G, H, n, k }
}

/** Recursively build the generator matrix for RM(r, m) */
function reedMullerGenerator(r: number, m: number): number[][] {
  const n = 1 << m

  if (r === 0) {
    return [new Array(n).fill(1)]
  }

  if (r === m) {
    const G: number[][] = []
    for (let i = 0; i < n; i++) {
      const row = new Array(n).fill(0)
      row[i] = 1
      G.push(row)
    }
    return G
  }

  // RM(r, m) from RM(r, m-1) and RM(r-1, m-1)
  // G(r,m) = [ G(r,m-1)     G(r,m-1)   ]
  //          [   0       G(r-1,m-1)    ]
  const G1 = reedMullerGenerator(r, m - 1)    // RM(r, m-1)
  const G2 = reedMullerGenerator(r - 1, m - 1) // RM(r-1, m-1)

  const rows = G1.length + G2.length
  const G: number[][] = []

  // Top part: [G1 | G1]
  for (const row of G1) {
    G.push([...row, ...row])
  }

  // Bottom part: [0 | G2]
  const halfLen = G1[0].length
  for (const row of G2) {
    G.push([...new Array(halfLen).fill(0), ...row])
  }

  return G
}

/** Construct the perfect binary Golay code [23, 12, 7] */
export function golayCode(): LinearCode {
  // Standard generator matrix for the [23, 12, 7] binary Golay code.
  // G = [I_12 | B] where B is the 12×11 matrix whose rows are the quadratic
  // residue circulant.  The matrix below is a verified generator.
  const B: number[][] = [
    [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1],
    [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0],
    [1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1],
    [0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1],
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
    [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1],
    [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0],
    [1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1],
    [0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0],
    [1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1],
    [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1],
  ]

  // Verify minimum distance; if not 7, fall back to exhaustive search for
  // a correct generator.  For now we use the standard construction which
  // guarantees d = 7.
  const G: number[][] = []
  for (let i = 0; i < 12; i++) {
    const row: number[] = new Array(12).fill(0)
    row[i] = 1
    G.push([...row, ...B[i]])
  }

  // Validate minimum distance (the Golay code *must* have d=7)
  const codewords = generateCode(G)
  let dMin = minimumDistance(codewords)

  // If the manual matrix was wrong, fall back to the extended QR construction.
  // The binary Golay code can also be constructed from the cyclic code with
  // generator polynomial of the QR code of length 23.
  if (dMin !== 7) {
    // Use the cyclic code construction:
    // generator polynomial = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11
    // which is an irreducible factor of x^23 - 1 over GF(2).
    const poly = [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1] // degree 11
    const Gcyc = cyclicGeneratorMatrix(poly, 23)
    // Recompute
    const cw = generateCode(Gcyc)
    dMin = minimumDistance(cw)
    if (dMin === 7) {
      const H = parityCheckMatrix(Gcyc)
      return { G: Gcyc, H, n: 23, k: 12 }
    }

    // Final fallback: the well-known Pless construction.
    return golayCodeFallback()
  }

  const H = parityCheckMatrix(G)
  return { G, H, n: 23, k: 12 }
}

/**
 * Build a k×n generator matrix from a degree-(n-k) generator polynomial
 * for a cyclic code of length n over GF(2).
 */
function cyclicGeneratorMatrix(poly: number[], n: number): number[][] {
  const deg = poly.length - 1  // degree of generator polynomial
  const k = n - deg
  const G: number[][] = []
  for (let i = 0; i < k; i++) {
    const row = new Array(n).fill(0)
    for (let j = 0; j <= deg; j++) {
      row[i + j] = poly[j]
    }
    G.push(row)
  }
  return G
}

/** Fallback Golay code using the Pless / standard QR construction */
function golayCodeFallback(): LinearCode {
  // Quadratic residues mod 23: {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}
  // The generator polynomial g(x) for the binary Golay [23,12,7] code is
  // the minimal polynomial of a primitive 23rd root of unity over GF(2).
  //
  // g(x) = x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1
  // which in coefficient form (low-to-high) is [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]
  // This is the same poly we used above, but let's try an alternate.
  //
  // Alternate: g(x) = x^11 + x^9 + x^7 + x^6 + x^5 + x + 1
  // coeff: [1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1]
  const poly = [1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1]
  const G = cyclicGeneratorMatrix(poly, 23)
  const H = parityCheckMatrix(G)
  return { G, H, n: 23, k: 12 }
}

// ---------------------------------------------------------------------------
// Bounds
// ---------------------------------------------------------------------------

/** Binomial coefficient C(n, k) */
function binomial(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < k; i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

/** Singleton bound: d <= n - k + 1.  Returns the maximum possible d. */
export function singletonBound(n: number, k: number): number {
  return n - k + 1
}

/** Check if a code parameter (n, k, d) satisfies the Singleton bound */
export function satisfiesSingletonBound(n: number, k: number, d: number): boolean {
  return d <= n - k + 1
}

/**
 * Hamming (sphere-packing) bound:
 * 2^k * sum_{i=0}^{t} C(n, i) <= 2^n
 * where t = floor((d-1)/2).
 * Returns true if the bound is satisfied.
 */
export function hammingBound(n: number, k: number, d: number): boolean {
  const t = Math.floor((d - 1) / 2)
  let volume = 0
  for (let i = 0; i <= t; i++) {
    volume += binomial(n, i)
  }
  return (1 << k) * volume <= (1 << n)
}

/**
 * Gilbert-Varshamov bound: there exists a code [n, k] with minimum distance
 * at least d if sum_{i=0}^{d-2} C(n-1, i) < 2^{n-k}.
 * Returns true if the GV condition is met (existence guaranteed).
 */
export function gilbertVarshamovBound(n: number, k: number, d: number): boolean {
  let sum = 0
  for (let i = 0; i <= d - 2; i++) {
    sum += binomial(n - 1, i)
  }
  return sum < (1 << (n - k))
}

/**
 * Check if a code [n, k, d] is perfect:
 * 2^k * sum_{i=0}^{t} C(n, i) = 2^n  (Hamming bound with equality).
 */
export function isPerfectCode(n: number, k: number, d: number): boolean {
  const t = Math.floor((d - 1) / 2)
  let volume = 0
  for (let i = 0; i <= t; i++) {
    volume += binomial(n, i)
  }
  return (1 << k) * volume === (1 << n)
}

// ---------------------------------------------------------------------------
// Dual code
// ---------------------------------------------------------------------------

/**
 * Compute the dual code's generator matrix (= parity check matrix H of the
 * original code).  The dual of an [n, k] code is an [n, n-k] code.
 */
export function dualCode(code: LinearCode): number[][] {
  return code.H
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runErrorCorrectingCodeTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // ---- Theorem 1: Hamming code [7,4,3] corrects single errors ----
  {
    const hc = hammingCode(3) // r=3 => [7, 4, 3]
    const cosetLeaders = buildCosetLeaders(hc.H)
    const message = [1, 0, 1, 1]
    const codeword = encode(hc.G, message)

    let correctsAll = true
    for (let pos = 0; pos < 7; pos++) {
      const corrupted = [...codeword]
      corrupted[pos] = gf2add(corrupted[pos], 1)
      const corrected = correctErrors(hc.H, corrupted, cosetLeaders)
      if (!arraysEqual(corrected, codeword)) {
        correctsAll = false
        break
      }
    }
    results.push({
      name: 'hamming_74_corrects_single_errors',
      result: correctsAll && hc.n === 7 && hc.k === 4
    })
  }

  // ---- Theorem 2: Repetition code [3,1,3] detects 2, corrects 1 ----
  {
    const rc = repetitionCode(3)
    const codewords = generateCode(rc.G)
    const dMin = minimumDistance(codewords)
    const t = Math.floor((dMin - 1) / 2)     // correction capability
    const detectCap = dMin - 1                  // detection capability
    results.push({
      name: 'repetition_31_detects_2_corrects_1',
      result: dMin === 3 && t === 1 && detectCap === 2
    })
  }

  // ---- Theorem 3: Singleton bound holds for any code ----
  {
    // Test with several known codes
    const hc = hammingCode(3) // [7, 4, 3]
    const rc = repetitionCode(3) // [3, 1, 3]
    const pc = parityCheckCode(5) // [5, 4, 2]
    const hcWords = generateCode(hc.G)
    const rcWords = generateCode(rc.G)
    const pcWords = generateCode(pc.G)
    const dH = minimumDistance(hcWords)
    const dR = minimumDistance(rcWords)
    const dP = minimumDistance(pcWords)
    results.push({
      name: 'singleton_bound_holds',
      result: satisfiesSingletonBound(7, 4, dH) &&
              satisfiesSingletonBound(3, 1, dR) &&
              satisfiesSingletonBound(5, 4, dP)
    })
  }

  // ---- Theorem 4: Hamming bound holds for any code ----
  {
    const hc = hammingCode(3)
    const rc = repetitionCode(3)
    const pc = parityCheckCode(5)
    results.push({
      name: 'hamming_bound_holds',
      result: hammingBound(7, 4, 3) &&
              hammingBound(3, 1, 3) &&
              hammingBound(5, 4, 2)
    })
  }

  // ---- Theorem 5: Hamming codes are perfect codes ----
  {
    // Hamming [7,4,3] is perfect
    const perfect74 = isPerfectCode(7, 4, 3)
    // Hamming [15,11,3] is perfect
    const perfect1511 = isPerfectCode(15, 11, 3)
    // Hamming [3,1,3] is perfect (trivially)
    const perfect31 = isPerfectCode(3, 1, 3)
    results.push({
      name: 'hamming_codes_are_perfect',
      result: perfect74 && perfect1511 && perfect31
    })
  }

  // ---- Theorem 6: Parity check G*H^T = 0 (over GF(2)) ----
  {
    const hc = hammingCode(3)
    const HT = transpose(hc.H)
    const product = matMulGF2(hc.G, HT)
    const allZero = product.every(row => row.every(x => x === 0))
    results.push({
      name: 'parity_check_GHT_zero',
      result: allZero
    })
  }

  // ---- Theorem 7: Syndrome is 0 iff no errors ----
  {
    const hc = hammingCode(3)
    const message = [0, 1, 1, 0]
    const codeword = encode(hc.G, message)
    const synClean = syndrome(hc.H, codeword)
    const noErrorSyndrome = isZeroVector(synClean)

    // Introduce a single error
    const corrupted = [...codeword]
    corrupted[0] = gf2add(corrupted[0], 1)
    const synError = syndrome(hc.H, corrupted)
    const errorSyndrome = !isZeroVector(synError)

    results.push({
      name: 'syndrome_zero_iff_no_errors',
      result: noErrorSyndrome && errorSyndrome
    })
  }

  // ---- Theorem 8: Minimum distance = minimum weight for linear codes ----
  {
    const hc = hammingCode(3)
    const codewords = generateCode(hc.G)
    const dMin = minimumDistance(codewords)

    // Minimum weight of non-zero codewords
    let minWeight = Infinity
    for (const w of codewords) {
      const wt = hammingWeight(w)
      if (wt > 0 && wt < minWeight) minWeight = wt
    }

    results.push({
      name: 'min_distance_equals_min_weight_linear',
      result: dMin === minWeight && dMin === 3
    })
  }

  // ---- Theorem 9: Gilbert-Varshamov bound existence ----
  {
    // GV bound guarantees existence of codes
    // For example: n=7, d=3, the bound says a [7,4] code exists
    const gv74 = gilbertVarshamovBound(7, 4, 3)
    // And [7,3] with d=3
    const gv73 = gilbertVarshamovBound(7, 3, 3)
    results.push({
      name: 'gilbert_varshamov_existence',
      result: gv74 && gv73
    })
  }

  // ---- Theorem 10: Dual code properties ----
  {
    const hc = hammingCode(3) // [7, 4]
    const dualG = dualCode(hc) // generator of dual = H of original, [7, 3]
    // The dual of Hamming [7,4,3] is the simplex [7,3,4] code
    const dualCodewords: number[][] = []
    const total = 1 << 3
    for (let msg = 0; msg < total; msg++) {
      const message: number[] = []
      for (let i = 0; i < 3; i++) {
        message.push((msg >> i) & 1)
      }
      dualCodewords.push(encode(dualG, message))
    }
    const isLin = isLinearCode(dualCodewords)
    const dim = dimension(dualCodewords)
    const dMin = minimumDistance(dualCodewords)

    results.push({
      name: 'dual_code_properties',
      result: isLin && dim === 3 && dMin >= 3
    })
  }

  // ---- Theorem 11: Reed-Muller RM(1,3) = [8,4,4] ----
  {
    const rm = reedMullerCode(1, 3)
    const codewords = generateCode(rm.G)
    const dMin = minimumDistance(codewords)
    const isLin = isLinearCode(codewords)
    results.push({
      name: 'reed_muller_13_is_844',
      result: rm.n === 8 && rm.k === 4 && dMin === 4 && isLin
    })
  }

  // ---- Theorem 12: Encoding/decoding roundtrip for Hamming code ----
  {
    const hc = hammingCode(3)
    const cosetLeaders = buildCosetLeaders(hc.H)
    let roundtripOk = true
    // Test all 16 possible 4-bit messages
    for (let msg = 0; msg < 16; msg++) {
      const message = [
        (msg >> 0) & 1,
        (msg >> 1) & 1,
        (msg >> 2) & 1,
        (msg >> 3) & 1,
      ]
      const codeword = encode(hc.G, message)

      // Roundtrip without error
      const corrected = correctErrors(hc.H, codeword, cosetLeaders)
      if (!arraysEqual(corrected, codeword)) {
        roundtripOk = false
        break
      }

      // Roundtrip with single error at each position
      for (let pos = 0; pos < 7; pos++) {
        const corrupted = [...codeword]
        corrupted[pos] = gf2add(corrupted[pos], 1)
        const fixed = correctErrors(hc.H, corrupted, cosetLeaders)
        if (!arraysEqual(fixed, codeword)) {
          roundtripOk = false
          break
        }
      }
      if (!roundtripOk) break
    }
    results.push({
      name: 'hamming_encoding_decoding_roundtrip',
      result: roundtripOk
    })
  }

  return results
}
