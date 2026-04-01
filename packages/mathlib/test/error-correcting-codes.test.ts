/**
 * Tests for Error Correcting Codes (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createErrorCorrectingCodeEnv,
  hammingDistance,
  hammingWeight,
  generateCode,
  parityCheckMatrix,
  syndrome,
  minimumDistance,
  isLinearCode,
  dimension,
  encode,
  detectErrors,
  correctErrors,
  buildCosetLeaders,
  hammingCode,
  repetitionCode,
  parityCheckCode,
  reedMullerCode,
  golayCode,
  singletonBound,
  satisfiesSingletonBound,
  hammingBound,
  gilbertVarshamovBound,
  isPerfectCode,
  dualCode,
  matMulGF2,
  matVecMulGF2,
  transpose,
  runErrorCorrectingCodeTheorems,
} from '../src/Information/ErrorCorrectingCodes'

describe('Error Correcting Codes', () => {
  // -----------------------------------------------------------------------
  // Environment
  // -----------------------------------------------------------------------
  it('should create environment with required axioms', () => {
    const env = createErrorCorrectingCodeEnv()
    expect(env.has('LinearCode')).toBe(true)
    expect(env.has('GeneratorMatrix')).toBe(true)
    expect(env.has('Syndrome')).toBe(true)
  })

  // -----------------------------------------------------------------------
  // Hamming distance / weight
  // -----------------------------------------------------------------------
  it('should compute Hamming distance', () => {
    expect(hammingDistance([0, 0, 0], [1, 1, 1])).toBe(3)
    expect(hammingDistance([1, 0, 1], [1, 0, 1])).toBe(0)
    expect(hammingDistance([1, 0], [0, 1])).toBe(2)
    expect(hammingDistance([0, 1, 0, 1], [1, 1, 0, 0])).toBe(2)
  })

  it('should compute Hamming weight', () => {
    expect(hammingWeight([0, 0, 0])).toBe(0)
    expect(hammingWeight([1, 1, 1])).toBe(3)
    expect(hammingWeight([0, 1, 0, 1, 1])).toBe(3)
  })

  // -----------------------------------------------------------------------
  // GF(2) matrix operations
  // -----------------------------------------------------------------------
  it('should multiply matrices over GF(2)', () => {
    const I = [[1, 0], [0, 1]]
    const A = [[1, 1], [0, 1]]
    const result = matMulGF2(I, A)
    expect(result).toEqual(A)
  })

  it('should transpose matrices', () => {
    const M = [[1, 0, 1], [0, 1, 0]]
    expect(transpose(M)).toEqual([[1, 0], [0, 1], [1, 0]])
  })

  // -----------------------------------------------------------------------
  // Hamming code [7,4,3]
  // -----------------------------------------------------------------------
  it('should construct Hamming code [7,4,3]', () => {
    const hc = hammingCode(3)
    expect(hc.n).toBe(7)
    expect(hc.k).toBe(4)
    expect(hc.G.length).toBe(4)
    expect(hc.G[0].length).toBe(7)
    expect(hc.H.length).toBe(3)
    expect(hc.H[0].length).toBe(7)
  })

  it('should generate 16 codewords from Hamming [7,4,3]', () => {
    const hc = hammingCode(3)
    const codewords = generateCode(hc.G)
    expect(codewords.length).toBe(16)
    // All codewords should be distinct
    const unique = new Set(codewords.map(c => c.join('')))
    expect(unique.size).toBe(16)
  })

  it('should verify minimum distance 3 for Hamming [7,4,3]', () => {
    const hc = hammingCode(3)
    const codewords = generateCode(hc.G)
    expect(minimumDistance(codewords)).toBe(3)
  })

  // -----------------------------------------------------------------------
  // Parity check relation G*H^T = 0
  // -----------------------------------------------------------------------
  it('should satisfy G*H^T = 0 over GF(2)', () => {
    const hc = hammingCode(3)
    const HT = transpose(hc.H)
    const product = matMulGF2(hc.G, HT)
    for (const row of product) {
      for (const val of row) {
        expect(val).toBe(0)
      }
    }
  })

  it('should compute parity check matrix from generator', () => {
    const hc = hammingCode(3)
    const H = parityCheckMatrix(hc.G)
    expect(H.length).toBe(3)
    expect(H[0].length).toBe(7)
    // Verify G*H^T = 0
    const HT = transpose(H)
    const product = matMulGF2(hc.G, HT)
    for (const row of product) {
      for (const val of row) {
        expect(val).toBe(0)
      }
    }
  })

  // -----------------------------------------------------------------------
  // Syndrome
  // -----------------------------------------------------------------------
  it('should compute syndrome for clean and corrupted words', () => {
    const hc = hammingCode(3)
    const msg = [1, 0, 1, 1]
    const codeword = encode(hc.G, msg)

    // Clean codeword => zero syndrome
    const syn0 = syndrome(hc.H, codeword)
    expect(syn0.every(s => s === 0)).toBe(true)

    // Corrupted => non-zero syndrome
    const corrupted = [...codeword]
    corrupted[3] = (corrupted[3] + 1) % 2
    const syn1 = syndrome(hc.H, corrupted)
    expect(syn1.some(s => s !== 0)).toBe(true)
  })

  // -----------------------------------------------------------------------
  // Error detection / correction
  // -----------------------------------------------------------------------
  it('should detect errors', () => {
    const hc = hammingCode(3)
    const msg = [1, 0, 1, 1]
    const codeword = encode(hc.G, msg)
    expect(detectErrors(hc.H, codeword)).toBe(false)

    const corrupted = [...codeword]
    corrupted[0] = (corrupted[0] + 1) % 2
    expect(detectErrors(hc.H, corrupted)).toBe(true)
  })

  it('should correct single-bit errors in Hamming [7,4,3]', () => {
    const hc = hammingCode(3)
    const cosetLeaders = buildCosetLeaders(hc.H)
    const msg = [1, 0, 1, 1]
    const codeword = encode(hc.G, msg)

    for (let pos = 0; pos < 7; pos++) {
      const corrupted = [...codeword]
      corrupted[pos] = (corrupted[pos] + 1) % 2
      const corrected = correctErrors(hc.H, corrupted, cosetLeaders)
      expect(corrected).toEqual(codeword)
    }
  })

  // -----------------------------------------------------------------------
  // Linearity
  // -----------------------------------------------------------------------
  it('should verify linearity of Hamming code codewords', () => {
    const hc = hammingCode(3)
    const codewords = generateCode(hc.G)
    expect(isLinearCode(codewords)).toBe(true)
  })

  it('should compute dimension correctly', () => {
    const hc = hammingCode(3)
    const codewords = generateCode(hc.G)
    expect(dimension(codewords)).toBe(4)
  })

  // -----------------------------------------------------------------------
  // Repetition code [3,1,3]
  // -----------------------------------------------------------------------
  it('should construct repetition code [3,1,3]', () => {
    const rc = repetitionCode(3)
    expect(rc.n).toBe(3)
    expect(rc.k).toBe(1)

    const codewords = generateCode(rc.G)
    expect(codewords.length).toBe(2) // 0^3 and 1^3
    expect(minimumDistance(codewords)).toBe(3)
  })

  // -----------------------------------------------------------------------
  // Parity check code [5,4,2]
  // -----------------------------------------------------------------------
  it('should construct parity check code [5,4,2]', () => {
    const pc = parityCheckCode(5)
    expect(pc.n).toBe(5)
    expect(pc.k).toBe(4)

    const codewords = generateCode(pc.G)
    expect(codewords.length).toBe(16)
    expect(minimumDistance(codewords)).toBe(2)
  })

  // -----------------------------------------------------------------------
  // Reed-Muller RM(1,3) = [8,4,4]
  // -----------------------------------------------------------------------
  it('should construct Reed-Muller RM(1,3) = [8,4,4]', () => {
    const rm = reedMullerCode(1, 3)
    expect(rm.n).toBe(8)
    expect(rm.k).toBe(4)

    const codewords = generateCode(rm.G)
    expect(codewords.length).toBe(16)
    expect(minimumDistance(codewords)).toBe(4)
    expect(isLinearCode(codewords)).toBe(true)
  })

  // -----------------------------------------------------------------------
  // Golay code [23,12,7]
  // -----------------------------------------------------------------------
  it('should construct Golay code [23,12,7]', () => {
    const gc = golayCode()
    expect(gc.n).toBe(23)
    expect(gc.k).toBe(12)
    expect(gc.G.length).toBe(12)
    expect(gc.G[0].length).toBe(23)

    const codewords = generateCode(gc.G)
    expect(codewords.length).toBe(4096) // 2^12
    expect(minimumDistance(codewords)).toBe(7)
  })

  // -----------------------------------------------------------------------
  // Bounds
  // -----------------------------------------------------------------------
  it('should compute Singleton bound', () => {
    expect(singletonBound(7, 4)).toBe(4)   // d <= 4
    expect(singletonBound(3, 1)).toBe(3)   // d <= 3
    expect(singletonBound(23, 12)).toBe(12) // d <= 12
  })

  it('should verify Singleton bound for known codes', () => {
    // Hamming [7,4,3]: 3 <= 4
    expect(satisfiesSingletonBound(7, 4, 3)).toBe(true)
    // Repetition [3,1,3]: 3 <= 3
    expect(satisfiesSingletonBound(3, 1, 3)).toBe(true)
    // Golay [23,12,7]: 7 <= 12
    expect(satisfiesSingletonBound(23, 12, 7)).toBe(true)
  })

  it('should verify Hamming bound', () => {
    // Hamming [7,4,3]: sphere-packing holds
    expect(hammingBound(7, 4, 3)).toBe(true)
    // Repetition [3,1,3]
    expect(hammingBound(3, 1, 3)).toBe(true)
    // Golay [23,12,7]
    expect(hammingBound(23, 12, 7)).toBe(true)
  })

  it('should verify Gilbert-Varshamov bound', () => {
    // A [7,4] code with d=3 exists (we built one!)
    expect(gilbertVarshamovBound(7, 4, 3)).toBe(true)
    // A [7,3] code with d=3
    expect(gilbertVarshamovBound(7, 3, 3)).toBe(true)
  })

  it('should identify perfect codes', () => {
    // Hamming [7,4,3] is perfect
    expect(isPerfectCode(7, 4, 3)).toBe(true)
    // Hamming [15,11,3] is perfect
    expect(isPerfectCode(15, 11, 3)).toBe(true)
    // Hamming [3,1,3] is perfect
    expect(isPerfectCode(3, 1, 3)).toBe(true)
    // Repetition [3,1,3] is also the Hamming [3,1,3] -- same thing
    expect(isPerfectCode(3, 1, 3)).toBe(true)
    // [5,4,2] parity check is NOT perfect
    expect(isPerfectCode(5, 4, 2)).toBe(false)
  })

  // -----------------------------------------------------------------------
  // Dual code
  // -----------------------------------------------------------------------
  it('should compute dual code', () => {
    const hc = hammingCode(3) // [7, 4]
    const dualG = dualCode(hc) // [7, 3] simplex code
    expect(dualG.length).toBe(3)
    expect(dualG[0].length).toBe(7)

    // Verify dual is linear
    const dualCodewords = generateCode(dualG)
    expect(isLinearCode(dualCodewords)).toBe(true)
    expect(dimension(dualCodewords)).toBe(3)
  })

  // -----------------------------------------------------------------------
  // All theorems
  // -----------------------------------------------------------------------
  it('should pass all error-correcting-code theorem tests', () => {
    const results = runErrorCorrectingCodeTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
