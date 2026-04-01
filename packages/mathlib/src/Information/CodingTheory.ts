/**
 * Coding Theory: Error-correcting codes, Hamming distance, linear codes
 * Inspired by mathlib4's CodingTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createCodingTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Code', eSort(lvlSucc(lvlZero)))
  env.axiom('HammingDistance', eSort(lvlSucc(lvlZero)))
  env.axiom('LinearCode', eSort(lvlSucc(lvlZero)))
  return env
}

// Hamming distance between two vectors
export function hammingDistance(a: number[], b: number[]): number {
  let dist = 0
  for (let i = 0; i < Math.max(a.length, b.length); i++) {
    if ((a[i] || 0) !== (b[i] || 0)) dist++
  }
  return dist
}

// Hamming weight (number of non-zero entries)
export function hammingWeight(v: number[]): number {
  return v.filter(x => x !== 0).length
}

// Hamming distance properties
export function hammingTriangleInequality(a: number[], b: number[], c: number[]): boolean {
  return hammingDistance(a, c) <= hammingDistance(a, b) + hammingDistance(b, c)
}

export function hammingSymmetry(a: number[], b: number[]): boolean {
  return hammingDistance(a, b) === hammingDistance(b, a)
}

export function hammingNonNegativity(a: number[], b: number[]): boolean {
  return hammingDistance(a, b) >= 0
}

export function hammingIdentity(a: number[], b: number[]): boolean {
  return hammingDistance(a, b) === 0 && arraysEqual(a, b)
}

function arraysEqual(a: number[], b: number[]): boolean {
  if (a.length !== b.length) return false
  return a.every((v, i) => v === b[i])
}

// Binary symmetric channel
export function binarySymmetricChannel(codeword: number[], errorRate: number, seed: number): number[] {
  // Deterministic pseudo-random based on seed
  let s = seed
  const result: number[] = []
  for (const bit of codeword) {
    s = (s * 1103515245 + 12345) & 0x7fffffff
    const rand = s / 0x7fffffff
    if (rand < errorRate) {
      result.push(bit === 0 ? 1 : 0)
    } else {
      result.push(bit)
    }
  }
  return result
}

// Parity check matrix multiplication (over GF(2))
export function parityCheckMultiply(H: number[][], v: number[]): number[] {
  const result: number[] = []
  for (let i = 0; i < H.length; i++) {
    let sum = 0
    for (let j = 0; j < H[i].length; j++) {
      sum += H[i][j] * v[j]
    }
    result.push(sum % 2)
  }
  return result
}

// Generator matrix multiplication (over GF(2))
export function generatorMultiply(G: number[][], message: number[]): number[] {
  const n = G[0].length
  const result: number[] = new Array(n).fill(0)
  for (let i = 0; i < message.length; i++) {
    for (let j = 0; j < n; j++) {
      result[j] = (result[j] + message[i] * G[i][j]) % 2
    }
  }
  return result
}

// Hamming code (7,4) - encodes 4 bits into 7 bits
// Systematic form: first 3 bits are parity, last 4 are data bits
export function hammingCodeEncode(message: number[]): number[] {
  if (message.length !== 4) throw new Error('Message must be 4 bits')
  const [d1, d2, d3, d4] = message
  // Parity bits
  const p1 = (d1 + d2 + d4) % 2
  const p2 = (d1 + d3 + d4) % 2
  const p3 = (d2 + d3 + d4) % 2
  return [p1, p2, d1, p3, d2, d3, d4]
}

// Hamming code (7,4) parity check matrix
// Codeword format: [p1, p2, d1, p3, d2, d3, d4]
// p1 = d1 ⊕ d2 ⊕ d4  → check: p1 ⊕ d1 ⊕ d2 ⊕ d4 = 0
// p2 = d1 ⊕ d3 ⊕ d4  → check: p2 ⊕ d1 ⊕ d3 ⊕ d4 = 0
// p3 = d2 ⊕ d3 ⊕ d4  → check: p3 ⊕ d2 ⊕ d3 ⊕ d4 = 0
export const hammingParityCheck: number[][] = [
  [1, 0, 1, 0, 1, 0, 1],  // p1 + d1 + d2 + d4
  [0, 1, 1, 0, 0, 1, 1],  // p2 + d1 + d3 + d4
  [0, 0, 0, 1, 1, 1, 1]   // p3 + d2 + d3 + d4
]

// Decode Hamming (7,4) code with error correction
export function hammingCodeDecode(received: number[]): number[] {
  const syndrome = parityCheckMultiply(hammingParityCheck, received)

  // If syndrome is zero, no error
  if (syndrome.every(s => s === 0)) {
    return extractMessage(received)
  }

  // Find error position from syndrome
  // The syndrome matches the column of H at the error position
  let errorPos = -1
  for (let j = 0; j < 7; j++) {
    const col = hammingParityCheck.map(row => row[j])
    if (col[0] === syndrome[0] && col[1] === syndrome[1] && col[2] === syndrome[2]) {
      errorPos = j
      break
    }
  }

  // Correct the error
  const corrected = [...received]
  if (errorPos >= 0 && errorPos < 7) {
    corrected[errorPos] = corrected[errorPos] === 0 ? 1 : 0
  }

  return extractMessage(corrected)
}

function extractMessage(codeword: number[]): number[] {
  // In our systematic encoding: [p1, p2, d1, p3, d2, d3, d4]
  // Data bits are at positions 2, 4, 5, 6
  return [codeword[2], codeword[4], codeword[5], codeword[6]]
}

// Repetition code (encode by repeating each bit n times)
export function repetitionEncode(message: number[], n: number): number[] {
  const result: number[] = []
  for (const bit of message) {
    for (let i = 0; i < n; i++) {
      result.push(bit)
    }
  }
  return result
}

// Decode repetition code (majority vote)
export function repetitionDecode(received: number[], n: number): number[] {
  const result: number[] = []
  for (let i = 0; i < received.length; i += n) {
    let ones = 0
    for (let j = 0; j < n; j++) {
      if (received[i + j] === 1) ones++
    }
    result.push(ones > n / 2 ? 1 : 0)
  }
  return result
}

// Minimum distance of a code
export function minimumDistance(codewords: number[][]): number {
  let minDist = Infinity
  for (let i = 0; i < codewords.length; i++) {
    for (let j = i + 1; j < codewords.length; j++) {
      const d = hammingDistance(codewords[i], codewords[j])
      if (d < minDist) minDist = d
    }
  }
  return minDist
}

// Error correction capability: t = floor((d_min - 1) / 2)
export function errorCorrectionCapability(minDist: number): number {
  return Math.floor((minDist - 1) / 2)
}

// Singleton bound: d_min <= n - k + 1
export function singletonBound(n: number, k: number, dMin: number): boolean {
  return dMin <= n - k + 1
}

// Hamming bound: 2^k <= 2^n / sum_{i=0}^{t} C(n, i)
export function hammingBound(n: number, k: number, t: number): boolean {
  let sum = 0
  for (let i = 0; i <= t; i++) {
    sum += binomial(n, i)
  }
  return Math.pow(2, k) <= Math.pow(2, n) / sum
}

function binomial(n: number, k: number): number {
  if (k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < k; i++) {
    result = result * (n - i) / (i + 1)
  }
  return result
}

// Theorems
export function runCodingTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Hamming distance properties
  results.push({
    name: 'hamming_triangle',
    result: hammingTriangleInequality([0, 1, 0], [1, 1, 1], [0, 0, 1])
  })
  results.push({
    name: 'hamming_symmetry',
    result: hammingSymmetry([0, 1, 0], [1, 0, 1])
  })
  results.push({
    name: 'hamming_nonneg',
    result: hammingNonNegativity([0, 1], [1, 0])
  })
  results.push({
    name: 'hamming_identity',
    result: hammingIdentity([1, 0, 1], [1, 0, 1])
  })

  // Hamming weight
  results.push({
    name: 'hamming_weight',
    result: hammingWeight([0, 1, 0, 1, 1]) === 3
  })

  // Hamming distance
  results.push({
    name: 'hamming_distance_basic',
    result: hammingDistance([0, 0, 0], [1, 1, 1]) === 3
  })

  // Hamming (7,4) encode/decode roundtrip
  const msg = [1, 0, 1, 1]
  const encoded = hammingCodeEncode(msg)
  const decoded = hammingCodeDecode(encoded)
  results.push({
    name: 'hamming_74_roundtrip',
    result: arraysEqual(decoded, msg)
  })

  // Hamming (7,4) error correction
  const encoded2 = hammingCodeEncode([1, 1, 0, 0])
  const corrupted = [...encoded2]
  corrupted[2] = corrupted[2] === 0 ? 1 : 0 // flip one bit
  const decoded2 = hammingCodeDecode(corrupted)
  results.push({
    name: 'hamming_74_error_correction',
    result: arraysEqual(decoded2, [1, 1, 0, 0])
  })

  // Repetition code
  const repMsg = [1, 0, 1]
  const repEncoded = repetitionEncode(repMsg, 3)
  const repCorrupted = [...repEncoded]
  repCorrupted[1] = 0 // corrupt first bit
  repCorrupted[4] = 1 // corrupt second bit
  const repDecoded = repetitionDecode(repCorrupted, 3)
  results.push({
    name: 'repetition_code_correction',
    result: arraysEqual(repDecoded, repMsg)
  })

  // Parity check: syndrome of valid codeword is zero
  const encoded3 = hammingCodeEncode([0, 1, 1, 0])
  const syndrome = parityCheckMultiply(hammingParityCheck, encoded3)
  results.push({
    name: 'parity_check_zero',
    result: syndrome.every(s => s === 0)
  })

  // Singleton bound for Hamming (7,4): d_min <= 7 - 4 + 1 = 4
  results.push({
    name: 'singleton_bound',
    result: singletonBound(7, 4, 3) // d_min = 3 <= 4
  })

  // Minimum distance of Hamming (7,4) is 3
  const allHammingCodewords: number[][] = []
  for (let i = 0; i < 16; i++) {
    const bits = [(i >> 3) & 1, (i >> 2) & 1, (i >> 1) & 1, i & 1]
    allHammingCodewords.push(hammingCodeEncode(bits))
  }
  const dMin = minimumDistance(allHammingCodewords)
  results.push({
    name: 'hamming_min_distance',
    result: dMin === 3
  })

  // Error correction capability
  results.push({
    name: 'error_correction_cap',
    result: errorCorrectionCapability(3) === 1
  })

  return results
}
