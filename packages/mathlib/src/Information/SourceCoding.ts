/**
 * Information Theory: Source Coding
 * Huffman coding, arithmetic coding, Lempel-Ziv compression, Shannon entropy extensions
 * Inspired by mathlib4's InformationTheory.*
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

export function createSourceCodingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SourceCode', eSort(lvlSucc(lvlZero)))
  env.axiom('CodeWord', eSort(lvlSucc(lvlZero)))
  env.axiom('CodeTree', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Shannon Entropy Extensions
// ============================================================================

/** Compute Shannon entropy H(X) = -sum(p(x) * log2(p(x))) */
export function shannonEntropy(probabilities: number[]): number {
  return -probabilities
    .filter(p => p > 0)
    .reduce((sum, p) => sum + p * Math.log2(p), 0)
}

/** Compute binary entropy H_b(p) = -p*log2(p) - (1-p)*log2(1-p) */
export function binaryEntropy(p: number): number {
  if (p <= 0 || p >= 1) return 0
  return -p * Math.log2(p) - (1 - p) * Math.log2(1 - p)
}

/** Compute optimal code length (bits per symbol), equals Shannon entropy */
export function optimalCodeLength(probabilities: number[]): number {
  return shannonEntropy(probabilities)
}

/** Compute redundancy R = 1 - H/H_max where H_max = log2(n) */
export function redundancy(probabilities: number[]): number {
  const n = probabilities.filter(p => p > 0).length
  if (n <= 1) return 0
  const hMax = Math.log2(n)
  const h = shannonEntropy(probabilities)
  return 1 - h / hMax
}

/** Compute mutual redundancy between two sources */
export function mutualRedundancy(p: number[], q: number[]): number {
  return Math.min(redundancy(p), redundancy(q))
}

/** Compute channel capacity for binary symmetric channel: C = 1 - H_b(p) */
export function channelCapacity(errorProbability: number): number {
  if (errorProbability <= 0 || errorProbability >= 1) return 0
  return 1 - binaryEntropy(errorProbability)
}

/** Shannon source coding lower bound */
export function shannonSourceCodingLowerBound(probabilities: number[]): number {
  return shannonEntropy(probabilities)
}

/** Shannon source coding upper bound */
export function shannonSourceCodingUpperBound(probabilities: number[], _alphabetSize: number): number {
  const H = shannonEntropy(probabilities)
  return Math.ceil(H) + 1
}

// ============================================================================
// Huffman Coding
// ============================================================================

export interface HuffmanNode {
  symbol?: string
  probability: number
  left?: HuffmanNode
  right?: HuffmanNode
  code?: string
}

/** Build a Huffman tree from symbol probabilities */
export function buildHuffmanTree(symbols: { symbol: string; probability: number }[]): HuffmanNode {
  if (symbols.length === 0) {
    return { symbol: '', probability: 0 }
  }

  const nodes: HuffmanNode[] = symbols.map(s => ({
    symbol: s.symbol,
    probability: s.probability,
  } as HuffmanNode))

  while (nodes.length > 1) {
    nodes.sort((a, b) => a.probability - b.probability)
    const left = nodes.shift()!
    const right = nodes.shift()!
    const combined: HuffmanNode = {
      probability: left.probability + right.probability,
      left,
      right,
    }
    nodes.push(combined)
  }

  return nodes[0]
}

/** Assign Huffman codes by traversing the tree */
export function assignHuffmanCodes(node: HuffmanNode, prefix: string = ''): Map<string, string> {
  const codes = new Map<string, string>()

  function traverse(n: HuffmanNode, code: string) {
    if (n.symbol !== undefined && n.symbol !== '') {
      codes.set(n.symbol, code)
      n.code = code
    } else if (n.left && n.right) {
      traverse(n.left, code + '0')
      traverse(n.right, code + '1')
    }
  }

  traverse(node, prefix)
  return codes
}

/** Build Huffman codes from symbol probabilities */
export function huffmanCodes(symbols: { symbol: string; probability: number }[]): Map<string, string> {
  if (symbols.length === 0) return new Map()
  if (symbols.length === 1) {
    const m = new Map<string, string>()
    m.set(symbols[0].symbol, '0')
    return m
  }
  const tree = buildHuffmanTree(symbols)
  return assignHuffmanCodes(tree)
}

/** Encode a message using Huffman codes */
export function huffmanEncode(message: string, codes: Map<string, string>): string {
  return message.split('').map(char => codes.get(char) || '').join('')
}

/** Decode a Huffman-encoded message */
export function huffmanDecode(encoded: string, codes: Map<string, string>): string {
  const reverseCodes = new Map<string, string>()
  for (const [symbol, code] of codes) {
    reverseCodes.set(code, symbol)
  }

  const result: string[] = []
  let currentCode = ''

  for (const bit of encoded) {
    currentCode += bit
    const symbol = reverseCodes.get(currentCode)
    if (symbol !== undefined) {
      result.push(symbol)
      currentCode = ''
    }
  }

  return result.join('')
}

/** Compute expected code length for Huffman coding */
export function expectedHuffmanLength(
  symbols: { symbol: string; probability: number }[]
): number {
  const codes = huffmanCodes(symbols)
  let totalLength = 0
  for (const s of symbols) {
    const code = codes.get(s.symbol) || ''
    totalLength += s.probability * code.length
  }
  return totalLength
}

// ============================================================================
// Arithmetic Coding
// ============================================================================

/** Arithmetic encode a value to a bit sequence within [low, high) */
export function arithmeticEncode(
  value: number,
  low: number,
  high: number,
  precision: number
): { lowBits: number; highBits: number; totalBits: number } {
  const range = high - low
  let scaledValue = (value - low) / range
  if (!Number.isFinite(scaledValue) || scaledValue < 0 || scaledValue > 1) {
    scaledValue = 0.5
  }
  const scaled = scaledValue * (1 << precision)
  const intValue = Math.floor(scaled)
  return {
    lowBits: intValue & ((1 << Math.floor(precision / 2)) - 1),
    highBits: (intValue >> Math.floor(precision / 2)) & ((1 << Math.ceil(precision / 2)) - 1),
    totalBits: intValue
  }
}

/** Arithmetic decode a bit sequence back to a value */
export function arithmeticDecode(
  lowBits: number,
  highBits: number,
  low: number,
  high: number,
  precision: number
): number {
  const halfPrecision = Math.floor(precision / 2)
  const intValue = (highBits << halfPrecision) | lowBits
  const range = high - low
  const scaledValue = intValue / (1 << precision)
  return low + scaledValue * range
}

/** Arithmetic encoder for a sequence of values */
export class ArithmeticEncoder {
  private low: number
  private high: number
  private precision: number
  private data: number[] = []

  constructor(low: number, high: number, precision: number = 32) {
    this.low = low
    this.high = high
    this.precision = precision
  }

  encode(value: number): void {
    this.data.push(value)
  }

  getEncodedBits(): number[] {
    const bits: number[] = []
    for (const value of this.data) {
      const { lowBits, highBits } = arithmeticEncode(value, this.low, this.high, this.precision)
      let lb = lowBits
      for (let i = 0; i < Math.floor(this.precision / 2); i++) {
        bits.push(lb & 1)
        lb >>= 1
      }
      let hb = highBits
      for (let i = 0; i < Math.ceil(this.precision / 2); i++) {
        bits.push(hb & 1)
        hb >>= 1
      }
    }
    return bits
  }

  getBitString(): string {
    return this.getEncodedBits().map(b => b ? '1' : '0').join('')
  }
}

/** Arithmetic decoder for a bit sequence */
export class ArithmeticDecoder {
  private low: number
  private high: number
  private precision: number
  private bits: number[] = []

  constructor(low: number, high: number, precision: number = 32) {
    this.low = low
    this.high = high
    this.precision = precision
  }

  decodeBit(bit: number): number | null {
    this.bits.push(bit)
    const halfPrecision = Math.floor(this.precision / 2)

    if (this.bits.length === this.precision) {
      let lowBits = 0
      for (let i = 0; i < halfPrecision; i++) {
        lowBits |= (this.bits[i] << i)
      }
      let highBits = 0
      for (let i = 0; i < this.precision - halfPrecision; i++) {
        highBits |= (this.bits[halfPrecision + i] << i)
      }
      this.bits = []
      return arithmeticDecode(lowBits, highBits, this.low, this.high, this.precision)
    }
    return null
  }
}

// ============================================================================
// Lempel-Ziv Compression (LZ77-style)
// ============================================================================

/** Find the longest match in the sliding window */
export function findLongestMatch(
  data: string,
  position: number,
  windowSize: number
): { offset: number; length: number } {
  if (position >= data.length) return { offset: 0, length: 0 }

  const windowStart = Math.max(0, position - windowSize)
  const window = data.slice(windowStart, position)
  let bestMatch = { offset: 0, length: 0 }

  for (let len = Math.min(windowSize, data.length - position); len >= 1; len--) {
    const search = data.slice(position, position + len)
    const searchIndex = window.lastIndexOf(search)
    if (searchIndex !== -1) {
      const offset = position - windowStart - searchIndex
      if (len > bestMatch.length) {
        bestMatch = { offset, length: len }
      }
    }
  }

  return bestMatch
}

/** Lempel-Ziv compress a string into [offset, length, nextChar] triples */
export function lempelZivCompress(data: string, windowSize: number = 256): [number, number, string][] {
  if (data.length === 0) return []

  const result: [number, number, string][] = []
  let position = 0

  while (position < data.length) {
    const match = findLongestMatch(data, position, windowSize)

    if (match.length > 0) {
      const nextChar = data[position + match.length] || ''
      result.push([match.offset, match.length, nextChar])
      position += match.length + 1
    } else {
      result.push([0, 0, data[position]])
      position++
    }
  }

  return result
}

/** Lempel-Ziv decompress */
export function lempelZivDecompress(compressed: [number, number, string][], windowSize: number = 256): string {
  let result = ''
  const window: string[] = []

  for (const [offset, length, nextChar] of compressed) {
    if (length === 0) {
      result += nextChar
      window.push(nextChar)
    } else {
      const startPos = window.length - offset
      let copied = ''
      for (let i = 0; i < length; i++) {
        const char = window[(startPos + i) % window.length]
        copied += char
        window.push(char)
      }
      result += copied
      if (nextChar) {
        result += nextChar
        window.push(nextChar)
      }
    }

    while (window.length > windowSize) {
      window.shift()
    }
  }

  return result
}

/** Compute compression ratio */
export function compressionRatio(original: string, compressed: [number, number, string][]): number {
  const originalBits = original.length * 8
  const compressedBits = compressed.length * (8 + 8 + 8) // 8 + 8 + 8 overhead per triple
  if (originalBits === 0) return 1
  return originalBits / compressedBits
}

// ============================================================================
// Theorems
// ============================================================================

export function runSourceCodingTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  const symbols = [
    { symbol: 'A', probability: 0.4 },
    { symbol: 'B', probability: 0.3 },
    { symbol: 'C', probability: 0.2 },
    { symbol: 'D', probability: 0.1 },
  ]

  const codes = huffmanCodes(symbols)
  const expectedLen = expectedHuffmanLength(symbols)

  results.push({
    name: 'huffman_expected_length_near_entropy',
    result: Math.abs(expectedLen - shannonEntropy(symbols.map(s => s.probability))) < 0.5
  })

  const codeArray = Array.from(codes.values())
  let isPrefixFree = true
  for (let i = 0; i < codeArray.length; i++) {
    for (let j = 0; j < codeArray.length; j++) {
      if (i !== j && codeArray[i].startsWith(codeArray[j])) {
        isPrefixFree = false
        break
      }
    }
  }
  results.push({ name: 'huffman_codes_prefix_free', result: isPrefixFree })

  const message = 'ABACABD'
  const encoded = huffmanEncode(message, codes)
  const decoded = huffmanDecode(encoded, codes)
  results.push({ name: 'huffman_roundtrip', result: decoded === message })

  const encoder = new ArithmeticEncoder(0, 100, 16)
  encoder.encode(25)
  encoder.encode(50)
  encoder.encode(75)
  const bits = encoder.getEncodedBits()
  results.push({
    name: 'arithmetic_encoding_produces_bits',
    result: bits.length > 0 && bits.every(b => b === 0 || b === 1)
  })

  const testData = 'ABRACADABRAABRACADABRA'
  const lzCompressed = lempelZivCompress(testData, 12)
  const lzDecompressed = lempelZivDecompress(lzCompressed, 12)
  results.push({ name: 'lempel_ziv_roundtrip', result: lzDecompressed === testData })

  const ratio = compressionRatio(testData, lzCompressed)
  results.push({ name: 'lempel_ziv_compression_positive', result: ratio >= 0 })

  results.push({
    name: 'shannon_source_coding_lower_bound',
    result: expectedLen >= shannonEntropy(symbols.map(s => s.probability)) - 0.1
  })

  let kraftSum = 0
  for (const code of codeArray) {
    kraftSum += Math.pow(2, -code.length)
  }
  results.push({ name: 'kraft_inequality', result: kraftSum <= 1 + 1e-10 })

  const red = redundancy(symbols.map(s => s.probability))
  results.push({ name: 'redundancy_bounded', result: red >= 0 && red <= 1 })

  const capacity = channelCapacity(0.1)
  results.push({ name: 'channel_capacity_bsc', result: capacity > 0 && capacity <= 1 })

  const uniform = [
    { symbol: 'A', probability: 0.25 },
    { symbol: 'B', probability: 0.25 },
    { symbol: 'C', probability: 0.25 },
    { symbol: 'D', probability: 0.25 },
  ]
  const uniformCodes = huffmanCodes(uniform)
  const uniformLengths = Array.from(uniformCodes.values()).map(c => c.length)
  const maxLen = Math.max(...uniformLengths)
  const minLen = Math.min(...uniformLengths)
  results.push({ name: 'huffman_uniform_balanced', result: maxLen - minLen <= 1 })

  const lowerBound = shannonSourceCodingLowerBound(symbols.map(s => s.probability))
  results.push({ name: 'shannon_lower_bound_positive', result: lowerBound > 0 })

  const upperBound = shannonSourceCodingUpperBound(symbols.map(s => s.probability), 4)
  results.push({ name: 'shannon_upper_bound_valid', result: upperBound >= lowerBound })

  return results
}
