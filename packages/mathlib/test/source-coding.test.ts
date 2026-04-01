/**
 * Tests for Information Theory - Source Coding
 */

import { describe, it, expect } from 'vitest'
import {
  createSourceCodingEnv,
  shannonEntropy,
  binaryEntropy,
  optimalCodeLength,
  redundancy,
  mutualRedundancy,
  channelCapacity,
  shannonSourceCodingLowerBound,
  shannonSourceCodingUpperBound,
  buildHuffmanTree,
  assignHuffmanCodes,
  huffmanCodes,
  huffmanEncode,
  huffmanDecode,
  expectedHuffmanLength,
  arithmeticEncode,
  arithmeticDecode,
  ArithmeticEncoder,
  ArithmeticDecoder,
  findLongestMatch,
  lempelZivCompress,
  lempelZivDecompress,
  compressionRatio,
  runSourceCodingTheorems,
} from '../src/Information/SourceCoding.js'

describe('Source Coding', () => {
  it('should create environment', () => {
    const env = createSourceCodingEnv()
    expect(env.has('SourceCode')).toBe(true)
    expect(env.has('CodeWord')).toBe(true)
    expect(env.has('CodeTree')).toBe(true)
  })

  it('should compute Shannon entropy', () => {
    expect(shannonEntropy([0.5, 0.5])).toBeCloseTo(1, 5)
    expect(shannonEntropy([0.25, 0.25, 0.25, 0.25])).toBeCloseTo(2, 5)
    expect(shannonEntropy([1])).toBeCloseTo(0, 5)
  })

  it('should compute binary entropy', () => {
    expect(binaryEntropy(0.5)).toBeCloseTo(1, 5)
    expect(binaryEntropy(0)).toBeCloseTo(0, 5)
    expect(binaryEntropy(1)).toBeCloseTo(0, 5)
  })

  it('should compute optimal code length', () => {
    expect(optimalCodeLength([0.5, 0.5])).toBeCloseTo(1, 5)
  })

  it('should build Huffman tree', () => {
    const symbols = [
      { symbol: 'A', probability: 0.4 },
      { symbol: 'B', probability: 0.3 },
      { symbol: 'C', probability: 0.2 },
      { symbol: 'D', probability: 0.1 },
    ]
    const tree = buildHuffmanTree(symbols)
    expect(tree.probability).toBeCloseTo(1, 5)
  })

  it('should assign Huffman codes', () => {
    const symbols = [
      { symbol: 'A', probability: 0.4 },
      { symbol: 'B', probability: 0.3 },
      { symbol: 'C', probability: 0.2 },
      { symbol: 'D', probability: 0.1 },
    ]
    const codes = huffmanCodes(symbols)
    expect(codes.size).toBe(4)
    expect(codes.has('A')).toBe(true)
    expect(codes.has('B')).toBe(true)
    expect(codes.has('C')).toBe(true)
    expect(codes.has('D')).toBe(true)
  })

  it('should produce prefix-free Huffman codes', () => {
    const symbols = [
      { symbol: 'A', probability: 0.4 },
      { symbol: 'B', probability: 0.3 },
      { symbol: 'C', probability: 0.2 },
      { symbol: 'D', probability: 0.1 },
    ]
    const codes = huffmanCodes(symbols)
    const codeArray = Array.from(codes.values())
    let isPrefixFree = true
    for (let i = 0; i < codeArray.length; i++) {
      for (let j = 0; j < codeArray.length; j++) {
        if (i !== j && codeArray[i].startsWith(codeArray[j])) {
          isPrefixFree = false
        }
      }
    }
    expect(isPrefixFree).toBe(true)
  })

  it('should encode and decode with Huffman', () => {
    const symbols = [
      { symbol: 'A', probability: 0.4 },
      { symbol: 'B', probability: 0.3 },
      { symbol: 'C', probability: 0.2 },
      { symbol: 'D', probability: 0.1 },
    ]
    const codes = huffmanCodes(symbols)
    const message = 'ABACABD'
    const encoded = huffmanEncode(message, codes)
    const decoded = huffmanDecode(encoded, codes)
    expect(decoded).toBe(message)
  })

  it('should compute expected Huffman length', () => {
    const symbols = [
      { symbol: 'A', probability: 0.4 },
      { symbol: 'B', probability: 0.3 },
      { symbol: 'C', probability: 0.2 },
      { symbol: 'D', probability: 0.1 },
    ]
    const len = expectedHuffmanLength(symbols)
    const entropy = shannonEntropy([0.4, 0.3, 0.2, 0.1])
    expect(len).toBeGreaterThanOrEqual(entropy - 0.1)
    expect(len).toBeLessThanOrEqual(entropy + 1)
  })

  it('should arithmetic encode and decode', () => {
    const { lowBits, highBits } = arithmeticEncode(50, 0, 100, 16)
    const decoded = arithmeticDecode(lowBits, highBits, 0, 100, 16)
    expect(decoded).toBeCloseTo(50, 0)
  })

  it('should use ArithmeticEncoder', () => {
    const encoder = new ArithmeticEncoder(0, 100, 16)
    encoder.encode(25)
    encoder.encode(75)
    const bits = encoder.getEncodedBits()
    expect(bits.length).toBeGreaterThan(0)
    expect(bits.every(b => b === 0 || b === 1)).toBe(true)
  })

  it('should compress and decompress with Lempel-Ziv', () => {
    const data = 'ABRACADABRAABRACADABRA'
    const compressed = lempelZivCompress(data, 12)
    const decompressed = lempelZivDecompress(compressed, 12)
    expect(decompressed).toBe(data)
  })

  it('should compute compression ratio', () => {
    const data = 'AAAAAABBBBBCCCCCDDDDD'
    const compressed = lempelZivCompress(data, 10)
    const ratio = compressionRatio(data, compressed)
    expect(ratio).toBeGreaterThan(0)
  })

  it('should compute redundancy', () => {
    expect(redundancy([0.5, 0.5])).toBeCloseTo(0, 5)
    expect(redundancy([0.25, 0.25, 0.25, 0.25])).toBeCloseTo(0, 5)
  })

  it('should compute channel capacity', () => {
    expect(channelCapacity(0)).toBeCloseTo(0, 5)
    expect(channelCapacity(0.5)).toBeCloseTo(0, 5)
  })

  it('should compute Shannon bounds', () => {
    const probs = [0.4, 0.3, 0.2, 0.1]
    const lower = shannonSourceCodingLowerBound(probs)
    const upper = shannonSourceCodingUpperBound(probs, 4)
    expect(lower).toBeGreaterThan(0)
    expect(upper).toBeGreaterThanOrEqual(lower)
  })

  it('should pass all theorem tests', () => {
    const results = runSourceCodingTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual({ name: r.name, result: true })
    }
  })
})
