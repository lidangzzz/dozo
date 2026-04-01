/**
 * Tests for Coding Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createCodingTheoryEnv,
  hammingDistance,
  hammingWeight,
  hammingTriangleInequality,
  hammingSymmetry,
  hammingNonNegativity,
  hammingIdentity,
  hammingCodeEncode,
  hammingCodeDecode,
  parityCheckMultiply,
  hammingParityCheck,
  repetitionEncode,
  repetitionDecode,
  minimumDistance,
  errorCorrectionCapability,
  singletonBound,
  runCodingTheoryTheorems
} from '../src/Information/CodingTheory'

describe('Coding Theory', () => {
  it('should create environment', () => {
    const env = createCodingTheoryEnv()
    expect(env.has('Code')).toBe(true)
    expect(env.has('HammingDistance')).toBe(true)
    expect(env.has('LinearCode')).toBe(true)
  })

  it('should compute Hamming distance', () => {
    expect(hammingDistance([0, 0, 0], [1, 1, 1])).toBe(3)
    expect(hammingDistance([1, 0, 1], [1, 0, 1])).toBe(0)
    expect(hammingDistance([1, 0], [0, 1])).toBe(2)
  })

  it('should compute Hamming weight', () => {
    expect(hammingWeight([0, 1, 0, 1, 1])).toBe(3)
    expect(hammingWeight([0, 0, 0])).toBe(0)
    expect(hammingWeight([1, 1, 1])).toBe(3)
  })

  it('should verify Hamming distance properties', () => {
    expect(hammingTriangleInequality([0, 1, 0], [1, 1, 1], [0, 0, 1])).toBe(true)
    expect(hammingSymmetry([0, 1], [1, 0])).toBe(true)
    expect(hammingNonNegativity([0, 1], [1, 0])).toBe(true)
    expect(hammingIdentity([1, 0, 1], [1, 0, 1])).toBe(true)
  })

  it('should encode Hamming (7,4)', () => {
    const encoded = hammingCodeEncode([1, 0, 1, 1])
    expect(encoded.length).toBe(7)
    expect(encoded.every(b => b === 0 || b === 1)).toBe(true)
  })

  it('should decode Hamming (7,4) without errors', () => {
    const msg = [1, 0, 1, 1]
    const encoded = hammingCodeEncode(msg)
    const decoded = hammingCodeDecode(encoded)
    expect(decoded).toEqual(msg)
  })

  it('should correct single-bit errors', () => {
    const msg = [1, 1, 0, 0]
    const encoded = hammingCodeEncode(msg)
    const corrupted = [...encoded]
    corrupted[2] = corrupted[2] === 0 ? 1 : 0
    const decoded = hammingCodeDecode(corrupted)
    expect(decoded).toEqual(msg)
  })

  it('should verify parity check of valid codeword', () => {
    const encoded = hammingCodeEncode([0, 1, 1, 0])
    const syndrome = parityCheckMultiply(hammingParityCheck, encoded)
    expect(syndrome.every(s => s === 0)).toBe(true)
  })

  it('should encode/decode repetition code', () => {
    const msg = [1, 0, 1]
    const encoded = repetitionEncode(msg, 3)
    expect(encoded.length).toBe(9)
    const decoded = repetitionDecode(encoded, 3)
    expect(decoded).toEqual(msg)
  })

  it('should correct repetition code errors', () => {
    const msg = [1, 0, 1]
    const encoded = repetitionEncode(msg, 3)
    const corrupted = [...encoded]
    corrupted[1] = 0 // flip one bit in first group
    corrupted[4] = 1 // flip one bit in second group
    const decoded = repetitionDecode(corrupted, 3)
    expect(decoded).toEqual(msg)
  })

  it('should compute error correction capability', () => {
    expect(errorCorrectionCapability(3)).toBe(1)
    expect(errorCorrectionCapability(5)).toBe(2)
    expect(errorCorrectionCapability(1)).toBe(0)
  })

  it('should verify Singleton bound', () => {
    expect(singletonBound(7, 4, 3)).toBe(true) // Hamming (7,4)
    expect(singletonBound(7, 4, 5)).toBe(false) // violates bound
  })

  it('should pass all coding theory theorem tests', () => {
    const results = runCodingTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
