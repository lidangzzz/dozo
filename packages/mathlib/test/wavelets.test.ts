/**
 * Tests for Wavelet Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createWaveletEnv,
  haarWavelet,
  haarScaling,
  haarTransform,
  haarInverse,
  haarDecompose,
  haarReconstruct,
  daubechiesD4Transform,
  daubechiesD4Inverse,
  daubechiesD4MultiLevel,
  mraDecompose,
  mraReconstruct,
  waveletPacketDecompose,
  collectPacketLevel,
  waveletPacketReconstruct,
  verifyHaarEnergyPreservation,
  verifyHaarReconstruction,
  verifyD4Reconstruction,
  runWaveletTheorems
} from '../src/Analysis/Wavelets'

describe('Wavelet Analysis', () => {
  it('should create environment', () => {
    const env = createWaveletEnv()
    expect(env.has('WaveletTransform')).toBe(true)
    expect(env.has('MultiResolution')).toBe(true)
  })

  it('should compute Haar wavelet function', () => {
    expect(haarWavelet(0.25)).toBe(1)
    expect(haarWavelet(0.75)).toBe(-1)
    expect(haarWavelet(-0.5)).toBe(0)
    expect(haarWavelet(1.5)).toBe(0)
  })

  it('should compute Haar scaling function', () => {
    expect(haarScaling(0.5)).toBe(1)
    expect(haarScaling(-0.5)).toBe(0)
    expect(haarScaling(1.5)).toBe(0)
  })

  it('should compute Haar transform', () => {
    const signal = [1, 2, 3, 4]
    const levels = haarTransform(signal)
    expect(levels.length).toBe(2)
    expect(levels[0].approx.length).toBe(2)
    expect(levels[0].detail.length).toBe(2)
    expect(levels[1].approx.length).toBe(1)
    expect(levels[1].detail.length).toBe(1)
    expect(levels[0].approx[0]).toBeCloseTo((1 + 2) / Math.SQRT2, 10)
    expect(levels[0].approx[1]).toBeCloseTo((3 + 4) / Math.SQRT2, 10)
    expect(levels[0].detail[0]).toBeCloseTo((1 - 2) / Math.SQRT2, 10)
    expect(levels[0].detail[1]).toBeCloseTo((3 - 4) / Math.SQRT2, 10)
  })

  it('should invert Haar transform', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const levels = haarTransform(signal)
    const recovered = haarInverse(levels, signal.length)
    recovered.forEach((x, i) => {
      expect(x).toBeCloseTo(signal[i], 10)
    })
  })

  it('should decompose and reconstruct with flat Haar', () => {
    const signal = [4, 6, 10, 12, 8, 6, 5, 5]
    const coeffs = haarDecompose(signal)
    const recovered = haarReconstruct(coeffs, signal.length)
    recovered.forEach((x, i) => {
      expect(x).toBeCloseTo(signal[i], 10)
    })
  })

  it('should preserve energy in Haar transform', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    expect(verifyHaarEnergyPreservation(signal)).toBe(true)
  })

  it('should verify Haar reconstruction', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    expect(verifyHaarReconstruction(signal)).toBe(true)
  })

  it('should compute Daubechies D4 transform', () => {
    const signal = Array(16).fill(0).map((_: number, i: number) => Math.sin(2 * Math.PI * i / 16))
    const { approx, detail } = daubechiesD4Transform(signal)
    expect(approx.length).toBe(8)
    expect(detail.length).toBe(8)
  })

  it('should invert Daubechies D4 transform', () => {
    const signal = Array(16).fill(0).map((_: number, i: number) => Math.sin(2 * Math.PI * i / 16))
    const { approx, detail } = daubechiesD4Transform(signal)
    const recovered = daubechiesD4Inverse(approx, detail)
    recovered.forEach((x, i) => {
      expect(x).toBeCloseTo(signal[i], 3)
    })
  })

  it('should compute multi-level Daubechies D4', () => {
    const signal = Array(64).fill(0).map((_: number, i: number) => Math.sin(2 * Math.PI * i / 16))
    const levels = daubechiesD4MultiLevel(signal, 2)
    expect(levels.length).toBeGreaterThanOrEqual(1)
  })

  it('should compute MRA decomposition', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const mra = mraDecompose(signal, 3)
    expect(mra.length).toBe(3)
    expect(mra[0].level).toBe(1)
    expect(mra[1].level).toBe(2)
    expect(mra[2].level).toBe(3)
  })

  it('should reconstruct from MRA', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const mra = mraDecompose(signal, 3)
    const recovered = mraReconstruct(mra, 1)
    recovered.forEach((x, i) => {
      expect(x).toBeCloseTo(signal[i], 10)
    })
  })

  it('should compute wavelet packet decomposition', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const packet = waveletPacketDecompose(signal, 2)
    expect(packet.level).toBe(0)
    expect(packet.index).toBe(0)
    expect(packet.children[0]).not.toBeNull()
    expect(packet.children[1]).not.toBeNull()
  })

  it('should collect packet coefficients at a given level', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const packet = waveletPacketDecompose(signal, 2)
    const level2Coeffs = collectPacketLevel(packet, 2)
    expect(level2Coeffs.length).toBe(4)
  })

  it('should reconstruct from wavelet packet', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const packet = waveletPacketDecompose(signal, 3)
    const recovered = waveletPacketReconstruct(packet)
    recovered.forEach((x, i) => {
      expect(x).toBeCloseTo(signal[i], 10)
    })
  })

  it('should pass all wavelet theorem tests', () => {
    const results = runWaveletTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
