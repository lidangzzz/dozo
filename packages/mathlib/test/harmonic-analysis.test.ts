/**
 * Tests for Harmonic Analysis
 */

import { describe, it, expect } from 'vitest'
import {
  createHarmonicAnalysisEnv,
  associatedLegendre,
  sphericalHarmonic,
  haarWavelet,
  haarScaling,
  haarTransform,
  inverseHaarTransform,
  waveletParseval,
  dct,
  idct,
  dctRoundtrip,
  runHarmonicAnalysisTheorems
} from '../src/Analysis/HarmonicAnalysis'

describe('Harmonic Analysis', () => {
  it('should create environment', () => {
    const env = createHarmonicAnalysisEnv()
    expect(env.has('SphericalHarmonic')).toBe(true)
    expect(env.has('Wavelet')).toBe(true)
    expect(env.has('FourierTransform')).toBe(true)
  })

  it('should compute associated Legendre', () => {
    expect(associatedLegendre(0, 0, 0.5)).toBeCloseTo(1, 5)
    expect(associatedLegendre(1, 0, 0.5)).toBeCloseTo(0.5, 5)
    expect(associatedLegendre(1, 1, 0.5)).toBeCloseTo(-Math.sqrt(0.75), 5)
  })

  it('should compute spherical harmonics', () => {
    const Y00 = sphericalHarmonic(0, 0, 0, 0)
    expect(Y00).toBeCloseTo(1 / (2 * Math.sqrt(Math.PI)), 8)
  })

  it('should compute Haar wavelet', () => {
    expect(haarWavelet(0.25)).toBe(1)
    expect(haarWavelet(0.75)).toBe(-1)
    expect(haarWavelet(1.5)).toBe(0)
  })

  it('should compute Haar scaling', () => {
    expect(haarScaling(0.5)).toBe(1)
    expect(haarScaling(1.5)).toBe(0)
  })

  it('should compute Haar transform', () => {
    const signal = [1, 2, 3, 4]
    const coeffs = haarTransform(signal)
    expect(coeffs.length).toBe(4)
  })

  it('should invert Haar transform', () => {
    const signal = [1, 2, 3, 4, 5, 6, 7, 8]
    const coeffs = haarTransform(signal)
    const recovered = inverseHaarTransform(coeffs)
    expect(recovered.every((x, i) => Math.abs(x - signal[i]) < 1e-8)).toBe(true)
  })

  it('should preserve energy (Parseval)', () => {
    expect(waveletParseval([1, 2, 3, 4, 5, 6, 7, 8])).toBe(true)
  })

  it('should compute DCT', () => {
    const signal = [1, 0, 0, 0]
    const coeffs = dct(signal)
    expect(coeffs.length).toBe(4)
  })

  it('should invert DCT', () => {
    expect(dctRoundtrip([1, 2, 3, 4])).toBe(true)
  })

  it('should pass all harmonic analysis theorem tests', () => {
    const results = runHarmonicAnalysisTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
