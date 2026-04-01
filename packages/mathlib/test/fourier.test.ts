/**
 * Tests for Fourier Analysis (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFourierEnv,
  dft,
  idft,
  fft,
  magnitudeSpectrum,
  phaseSpectrum,
  powerSpectrum,
  fourierCoefficients,
  fourierReconstruct,
  parsevalTheorem,
  convolutionTheorem,
  runFourierTheorems
} from '../src/Analysis/Fourier'

describe('Fourier Analysis', () => {
  it('should create environment', () => {
    const env = createFourierEnv()
    expect(env.has('FourierSeries')).toBe(true)
    expect(env.has('DFT')).toBe(true)
  })

  it('should compute DFT', () => {
    const signal = [1, 2, 3, 4]
    const spectrum = dft(signal)
    expect(spectrum.re.length).toBe(4)
    expect(spectrum.im.length).toBe(4)
  })

  it('should invert DFT', () => {
    const signal = [1, 2, 3, 4]
    const spectrum = dft(signal)
    const recovered = idft(spectrum)
    expect(recovered.length).toBe(4)
    // Should recover the original signal approximately
    recovered.forEach((x, i) => {
      expect(x).toBeCloseTo(signal[i], 1)
    })
  })

  it('should compute FFT', () => {
    const signal = [1, 2, 3, 4]
    const spectrum = fft(signal)
    expect(spectrum.re.length).toBe(4)
    expect(spectrum.im.length).toBe(4)
    // FFT should match DFT
    const dftSpectrum = dft(signal)
    spectrum.re.forEach((r, i) => {
      expect(r).toBeCloseTo(dftSpectrum.re[i], 5)
    })
  })

  it('should compute magnitude spectrum', () => {
    const signal = [1, 0, -1, 0]
    const spectrum = dft(signal)
    const mag = magnitudeSpectrum(spectrum)
    expect(mag.every(m => m >= 0)).toBe(true)
  })

  it('should compute phase spectrum', () => {
    const signal = [1, 0, -1, 0]
    const spectrum = dft(signal)
    const phase = phaseSpectrum(spectrum)
    expect(phase.every(p => !isNaN(p))).toBe(true)
  })

  it('should compute power spectrum', () => {
    const signal = [1, 2, 3, 4]
    const spectrum = dft(signal)
    const power = powerSpectrum(spectrum)
    expect(power.every(p => p >= 0)).toBe(true)
  })

  it('should compute Fourier coefficients', () => {
    const f = (t: number) => Math.sin(t)
    const coeffs = fourierCoefficients(f, 4, 1000)
    expect(coeffs.a.length).toBe(5) // DC + 4 harmonics
    expect(coeffs.b.length).toBe(5)
    // DC component should be close to 0 for sin(t)
    expect(coeffs.a[0]).toBeCloseTo(0, 1)
  })

  it('should reconstruct from Fourier coefficients', () => {
    const f = (t: number) => Math.sin(t)
    const coeffs = fourierCoefficients(f, 4, 1000)
    const reconstructed = fourierReconstruct(coeffs, Math.PI / 2)
    // sin(pi/2) = 1
    expect(reconstructed).toBeCloseTo(1, 0)
  })

  it('should satisfy Parseval theorem', () => {
    const signal = [1, 2, 3, 4]
    expect(parsevalTheorem(signal)).toBe(true)
  })

  it('should satisfy convolution theorem', () => {
    const x = [1, 2, 3, 4]
    const y = [0, 1, 0, 0]
    expect(convolutionTheorem(x, y)).toBe(true)
  })

  it('should pass all Fourier theorem tests', () => {
    const results = runFourierTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
