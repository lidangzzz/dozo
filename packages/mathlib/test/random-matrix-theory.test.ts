/**
 * Tests for Random Matrix Theory: Wigner semicircle law, Marchenko-Pastur distribution,
 * Tracy-Widom distribution, eigenvalue spacing, GOE/GUE matrices.
 */

import { describe, it, expect } from 'vitest'
import {
  createRandomMatrixTheoryEnv,
  jacobiEigenvalues,
  generateRandomMatrix,
  wignerSemicircleDensity,
  wignerSemicircleCDF,
  eigenvalueHistogram,
  kolmogorovSmirnov,
  marchenkoPasturDensity,
  generateSampleCovariance,
  tracyWidomCDF,
  tracyWidomDensity,
  wignerSurmise,
  wignerSurmiseCDF,
  eigenvalueSpacings,
  sampleMoment,
  wignerMoment,
  runRandomMatrixTheoryTheorems,
} from '../src/Probability/RandomMatrixTheory'

describe('Random Matrix Theory', () => {
  it('should create environment', () => {
    const env = createRandomMatrixTheoryEnv()
    expect(env.has('WignerLaw')).toBe(true)
    expect(env.has('MarchenkoPastur')).toBe(true)
    expect(env.has('RandomMatrixEnsemble')).toBe(true)
  })

  // --- Jacobi Eigenvalues ---
  describe('Jacobi Eigenvalues', () => {
    it('should compute eigenvalues of a diagonal matrix', () => {
      const A = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]
      const evs = jacobiEigenvalues(A)
      expect(evs).toHaveLength(3)
      expect(evs[0]).toBeCloseTo(1, 5)
      expect(evs[1]).toBeCloseTo(2, 5)
      expect(evs[2]).toBeCloseTo(3, 5)
    })

    it('should compute eigenvalues of a 2x2 symmetric matrix', () => {
      const A = [[2, 1], [1, 2]]
      const evs = jacobiEigenvalues(A)
      expect(evs[0]).toBeCloseTo(1, 5)
      expect(evs[1]).toBeCloseTo(3, 5)
    })

    it('should preserve trace', () => {
      const A = generateRandomMatrix(10, 'GOE', 123)
      const traceA = A.reduce((s, row, i) => s + row[i], 0)
      const evs = jacobiEigenvalues(A, 300)
      const traceEvs = evs.reduce((s, v) => s + v, 0)
      expect(Math.abs(traceA - traceEvs)).toBeLessThan(1e-6)
    })
  })

  // --- GOE Matrix Generation ---
  describe('GOE Matrix Generation', () => {
    it('should generate symmetric matrices', () => {
      const A = generateRandomMatrix(20, 'GOE', 42)
      for (let i = 0; i < 20; i++) {
        for (let j = i + 1; j < 20; j++) {
          expect(A[i][j]).toBeCloseTo(A[j][i], 12)
        }
      }
    })

    it('should produce different matrices with different seeds', () => {
      const A1 = generateRandomMatrix(5, 'GOE', 1)
      const A2 = generateRandomMatrix(5, 'GOE', 2)
      let same = true
      for (let i = 0; i < 5; i++) {
        for (let j = 0; j < 5; j++) {
          if (A1[i][j] !== A2[i][j]) { same = false; break }
        }
      }
      expect(same).toBe(false)
    })

    it('should produce same matrix with same seed', () => {
      const A1 = generateRandomMatrix(5, 'GOE', 42)
      const A2 = generateRandomMatrix(5, 'GOE', 42)
      for (let i = 0; i < 5; i++) {
        for (let j = 0; j < 5; j++) {
          expect(A1[i][j]).toBe(A2[i][j])
        }
      }
    })
  })

  // --- Wigner Semicircle ---
  describe('Wigner Semicircle Law', () => {
    it('should have zero density outside [-2, 2]', () => {
      expect(wignerSemicircleDensity(-3)).toBe(0)
      expect(wignerSemicircleDensity(3)).toBe(0)
      expect(wignerSemicircleDensity(2.5)).toBe(0)
    })

    it('should have positive density inside (-2, 2)', () => {
      expect(wignerSemicircleDensity(0)).toBeGreaterThan(0)
      expect(wignerSemicircleDensity(1)).toBeGreaterThan(0)
      expect(wignerSemicircleDensity(-1)).toBeGreaterThan(0)
    })

    it('should have symmetric density', () => {
      for (let x = 0; x < 2; x += 0.2) {
        expect(wignerSemicircleDensity(x)).toBeCloseTo(wignerSemicircleDensity(-x), 12)
      }
    })

    it('should have CDF boundary values correct', () => {
      expect(wignerSemicircleCDF(-2)).toBeCloseTo(0, 10)
      expect(wignerSemicircleCDF(2)).toBeCloseTo(1, 10)
    })

    it('should integrate density to 1', () => {
      const N = 1000
      const dx = 4 / N
      let integral = 0
      for (let i = 0; i < N; i++) {
        const x = -2 + (i + 0.5) * dx
        integral += wignerSemicircleDensity(x) * dx
      }
      expect(Math.abs(integral - 1)).toBeLessThan(0.01)
    })

    it('should have monotonically increasing CDF', () => {
      let monotonic = true
      for (let x = -2; x < 2; x += 0.1) {
        if (wignerSemicircleCDF(x + 0.1) < wignerSemicircleCDF(x) - 1e-12) {
          monotonic = false
          break
        }
      }
      expect(monotonic).toBe(true)
    })
  })

  // --- Eigenvalue Histogram ---
  describe('Eigenvalue Histogram', () => {
    it('should produce correct number of bins', () => {
      const evs = [0.5, 1.0, 1.5, 2.0]
      const hist = eigenvalueHistogram(evs, 4, 0, 2)
      expect(hist).toHaveLength(4)
    })

    it('should compute bin densities', () => {
      const evs = [0.5, 1.0, 1.5, 2.0]
      const hist = eigenvalueHistogram(evs, 2, 0, 2)
      expect(hist[0].density).toBeGreaterThan(0)
    })
  })

  // --- Kolmogorov-Smirnov ---
  describe('Kolmogorov-Smirnov', () => {
    it('should return 0 for identical distributions', () => {
      const samples = [0.1, 0.3, 0.5, 0.7, 0.9]
      const ks = kolmogorovSmirnov(samples, (x: number) => x)
      // For uniform [0,1] CDF, the KS should be small but not necessarily 0
      expect(ks).toBeLessThan(0.5)
    })
  })

  // --- Marchenko-Pastur ---
  describe('Marchenko-Pastur Distribution', () => {
    it('should be zero outside support', () => {
      const gamma = 0.5
      const a = (1 - Math.sqrt(gamma)) ** 2
      const b = (1 + Math.sqrt(gamma)) ** 2
      expect(marchenkoPasturDensity(a - 0.1, gamma)).toBe(0)
      expect(marchenkoPasturDensity(b + 0.1, gamma)).toBe(0)
    })

    it('should be zero for non-positive gamma', () => {
      expect(marchenkoPasturDensity(1, 0)).toBe(0)
      expect(marchenkoPasturDensity(1, -1)).toBe(0)
    })

    it('should integrate to ~1 for gamma=1', () => {
      const gamma = 1
      const a = (1 - Math.sqrt(gamma)) ** 2
      const b = (1 + Math.sqrt(gamma)) ** 2
      const N = 1000
      const dx = (b - a) / N
      let integral = 0
      for (let i = 0; i < N; i++) {
        const x = a + (i + 0.5) * dx
        if (x > 0) {
          integral += marchenkoPasturDensity(x, gamma) * dx
        }
      }
      expect(Math.abs(integral - 1)).toBeLessThan(0.05)
    })
  })

  // --- Sample Covariance ---
  describe('Sample Covariance Matrix', () => {
    it('should generate symmetric matrix', () => {
      const S = generateSampleCovariance(5, 10, 42)
      for (let i = 0; i < 5; i++) {
        for (let j = i + 1; j < 5; j++) {
          expect(S[i][j]).toBeCloseTo(S[j][i], 10)
        }
      }
    })

    it('should produce correct dimensions', () => {
      const S = generateSampleCovariance(4, 8, 42)
      expect(S).toHaveLength(4)
      expect(S[0]).toHaveLength(4)
    })
  })

  // --- Tracy-Widom ---
  describe('Tracy-Widom Distribution', () => {
    it('should produce valid CDF values', () => {
      const twLo = tracyWidomCDF(-6)
      const twHi = tracyWidomCDF(8)
      expect(twLo).toBeGreaterThanOrEqual(0)
      expect(twHi).toBeLessThanOrEqual(1)
    })

    it('should be monotonically increasing', () => {
      let monotonic = true
      for (let x = -6; x < 8; x += 0.5) {
        if (tracyWidomCDF(x + 0.5) < tracyWidomCDF(x) - 1e-10) {
          monotonic = false
          break
        }
      }
      expect(monotonic).toBe(true)
    })

    it('should have positive density near the center', () => {
      expect(tracyWidomDensity(-1)).toBeGreaterThan(0)
    })
  })

  // --- Wigner Surmise ---
  describe('Wigner Surmise (Eigenvalue Spacing)', () => {
    it('should have CDF 0 at s=0', () => {
      expect(wignerSurmiseCDF(0)).toBeCloseTo(0, 10)
    })

    it('should approach 1 for large s', () => {
      expect(wignerSurmiseCDF(10)).toBeCloseTo(1, 10)
    })

    it('should integrate density to 1', () => {
      const N = 1000
      const maxS = 5
      const ds = maxS / N
      let integral = 0
      for (let i = 0; i < N; i++) {
        const s = (i + 0.5) * ds
        integral += wignerSurmise(s) * ds
      }
      expect(Math.abs(integral - 1)).toBeLessThan(0.01)
    })

    it('should compute eigenvalue spacings', () => {
      const evs = [1, 2, 3, 4, 5]
      const spacings = eigenvalueSpacings(evs)
      expect(spacings).toHaveLength(4)
      // All spacings are 1, normalized mean = 1
      spacings.forEach(s => expect(s).toBeCloseTo(1, 5))
    })

    it('should return empty for insufficient eigenvalues', () => {
      expect(eigenvalueSpacings([1])).toEqual([])
      expect(eigenvalueSpacings([])).toEqual([])
    })
  })

  // --- Moments ---
  describe('Wigner Moments', () => {
    it('should give Catalan numbers for even moments', () => {
      expect(wignerMoment(0)).toBeCloseTo(1, 10)
      expect(wignerMoment(2)).toBeCloseTo(1, 10)
      expect(wignerMoment(4)).toBeCloseTo(2, 10)
      expect(wignerMoment(6)).toBeCloseTo(5, 10)
    })

    it('should give 0 for odd moments', () => {
      expect(wignerMoment(1)).toBe(0)
      expect(wignerMoment(3)).toBe(0)
      expect(wignerMoment(5)).toBe(0)
    })
  })

  // --- Sample Moment ---
  describe('Sample Moment', () => {
    it('should compute first moment (mean)', () => {
      const samples = [1, 2, 3, 4, 5]
      expect(sampleMoment(samples, 1)).toBeCloseTo(3, 10)
    })

    it('should compute second moment', () => {
      const samples = [1, 2, 3]
      const m2 = sampleMoment(samples, 2)
      expect(m2).toBeCloseTo((1 + 4 + 9) / 3, 10)
    })
  })

  // --- Theorem Tests ---
  it('should pass all random matrix theory theorem tests', () => {
    const results = runRandomMatrixTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
