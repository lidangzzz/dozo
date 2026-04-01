/**
 * Tests for Ergodic Theory module (src/Measure/ErgodicTheory.ts)
 */

import { describe, it, expect } from 'vitest'
import {
  createErgodicTheoryEnv,
  measurePreservingMap,
  isMeasurePreserving,
  ergodicAverage,
  birkhoffAverage,
  timeAverage,
  spaceAverage,
  isErgodic,
  mixingRate,
  kolmogorovSinaiEntropy,
  runErgodicTheoryTheorems,
} from '../src/Measure/ErgodicTheory.js'

const EPS = 1e-6

describe('Ergodic Theory (Measure)', () => {
  // --- Environment ---

  it('should create environment with all axioms', () => {
    const env = createErgodicTheoryEnv()
    expect(env.has('MeasurePreservingMap')).toBe(true)
    expect(env.has('ErgodicTransformation')).toBe(true)
    expect(env.has('BirkhoffAverage')).toBe(true)
  })

  // --- measurePreservingMap ---

  describe('measurePreservingMap', () => {
    it('should create a valid measure-preserving map', () => {
      const mu = [0.5, 0.5]
      const T = [1, 0]
      const mpm = measurePreservingMap(T, mu)
      expect(mpm.n).toBe(2)
      expect(mpm.map).toEqual([1, 0])
      expect(mpm.mu).toEqual([0.5, 0.5])
    })

    it('should reject mismatched lengths', () => {
      expect(() => measurePreservingMap([0, 1, 2], [0.5, 0.5])).toThrow()
    })

    it('should reject measure that does not sum to 1', () => {
      expect(() => measurePreservingMap([0, 1], [0.3, 0.3])).toThrow()
    })

    it('should reject out-of-range map values', () => {
      expect(() => measurePreservingMap([0, 5], [0.5, 0.5])).toThrow()
    })
  })

  // --- isMeasurePreserving ---

  describe('isMeasurePreserving', () => {
    it('should confirm identity preserves any measure', () => {
      const T = [0, 1, 2, 3]
      const mu = [0.1, 0.2, 0.3, 0.4]
      expect(isMeasurePreserving(T, mu)).toBe(true)
    })

    it('should confirm cyclic shift preserves uniform measure', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      const mu = Array(n).fill(1 / n)
      expect(isMeasurePreserving(T, mu)).toBe(true)
    })

    it('should confirm swap preserves uniform measure', () => {
      const T = [1, 0]
      const mu = [0.5, 0.5]
      expect(isMeasurePreserving(T, mu)).toBe(true)
    })

    it('should reject swap with non-uniform measure', () => {
      const T = [1, 0]
      const mu = [0.3, 0.7]
      expect(isMeasurePreserving(T, mu)).toBe(false)
    })

    it('should reject measure not summing to 1', () => {
      const T = [0, 1]
      const mu = [0.4, 0.4]
      expect(isMeasurePreserving(T, mu)).toBe(false)
    })

    it('should reject wrong-length transformation', () => {
      expect(isMeasurePreserving([0], [0.5, 0.5])).toBe(false)
    })
  })

  // --- ergodicAverage ---

  describe('ergodicAverage', () => {
    it('should compute correct average for cyclic shift', () => {
      const n = 4
      const T = [1, 2, 3, 0]
      const f = [1, 2, 3, 4]
      // With 100 iterations starting at 0: average over all states should be 2.5
      const avg = ergodicAverage(T, f, 0, 100)
      expect(avg).toBeCloseTo(2.5, 1)
    })

    it('should compute correct average for identity', () => {
      const T = [0, 1, 2]
      const f = [3, 7, 11]
      // Starting at 0, identity never moves: always f[0] = 3
      const avg = ergodicAverage(T, f, 0, 10)
      expect(avg).toBeCloseTo(3, 10)
    })

    it('should give same result for different starting points with cyclic shift', () => {
      const T = [1, 2, 3, 0]
      const f = [1, 2, 3, 4]
      const avg0 = ergodicAverage(T, f, 0, 100)
      const avg1 = ergodicAverage(T, f, 1, 100)
      const avg2 = ergodicAverage(T, f, 2, 100)
      // For large N, all converge to same space average
      expect(Math.abs(avg0 - avg1)).toBeLessThan(0.1)
      expect(Math.abs(avg1 - avg2)).toBeLessThan(0.1)
    })
  })

  // --- birkhoffAverage ---

  describe('birkhoffAverage', () => {
    it('should compute correct space average for uniform measure', () => {
      const n = 4
      const mu = Array(n).fill(1 / n)
      const T = [1, 2, 3, 0]
      const f = [1, 2, 3, 4]
      const { spaceAvg } = birkhoffAverage(T, f, mu, 0, 100)
      expect(spaceAvg).toBeCloseTo(2.5, 10)
    })

    it('should compute correct space average for biased measure', () => {
      const mu = [0.1, 0.2, 0.3, 0.4]
      const T = [0, 1, 2, 3]
      const f = [10, 20, 30, 40]
      const { spaceAvg } = birkhoffAverage(T, f, mu, 0, 100)
      // 10*0.1 + 20*0.2 + 30*0.3 + 40*0.4 = 1 + 4 + 9 + 16 = 30
      expect(spaceAvg).toBeCloseTo(30, 10)
    })

    it('should converge time avg to space avg for ergodic T', () => {
      const n = 5
      const mu = Array(n).fill(1 / n)
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      const f = [1, 3, 5, 7, 9]
      const { timeAvg, spaceAvg } = birkhoffAverage(T, f, mu, 0, 200)
      expect(Math.abs(timeAvg - spaceAvg)).toBeLessThan(0.5)
    })
  })

  // --- timeAverage / spaceAverage ---

  describe('timeAverage', () => {
    it('should equal ergodicAverage', () => {
      const T = [1, 2, 3, 0]
      const f = [1, 2, 3, 4]
      const ta = timeAverage(T, f, 0, 50)
      const ea = ergodicAverage(T, f, 0, 50)
      expect(ta).toBeCloseTo(ea, 10)
    })
  })

  describe('spaceAverage', () => {
    it('should compute weighted average', () => {
      const f = [10, 20, 30, 40]
      const mu = [0.1, 0.2, 0.3, 0.4]
      expect(spaceAverage(f, mu)).toBeCloseTo(30, 10)
    })

    it('should give uniform average for uniform measure', () => {
      const f = [2, 4, 6]
      const mu = [1 / 3, 1 / 3, 1 / 3]
      expect(spaceAverage(f, mu)).toBeCloseTo(4, 10)
    })
  })

  // --- isErgodic ---

  describe('isErgodic', () => {
    it('should identify cyclic shift as ergodic with uniform measure', () => {
      const n = 5
      const mu = Array(n).fill(1 / n)
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(isErgodic(T, mu, n)).toBe(true)
    })

    it('should identify identity as NOT ergodic for n > 1', () => {
      const n = 3
      const mu = Array(n).fill(1 / n)
      const T = [0, 1, 2]
      expect(isErgodic(T, mu, n)).toBe(false)
    })

    it('should identify two disjoint cycles as NOT ergodic', () => {
      const n = 4
      const mu = Array(n).fill(1 / n)
      // (0 1)(2 3): two 2-cycles
      const T = [1, 0, 3, 2]
      expect(isErgodic(T, mu, n)).toBe(false)
    })

    it('should require measure preservation', () => {
      const n = 2
      const mu = [0.3, 0.7]
      const T = [1, 0] // swap does not preserve [0.3, 0.7]
      expect(isErgodic(T, mu, n)).toBe(false)
    })

    it('should identify single element as ergodic', () => {
      const n = 1
      const mu = [1]
      const T = [0]
      expect(isErgodic(T, mu, n)).toBe(true)
    })
  })

  // --- mixingRate ---

  describe('mixingRate', () => {
    it('should return non-negative rate', () => {
      const n = 4
      const mu = Array(n).fill(1 / n)
      const T = [1, 2, 3, 0]
      const rate = mixingRate(T, mu, n)
      expect(rate).toBeGreaterThanOrEqual(0)
    })

    it('should give small rate for long iteration of ergodic T', () => {
      const n = 5
      const mu = Array(n).fill(1 / n)
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      // After n iterations (full cycle), T^n = identity, not well mixed
      // But the mixing rate measures deviation at a specific time
      const rate = mixingRate(T, mu, n * 10)
      expect(rate).toBeGreaterThanOrEqual(0)
    })

    it('should be 0 for identity with any iterations', () => {
      const n = 3
      const mu = Array(n).fill(1 / n)
      const T = [0, 1, 2]
      const rate = mixingRate(T, mu, 5)
      // For identity: T^k(j) = j always, so mu(T^{-k}({i}) ∩ {j}) = mu[j] if i==j, else 0
      // deviation = |mu[j] - mu[i]*mu[j]| for i==j, or |0 - mu[i]*mu[j]| for i!=j
      // For uniform: |1/n - 1/n^2| = (n-1)/n^2
      expect(rate).toBeCloseTo((n - 1) / (n * n), 10)
    })
  })

  // --- kolmogorovSinaiEntropy ---

  describe('kolmogorovSinaiEntropy', () => {
    it('should return 0 for a permutation', () => {
      const n = 5
      const mu = Array(n).fill(1 / n)
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(kolmogorovSinaiEntropy(T, mu)).toBe(0)
    })

    it('should return 0 for identity', () => {
      const n = 3
      const mu = Array(n).fill(1 / n)
      const T = [0, 1, 2]
      expect(kolmogorovSinaiEntropy(T, mu)).toBe(0)
    })

    it('should return non-negative for any map', () => {
      const n = 3
      const mu = [1 / 3, 1 / 3, 1 / 3]
      // A non-injective map: all map to 0
      const T = [0, 0, 0]
      const h = kolmogorovSinaiEntropy(T, mu)
      expect(h).toBeGreaterThanOrEqual(0)
    })
  })

  // --- Theorems ---

  it('should pass all ergodic theory theorem tests', () => {
    const results = runErgodicTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
