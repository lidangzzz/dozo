/**
 * Tests for Ergodic Theory module (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createErgodicTheoryEnv,
  isMeasurePreservingUniform,
  isMeasurePreserving,
  isErgodic,
  cycleDecomposition,
  birkhoffAverage,
  verifyBirkhoff,
  mixingRate,
  isMixing,
  recurrenceTime,
  verifyPoincareRecurrence,
  recurrenceHistogram,
  kolmogorovSinaiEntropy,
  shannonEntropy,
  runErgodicTheoryTheorems,
} from '../src/Analysis/ErgodicTheory'

describe('ErgodicTheory', () => {
  it('should create environment with all axioms', () => {
    const env = createErgodicTheoryEnv()
    expect(env.has('ErgodicSystem')).toBe(true)
    expect(env.has('BirkhoffTheorem')).toBe(true)
    expect(env.has('PoincareRecurrence')).toBe(true)
  })

  // --- Measure-Preserving ---

  describe('isMeasurePreservingUniform', () => {
    it('should identify identity as measure-preserving', () => {
      const n = 5
      const id = Array.from({ length: n }, (_, i) => i)
      expect(isMeasurePreservingUniform(id, n)).toBe(true)
    })

    it('should identify cyclic shift as measure-preserving', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(isMeasurePreservingUniform(T, n)).toBe(true)
    })

    it('should reject non-permutations', () => {
      const T = [0, 0, 0, 0, 0]
      expect(isMeasurePreservingUniform(T, 5)).toBe(false)
    })
  })

  describe('isMeasurePreserving', () => {
    it('should work with uniform measure', () => {
      const T = [1, 0] // swap
      const mu = [0.5, 0.5]
      expect(isMeasurePreserving(T, mu)).toBe(true)
    })

    it('should reject non-uniform measure with swap', () => {
      const T = [1, 0] // swap
      const mu = [0.3, 0.7]
      expect(isMeasurePreserving(T, mu)).toBe(false)
    })
  })

  // --- Ergodicity ---

  describe('isErgodic', () => {
    it('should identify cyclic shift as ergodic', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(isErgodic(T, n)).toBe(true)
    })

    it('should identify identity as NOT ergodic for n>1', () => {
      const n = 5
      const id = Array.from({ length: n }, (_, i) => i)
      expect(isErgodic(id, n)).toBe(false)
    })
  })

  // --- Cycle Decomposition ---

  describe('cycleDecomposition', () => {
    it('should find single cycle for cyclic shift', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      const cycles = cycleDecomposition(T)
      expect(cycles.length).toBe(1)
      expect(cycles[0].length).toBe(5)
    })

    it('should find two 1-cycles for identity', () => {
      const n = 3
      const id = Array.from({ length: n }, (_, i) => i)
      const cycles = cycleDecomposition(id)
      expect(cycles.length).toBe(3)
    })

    it('should find swap as one 2-cycle', () => {
      const T = [1, 0]
      const cycles = cycleDecomposition(T)
      expect(cycles.length).toBe(1)
      expect(cycles[0].length).toBe(2)
    })
  })

  // --- Birkhoff ---

  describe('birkhoffAverage', () => {
    it('should compute correct space average', () => {
      const n = 4
      const T = [1, 2, 3, 0] // cyclic shift
      const f = [1, 2, 3, 4]
      const { spaceAvg } = birkhoffAverage(T, f, 0, 100)
      expect(spaceAvg).toBeCloseTo(2.5, 10)
    })

    it('should converge for ergodic transformation', () => {
      const n = 4
      const T = [1, 2, 3, 0]
      const f = [1, 2, 3, 4]
      const { timeAvg, spaceAvg } = birkhoffAverage(T, f, 0, 100)
      expect(Math.abs(timeAvg - spaceAvg)).toBeLessThan(0.1)
    })
  })

  describe('verifyBirkhoff', () => {
    it('should verify for ergodic system', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      const f = [1, 3, 5, 7, 9]
      expect(verifyBirkhoff(T, f, 100)).toBe(true)
    })
  })

  // --- Mixing ---

  describe('mixingRate', () => {
    it('should compute mixing rate', () => {
      const n = 4
      const T = [1, 2, 3, 0]
      const rate = mixingRate(T, n)
      expect(rate).toBeGreaterThanOrEqual(0)
    })
  })

  describe('isMixing', () => {
    it('should identify cyclic as mixing (ergodic)', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(isMixing(T, n)).toBe(true)
    })
  })

  // --- Poincare Recurrence ---

  describe('recurrenceTime', () => {
    it('should compute recurrence time for single point', () => {
      const n = 4
      const T = [1, 2, 3, 0]
      const rt = recurrenceTime(T, 0, [0], 10)
      expect(rt).toBe(4) // full cycle
    })

    it('should compute recurrence time for larger set', () => {
      const n = 4
      const T = [1, 2, 3, 0]
      const rt = recurrenceTime(T, 0, [0, 2], 10)
      expect(rt).toBe(2) // T^2(0) = 2
    })
  })

  describe('verifyPoincareRecurrence', () => {
    it('should verify for cyclic shift', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(verifyPoincareRecurrence(T, [0, 1, 2])).toBe(true)
    })
  })

  describe('recurrenceHistogram', () => {
    it('should compute recurrence histogram', () => {
      const n = 4
      const T = [1, 2, 3, 0]
      const hist = recurrenceHistogram(T, n)
      expect(hist.size).toBeGreaterThan(0)
    })
  })

  // --- Entropy ---

  describe('kolmogorovSinaiEntropy', () => {
    it('should return 0 for finite permutation', () => {
      const n = 5
      const T = Array.from({ length: n }, (_, i) => (i + 1) % n)
      expect(kolmogorovSinaiEntropy(T, n)).toBe(0)
    })
  })

  describe('shannonEntropy', () => {
    it('should compute entropy for uniform distribution', () => {
      const uniform = [0.25, 0.25, 0.25, 0.25]
      expect(shannonEntropy(uniform)).toBeCloseTo(2, 10)
    })

    it('should compute entropy for biased distribution', () => {
      const biased = [0.5, 0.5]
      expect(shannonEntropy(biased)).toBeCloseTo(1, 10)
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
