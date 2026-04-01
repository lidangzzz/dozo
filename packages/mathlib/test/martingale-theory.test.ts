/**
 * Tests for Martingale Theory module (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMartingaleTheoryEnv,
  isMartingale,
  isSubmartingale,
  isSupermartingale,
  optionalStopping,
  doobMaximalInequality,
  doobLpInequality,
  checkConvergence,
  generateRandomWalk,
  azumaHoeffdingBound,
  doobDecomposition,
  runMartingaleTheoryTheorems,
} from '../src/Analysis/MartingaleTheory'

describe('MartingaleTheory', () => {
  it('should create environment with all axioms', () => {
    const env = createMartingaleTheoryEnv()
    expect(env.has('Martingale')).toBe(true)
    expect(env.has('OptionalStopping')).toBe(true)
    expect(env.has('DoobInequality')).toBe(true)
    expect(env.has('MartingaleConvergence')).toBe(true)
  })

  // --- Martingale Types ---

  describe('isMartingale', () => {
    it('should identify constant process as martingale', () => {
      expect(isMartingale([5, 5, 5, 5, 5])).toBe(true)
    })

    it('should identify symmetric random walk as martingale', () => {
      // Symmetric: increments alternate +1, -1
      const rw = [0, 1, 0, 1, 0, 1, 0]
      expect(isMartingale(rw)).toBe(true)
    })
  })

  describe('isSubmartingale', () => {
    it('should identify increasing process as submartingale', () => {
      const inc = [1, 2, 3, 4, 5]
      expect(isSubmartingale(inc)).toBe(true)
    })

    it('should identify constant as submartingale', () => {
      expect(isSubmartingale([3, 3, 3])).toBe(true)
    })
  })

  describe('isSupermartingale', () => {
    it('should identify decreasing process as supermartingale', () => {
      const dec = [5, 4, 3, 2, 1]
      expect(isSupermartingale(dec)).toBe(true)
    })

    it('should identify constant as supermartingale', () => {
      expect(isSupermartingale([3, 3, 3])).toBe(true)
    })
  })

  // --- Optional Stopping ---

  describe('optionalStopping', () => {
    it('should return final value when never stopping', () => {
      const process = [0, 1, -1, 2, -2, 0]
      const stopped = optionalStopping(process, () => false)
      expect(stopped).toBe(0)
    })

    it('should return initial value when stopping at 0', () => {
      const process = [0, 1, -1, 2]
      const stopped = optionalStopping(process, (t) => t === 0)
      expect(stopped).toBe(0)
    })

    it('should stop at threshold', () => {
      const process = [0, 1, 2, 3, 4, 5]
      const stopped = optionalStopping(process, (_, v) => v >= 3)
      expect(stopped).toBe(3)
    })
  })

  // --- Doob's Inequality ---

  describe('doobMaximalInequality', () => {
    it('should compute valid bound', () => {
      const process = [0, 1, 2, 3, 4]
      const result = doobMaximalInequality(process, 3)
      expect(result.bound).toBeGreaterThanOrEqual(0)
      expect(result.bound).toBeLessThanOrEqual(1)
      expect(result.actual).toBe(true) // max is 4 >= 3
    })

    it('should detect when threshold not exceeded', () => {
      const process = [0, 1, 2, 3, 4]
      const result = doobMaximalInequality(process, 10)
      expect(result.actual).toBe(false)
    })
  })

  describe('doobLpInequality', () => {
    it('should have valid bound for p=2', () => {
      const paths: number[][] = []
      for (let s = 1; s <= 20; s++) {
        paths.push(generateRandomWalk(20, s))
      }
      const { ratio, bound } = doobLpInequality(paths, 2)
      expect(bound).toBeCloseTo(4, 10) // (2/1)^2 = 4
    })
  })

  // --- Convergence ---

  describe('checkConvergence', () => {
    it('should detect convergent sequence', () => {
      const convergent = Array.from({ length: 100 }, (_, i) => 1 / (i + 1))
      expect(checkConvergence(convergent, 0.001)).toBe(true)
    })

    it('should reject non-convergent sequence', () => {
      const nonConvergent = Array.from({ length: 100 }, (_, i) => Math.sin(i))
      expect(checkConvergence(nonConvergent, 0.001)).toBe(false)
    })
  })

  // --- Random Walk ---

  describe('generateRandomWalk', () => {
    it('should start at 0', () => {
      const rw = generateRandomWalk(10, 42)
      expect(rw[0]).toBe(0)
    })

    it('should have correct length', () => {
      const rw = generateRandomWalk(10, 42)
      expect(rw.length).toBe(11) // n+1 values
    })
  })

  // --- Azuma-Hoeffding ---

  describe('azumaHoeffdingBound', () => {
    it('should return valid probability', () => {
      const bound = azumaHoeffdingBound(10, Array(10).fill(1), 5)
      expect(bound).toBeGreaterThanOrEqual(0)
      expect(bound).toBeLessThanOrEqual(1)
    })

    it('should decrease with larger t', () => {
      const c = Array(10).fill(1)
      const bound1 = azumaHoeffdingBound(10, c, 3)
      const bound2 = azumaHoeffdingBound(10, c, 6)
      expect(bound2).toBeLessThan(bound1)
    })
  })

  // --- Doob Decomposition ---

  describe('doobDecomposition', () => {
    it('should sum to original', () => {
      const process = [0, 1, 3, 2, 4]
      const { martingale, predictable } = doobDecomposition(process)
      for (let i = 0; i < process.length; i++) {
        expect(martingale[i] + predictable[i]).toBeCloseTo(process[i], 10)
      }
    })
  })

  // --- Theorems ---

  it('should pass all martingale theory theorem tests', () => {
    const results = runMartingaleTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
