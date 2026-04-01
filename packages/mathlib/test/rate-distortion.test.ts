/**
 * Tests for Rate-Distortion Theory (Information Theory)
 */

import { describe, it, expect } from 'vitest'
import {
  createRateDistortionEnv,
  hammingDistortion,
  squaredErrorDistortion,
  absoluteErrorDistortion,
  averageDistortion,
  entropy,
  crossEntropy,
  klDivergence,
  mutualInformation,
  binaryRateDistortion,
  uniformRateDistortion,
  blahutArimoto,
  rateDistortionCurve,
  sourceCodingTheorem,
  rateDistortionConvexity,
  shannonLowerBound,
  runRateDistortionTheorems
} from '../src/Information/RateDistortion'

describe('Rate-Distortion Theory', () => {
  it('should create environment', () => {
    const env = createRateDistortionEnv()
    expect(env.has('Source')).toBe(true)
    expect(env.has('DistortionMeasure')).toBe(true)
    expect(env.has('RateDistortion')).toBe(true)
  })

  // --- Distortion Measures ---
  describe('Distortion Measures', () => {
    it('should compute Hamming distortion', () => {
      expect(hammingDistortion(1, 1)).toBe(0)
      expect(hammingDistortion(1, 0)).toBe(1)
      expect(hammingDistortion(0, 1)).toBe(1)
    })

    it('should compute squared error distortion', () => {
      expect(squaredErrorDistortion(3, 5)).toBe(4)
      expect(squaredErrorDistortion(0, 0)).toBe(0)
    })

    it('should compute absolute error distortion', () => {
      expect(absoluteErrorDistortion(3, 5)).toBe(2)
      expect(absoluteErrorDistortion(5, 3)).toBe(2)
    })

    it('should compute average distortion', () => {
      const pairs: [number, number][] = [[1, 1], [2, 2], [3, 4]]
      expect(Math.abs(averageDistortion(pairs, hammingDistortion) - 1 / 3)).toBeLessThan(1e-10)
      expect(Math.abs(averageDistortion(pairs, squaredErrorDistortion) - 1 / 3)).toBeLessThan(1e-10)
    })
  })

  // --- Entropy and Information ---
  describe('Entropy and Information', () => {
    it('should compute entropy of uniform distribution', () => {
      expect(Math.abs(entropy([0.25, 0.25, 0.25, 0.25]) - 2)).toBeLessThan(1e-10)
    })

    it('should compute entropy of fair coin', () => {
      expect(Math.abs(entropy([0.5, 0.5]) - 1)).toBeLessThan(1e-10)
    })

    it('should compute entropy of degenerate distribution', () => {
      expect(Math.abs(entropy([1, 0]))).toBeLessThan(1e-10)
    })

    it('should compute KL divergence as non-negative', () => {
      const p = [0.3, 0.7]
      const q = [0.4, 0.6]
      expect(klDivergence(p, q)).toBeGreaterThanOrEqual(-1e-10)
    })

    it('should have zero KL divergence for identical distributions', () => {
      const p = [0.3, 0.7]
      expect(Math.abs(klDivergence(p, p))).toBeLessThan(1e-10)
    })

    it('should compute mutual information for independent variables', () => {
      const joint = [[0.25, 0.25], [0.25, 0.25]]
      expect(Math.abs(mutualInformation(joint))).toBeLessThan(1e-10)
    })

    it('should compute positive mutual information for dependent variables', () => {
      const joint = [[0.5, 0], [0, 0.5]]
      expect(mutualInformation(joint)).toBeGreaterThan(0)
    })
  })

  // --- Rate-Distortion Function ---
  describe('Rate-Distortion Function', () => {
    it('should give H(X) at D=0 for binary source', () => {
      const R = binaryRateDistortion(0.5, 0)
      expect(Math.abs(R - 1)).toBeLessThan(1e-10)
    })

    it('should give 0 at D >= min(p, 1-p)', () => {
      const R = binaryRateDistortion(0.5, 0.5)
      expect(Math.abs(R)).toBeLessThan(1e-10)
    })

    it('should be non-negative', () => {
      const R = binaryRateDistortion(0.5, 0.1)
      expect(R).toBeGreaterThanOrEqual(-1e-10)
    })

    it('should compute uniform source rate-distortion', () => {
      const R0 = uniformRateDistortion(4, 0)
      expect(Math.abs(R0 - 2)).toBeLessThan(1e-10)
    })
  })

  // --- Blahut-Arimoto ---
  describe('Blahut-Arimoto Algorithm', () => {
    it('should converge for binary source', () => {
      const sourceDist = [0.5, 0.5]
      const distortionMatrix = [[0, 1], [1, 0]]
      const result = blahutArimoto(sourceDist, distortionMatrix, 2.0)
      expect(result.rate).toBeGreaterThanOrEqual(0)
      expect(result.distortion).toBeGreaterThanOrEqual(0)
      expect(result.distortion).toBeLessThanOrEqual(1)
    })

    it('should show higher beta gives lower distortion', () => {
      const sourceDist = [0.5, 0.5]
      const distortionMatrix = [[0, 1], [1, 0]]
      const low = blahutArimoto(sourceDist, distortionMatrix, 0.5)
      const high = blahutArimoto(sourceDist, distortionMatrix, 5.0)
      expect(high.distortion).toBeLessThan(low.distortion)
    })

    it('should compute rate-distortion curve', () => {
      const sourceDist = [0.5, 0.5]
      const distortionMatrix = [[0, 1], [1, 0]]
      const betas = [0.1, 0.5, 1, 2, 5, 10]
      const curve = rateDistortionCurve(sourceDist, distortionMatrix, betas)
      expect(curve.length).toBe(6)
      curve.forEach(point => {
        expect(point.rate).toBeGreaterThanOrEqual(-1e-6)
        expect(point.distortion).toBeGreaterThanOrEqual(-1e-6)
      })
    })
  })

  // --- Source Coding Theorem ---
  describe('Source Coding Theorem', () => {
    it('should verify source coding theorem', () => {
      expect(sourceCodingTheorem([0.5, 0.5])).toBe(true)
      expect(sourceCodingTheorem([0.25, 0.25, 0.25, 0.25])).toBe(true)
    })

    it('should verify rate-distortion convexity', () => {
      const sourceDist = [0.5, 0.5]
      const distortionMatrix = [[0, 1], [1, 0]]
      const betas = [0.1, 0.5, 1, 2, 5, 10]
      expect(rateDistortionConvexity(sourceDist, distortionMatrix, betas)).toBe(true)
    })
  })

  // --- Shannon Lower Bound ---
  describe('Shannon Lower Bound', () => {
    it('should give source entropy at D=0', () => {
      expect(Math.abs(shannonLowerBound(1, 0) - 1)).toBeLessThan(1e-10)
    })

    it('should be non-negative', () => {
      expect(shannonLowerBound(1, 0.1)).toBeGreaterThanOrEqual(0)
    })
  })

  it('should pass all rate-distortion theorem tests', () => {
    const results = runRateDistortionTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
