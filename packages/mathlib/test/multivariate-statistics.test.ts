/**
 * Tests for Multivariate Statistics
 */

import { describe, it, expect } from 'vitest'
import {
  createMultivariateStatsEnv,
  mean,
  variance,
  stdDev,
  covariance,
  correlation,
  transpose,
  matMul,
  dot,
  norm,
  normalize,
  scale,
  add,
  sub,
  outer,
  covarianceMatrix,
  correlationMatrix,
  pca,
  MultivariateNormal,
  mvNormalLogLikelihood,
  mahalanobisDistance,
  sampleMVNormal,
  projectPCA,
  runMultivariateStatsTheorems
} from '../src/LinearAlgebra/MultivariateStatistics.js'

describe('Multivariate Statistics', () => {
  describe('Environment', () => {
    it('should create environment', () => {
      const env = createMultivariateStatsEnv()
      expect(env.has('MultivariateDistribution')).toBe(true)
      expect(env.has('PrincipalComponents')).toBe(true)
    })
  })

  describe('Basic Statistics', () => {
    it('computes mean', () => {
      expect(mean([1, 2, 3, 4, 5])).toBe(3)
    })

    it('computes variance', () => {
      expect(variance([1, 2, 3, 4, 5])).toBeCloseTo(2.5, 10)
    })

    it('computes standard deviation', () => {
      expect(stdDev([1, 2, 3, 4, 5])).toBeCloseTo(Math.sqrt(2.5), 10)
    })

    it('computes covariance', () => {
      const x = [1, 2, 3, 4, 5]
      const y = [2, 4, 6, 8, 10]
      // Sample covariance of perfectly correlated data
      expect(covariance(x, y)).toBeCloseTo(5, 10)  // sample cov with n-1
    })

    it('computes correlation', () => {
      const x = [1, 2, 3, 4, 5]
      const y = [2, 4, 6, 8, 10]
      expect(correlation(x, y)).toBeCloseTo(1, 10)
    })
  })

  describe('Matrix Operations', () => {
    it('computes transpose', () => {
      const A = [[1, 2], [3, 4]]
      const At = transpose(A)
      expect(At[0][0]).toBe(1)
      expect(At[0][1]).toBe(3)
      expect(At[1][0]).toBe(2)
      expect(At[1][1]).toBe(4)
    })

    it('computes matrix multiplication', () => {
      const A = [[1, 2], [3, 4]]
      const B = [[2, 0], [0, 2]]
      const AB = matMul(A, B)
      expect(AB[0][0]).toBe(2)
      expect(AB[1][1]).toBe(8)
    })

    it('computes dot product', () => {
      expect(dot([3, 4], [1, 0])).toBe(3)
    })

    it('computes norm', () => {
      expect(norm([3, 4])).toBe(5)
    })

    it('normalizes vector', () => {
      expect(normalize([3, 4])).toEqual([0.6, 0.8])
    })

    it('scales vector', () => {
      expect(scale(2, [3, 4])).toEqual([6, 8])
    })

    it('subtracts vectors', () => {
      expect(sub([5, 7], [2, 3])).toEqual([3, 4])
    })

    it('computes outer product', () => {
      // outer([a,b], [c,d]) = [[a*c, a*d], [b*c, b*d]]
      expect(outer([1, 2], [3, 4])).toEqual([
        [3, 4],
        [6, 8]
      ])
    })
  })

  describe('Covariance Matrix', () => {
    it('computes covariance matrix', () => {
      const data = [[1, 2], [2, 4], [3, 6], [4, 8]]
      const cov = covarianceMatrix(data)
      expect(cov[0][1]).toBeCloseTo(cov[1][0], 0.001)
    })
  })

  describe('PCA', () => {
    it('computes PCA', () => {
      const data = [[1, 2], [2, 4], [3, 6], [4, 8]]
      const result = pca(data, 2)

      expect(result.eigenvalues.length).toBe(2)
      expect(result.components.length).toBe(2)
      expect(result.transformed.length).toBe(4)
    })
  })

  describe('Correlation Matrix', () => {
    it('computes correlation matrix', () => {
      const data = [[1, 2], [2, 4], [3, 6], [4, 8]]
      const corr = correlationMatrix(data)
      expect(corr[0][0]).toBeCloseTo(1, 0.001)
    })
  })

  describe('Multivariate Normal', () => {
    it('computes log likelihood', () => {
      const dist: MultivariateNormal = {
        mean: [0, 0],
        cov: [[1, 0.5], [0.5, 1]]
      }
      const ll = mvNormalLogLikelihood([0, 0], dist)
      expect(isFinite(ll)).toBe(true)
      // Log likelihood can be negative (log of probability < 1)
      // For a 2D normal at the mean, ll ≈ -0.5 * d * ln(2π) - 0.5 * ln(|Σ|)
    })
  })

  describe('Mahalanobis Distance', () => {
    it('computes mahalanobis distance', () => {
      const dist: MultivariateNormal = {
        mean: [0, 0],
        cov: [[1, 0.5], [0.5, 1]]
      }
      const md = mahalanobisDistance([1, 1], dist)
      expect(isFinite(md)).toBe(true)
      expect(md).toBeGreaterThan(0)
    })
  })

  describe('Sampling', () => {
    it('samples from multivariate normal', () => {
      const dist: MultivariateNormal = {
        mean: [0, 0],
        cov: [[1, 0.5], [0.5, 1]]
      }
      const samples = sampleMVNormal(dist, 100)
      expect(samples.length).toBe(100)
      expect(samples[0].length).toBe(2)
    })
  })

  describe('Theorems', () => {
    it('should pass all multivariate statistics theorem tests', () => {
      const results = runMultivariateStatsTheorems()
      expect(results.length).toBeGreaterThanOrEqual(20)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name} should hold`).toBe(true)
      }
    })
  })
})
