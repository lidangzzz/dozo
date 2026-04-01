/**
 * Tests for Cluster Algebras (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createClusterAlgebrasEnv,
  createSeed,
  mutateSeed,
  generateClusterVariables,
  isLaurentPolynomial,
  isSkewSymmetric,
  isSkewSymmetrizable,
  quiverMutation,
  mutateYPattern,
  checkPeriodicity,
  mutationInvolution,
  runClusterAlgebrasTheorems
} from '../src/Algebra/ClusterAlgebras'

describe('Cluster Algebras', () => {
  it('should create environment', () => {
    const env = createClusterAlgebrasEnv()
    expect(env.has('SeedMutation')).toBe(true)
    expect(env.has('ExchangeMatrix')).toBe(true)
    expect(env.has('ClusterVariable')).toBe(true)
  })

  describe('Seed Mutation', () => {
    it('should create a seed', () => {
      const seed = createSeed([1, 2], [[0, 1], [-1, 0]])
      expect(seed.cluster.length).toBe(2)
      expect(seed.B.length).toBe(2)
    })

    it('should mutate seed at index 0', () => {
      const seed = createSeed([1, 1], [[0, 1], [-1, 0]])
      const mutated = mutateSeed(seed, 0)
      expect(mutated.cluster[0]).not.toBe(seed.cluster[0])
      expect(mutated.B[0][1]).toBe(-1) // Sign flips
    })

    it('should satisfy involution property', () => {
      const seed = createSeed([1, 2, 3], [[0, 2, -1], [-2, 0, 3], [1, -3, 0]])
      expect(mutationInvolution(seed, 0)).toBe(true)
      expect(mutationInvolution(seed, 1)).toBe(true)
    })
  })

  describe('Exchange Matrix', () => {
    it('should detect skew-symmetric matrix', () => {
      const skew = [[0, 1], [-1, 0]]
      expect(isSkewSymmetric(skew)).toBe(true)
    })

    it('should reject non-skew-symmetric matrix', () => {
      const notSkew = [[0, 1], [0, 0]]
      expect(isSkewSymmetric(notSkew)).toBe(false)
    })

    it('should detect skew-symmetrizable matrix', () => {
      const skewSym = [[0, 2], [-1, 0]]
      expect(isSkewSymmetrizable(skewSym)).toBe(true)
    })
  })

  describe('Cluster Variables', () => {
    it('should generate cluster variables through mutations', () => {
      const seed = createSeed([1, 1], [[0, 1], [-1, 0]])
      const vars = generateClusterVariables(seed, [0, 1, 0, 1])
      expect(vars.length).toBeGreaterThan(2)
    })

    it('should identify Laurent polynomial', () => {
      expect(isLaurentPolynomial([1, 1], 2)).toBe(true)
    })
  })

  describe('Quiver Mutation', () => {
    it('should mutate quiver adjacency matrix', () => {
      const Q = [[0, 1, 0], [-1, 0, 1], [0, -1, 0]]
      const mutated = quiverMutation(Q, 1)
      expect(mutated.length).toBe(3)
      expect(isSkewSymmetric(mutated)).toBe(true)
    })
  })

  describe('Y-Patterns', () => {
    it('should mutate Y-pattern', () => {
      const y = [2, 3, 5]
      const B = [[0, 1, 0], [-1, 0, 1], [0, -1, 0]]
      const newY = mutateYPattern(y, B, 1)
      expect(newY[1]).toBeCloseTo(1/3, 10)
    })
  })

  describe('Periodicity', () => {
    it('should detect A2 periodicity', () => {
      const seed = createSeed([1, 1], [[0, 1], [-1, 0]])
      const result = checkPeriodicity(seed, [0, 1], 20)
      expect(result.periodic).toBe(true)
      expect(result.period).toBe(10)
    })
  })

  it('should pass all cluster algebras theorem tests', () => {
    const results = runClusterAlgebrasTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
