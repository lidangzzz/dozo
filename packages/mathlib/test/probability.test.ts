/**
 * Tests for Probability Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createProbabilityEnv,
  uniformSpace,
  weightedSpace,
  prob,
  expectation,
  variance,
  stdDev,
  covariance,
  correlation,
  conditionalProb,
  independent,
  bernoulli,
  binomial,
  probNonNeg,
  probTotal,
  probComplement,
  probAddition,
  expectationLinear,
  expectationScale,
  varianceConstant,
  varianceScale,
  chebyshev,
  runProbabilityTheorems
} from '../src/Probability/Basic'

describe('Probability Theory', () => {
  it('should create environment', () => {
    const env = createProbabilityEnv()
    expect(env.has('ProbabilitySpace')).toBe(true)
    expect(env.has('RandomVariable')).toBe(true)
  })

  it('should create uniform probability space', () => {
    const space = uniformSpace([1, 2, 3, 4])
    expect(prob(space, () => true)).toBeCloseTo(1)
    expect(prob(space, (o) => o > 2)).toBeCloseTo(0.5)
  })

  it('should create weighted probability space', () => {
    const space = weightedSpace([
      ['A', 1],
      ['B', 2],
      ['C', 1],
    ])
    expect(prob(space, (o) => o === 'B')).toBeCloseTo(0.5)
  })

  it('should compute expectation', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    const X = (o: number) => o
    expect(expectation(space, X)).toBeCloseTo(3.5)
  })

  it('should compute variance', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    const X = (o: number) => o
    // Variance of uniform on {1,...,6} is (6²-1)/12 = 35/12 ≈ 2.917
    expect(variance(space, X)).toBeCloseTo(35 / 12, 1)
  })

  it('should compute standard deviation', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    const X = (o: number) => o
    expect(stdDev(space, X)).toBeCloseTo(Math.sqrt(35 / 12), 1)
  })

  it('should compute conditional probability', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    // P(>4 | even) = P({6}) / P({2,4,6}) = 1/6 / 3/6 = 1/3
    const p = conditionalProb(space, (o) => o > 4, (o) => o % 2 === 0)
    expect(p).toBeCloseTo(1 / 3)
  })

  it('should detect independence', () => {
    const space = uniformSpace([1, 2, 3, 4])
    // Events {1,2,3} and {1,2} are not independent
    // P(A) = 3/4, P(B) = 2/4 = 1/2, P(A∩B) = 2/4 = 1/2
    // P(A) * P(B) = 3/8 ≠ 1/2
    expect(independent(space, (o) => o <= 3, (o) => o <= 2)).toBe(false)
  })

  it('should create Bernoulli distribution', () => {
    const space = bernoulli(0.7)
    expect(prob(space, (o) => o === 1)).toBeCloseTo(0.7)
    expect(prob(space, (o) => o === 0)).toBeCloseTo(0.3)
  })

  it('should create binomial distribution', () => {
    const space = binomial(3, 0.5)
    expect(prob(space, (o) => o === 0)).toBeCloseTo(0.125)
    expect(prob(space, (o) => o === 3)).toBeCloseTo(0.125)
    expect(prob(space, (o) => o === 1)).toBeCloseTo(0.375)
  })

  it('should satisfy probability axioms', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    expect(probNonNeg(space, (o) => o > 3)).toBe(true)
    expect(probTotal(space)).toBe(true)
    expect(probComplement(space, (o) => o > 3)).toBe(true)
    expect(probAddition(space, (o) => o > 4, (o) => o % 2 === 0)).toBe(true)
  })

  it('should satisfy expectation theorems', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    const X = (o: number) => o
    const Y = (o: number) => o * o
    expect(expectationLinear(space, X, Y)).toBe(true)
    expect(expectationScale(space, 2, X)).toBe(true)
  })

  it('should satisfy variance theorems', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    const X = (o: number) => o
    expect(varianceConstant(space, 5)).toBe(true)
    expect(varianceScale(space, 2, X)).toBe(true)
  })

  it('should satisfy Chebyshev inequality', () => {
    const space = uniformSpace([1, 2, 3, 4, 5, 6])
    const X = (o: number) => o
    expect(chebyshev(space, X, 2)).toBe(true)
  })

  it('should pass all probability theorem tests', () => {
    const results = runProbabilityTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
