/**
 * Tests for Enumerative Combinatorics
 */

import { describe, it, expect } from 'vitest'
import {
  createEnumerativeCombinatoricsEnv,
  factorial,
  stirlingFirst,
  stirlingSecond,
  bellNumber,
  partitionFunction,
  catalanNumber,
  eulerianNumber,
  binomialCoefficient,
  generatingFunctionEvaluate,
  runEnumerativeCombinatoricsTheorems,
} from '../src/Combinatorics/EnumerativeCombinatorics'

describe('Enumerative Combinatorics', () => {
  it('should create environment', () => {
    const env = createEnumerativeCombinatoricsEnv()
    expect(env.has('StirlingNumber')).toBe(true)
    expect(env.has('BellNumber')).toBe(true)
    expect(env.has('PartitionFunction')).toBe(true)
    expect(env.has('CatalanNumber')).toBe(true)
    expect(env.has('GeneratingFunction')).toBe(true)
  })

  it('should compute factorial', () => {
    expect(factorial(0)).toBe(1)
    expect(factorial(1)).toBe(1)
    expect(factorial(5)).toBe(120)
    expect(factorial(10)).toBe(3628800)
  })

  it('should compute unsigned Stirling numbers of the first kind', () => {
    // c(n, 1) = (n-1)!
    expect(stirlingFirst(5, 1)).toBe(24)
    // c(n, n) = 1
    expect(stirlingFirst(5, 5)).toBe(1)
    // c(4, 2) = 11
    expect(stirlingFirst(4, 2)).toBe(11)
  })

  it('should sum unsigned Stirling first to n!', () => {
    let sum = 0
    for (let k = 1; k <= 5; k++) sum += stirlingFirst(5, k)
    expect(sum).toBe(120)
  })

  it('should compute Stirling numbers of the second kind', () => {
    expect(stirlingSecond(3, 1)).toBe(1)
    expect(stirlingSecond(3, 2)).toBe(3)
    expect(stirlingSecond(3, 3)).toBe(1)
    expect(stirlingSecond(5, 2)).toBe(15)
  })

  it('should compute Bell numbers', () => {
    expect(bellNumber(0)).toBe(1)
    expect(bellNumber(1)).toBe(1)
    expect(bellNumber(2)).toBe(2)
    expect(bellNumber(3)).toBe(5)
    expect(bellNumber(4)).toBe(15)
    expect(bellNumber(5)).toBe(52)
  })

  it('should compute partition function', () => {
    expect(partitionFunction(0)).toBe(1)
    expect(partitionFunction(1)).toBe(1)
    expect(partitionFunction(2)).toBe(2)
    expect(partitionFunction(3)).toBe(3)
    expect(partitionFunction(4)).toBe(5)
    expect(partitionFunction(5)).toBe(7)
    expect(partitionFunction(10)).toBe(42)
  })

  it('should compute Catalan numbers', () => {
    expect(catalanNumber(0)).toBe(1)
    expect(catalanNumber(1)).toBe(1)
    expect(catalanNumber(2)).toBe(2)
    expect(catalanNumber(3)).toBe(5)
    expect(catalanNumber(4)).toBe(14)
    expect(catalanNumber(5)).toBe(42)
  })

  it('should satisfy Catalan recurrence', () => {
    for (let n = 1; n <= 6; n++) {
      let sum = 0
      for (let i = 0; i < n; i++) {
        sum += catalanNumber(i) * catalanNumber(n - 1 - i)
      }
      expect(sum).toBe(catalanNumber(n))
    }
  })

  it('should compute Eulerian numbers', () => {
    expect(eulerianNumber(4, 0)).toBe(1)
    expect(eulerianNumber(4, 1)).toBe(11)
    expect(eulerianNumber(4, 2)).toBe(11)
    expect(eulerianNumber(4, 3)).toBe(1)
  })

  it('should sum Eulerian numbers to n!', () => {
    let sum = 0
    for (let k = 0; k < 5; k++) sum += eulerianNumber(5, k)
    expect(sum).toBe(120)
  })

  it('should compute binomial coefficients', () => {
    expect(binomialCoefficient(5, 0)).toBe(1)
    expect(binomialCoefficient(5, 3)).toBe(10)
    expect(binomialCoefficient(10, 4)).toBe(210)
  })

  it('should satisfy Pascal identity', () => {
    expect(binomialCoefficient(10, 4)).toBe(
      binomialCoefficient(9, 3) + binomialCoefficient(9, 4)
    )
  })

  it('should evaluate generating functions', () => {
    // GF of ones at x=0.5: sum_{n=0}^{9} 0.5^n
    const ones = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    const val = generatingFunctionEvaluate(ones, 0.5)
    const expected = (1 - Math.pow(0.5, 10)) / 0.5
    expect(val).toBeCloseTo(expected, 8)
  })

  it('should pass all enumerative combinatorics theorem tests', () => {
    const results = runEnumerativeCombinatoricsTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
