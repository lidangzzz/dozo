/**
 * Tests for Order Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createOrderTheoryEnv,
  isPartialOrder,
  isTotalOrder,
  isWellOrder,
  leastElement,
  greatestElement,
  supremum,
  infimum,
  isMonotone,
  isStrictlyMonotone,
  verifyZornsLemma,
  numericLeq,
  stringLeq,
  setSubsetLeq,
  runOrderTheoryTheorems
} from '../src/Order/OrderTheory'

describe('Order Theory', () => {
  it('should create environment', () => {
    const env = createOrderTheoryEnv()
    expect(env.has('PartialOrder')).toBe(true)
    expect(env.has('TotalOrder')).toBe(true)
    expect(env.has('WellOrder')).toBe(true)
  })

  it('should verify numeric <= is a partial order', () => {
    expect(isPartialOrder(numericLeq, [1, 2, 3, 5, 8, 13, 0, -1, -5])).toBe(true)
  })

  it('should verify numeric <= is a total order', () => {
    expect(isTotalOrder(numericLeq, [1, 2, 3, 5, 8, 13])).toBe(true)
  })

  it('should verify numeric <= is a well-order', () => {
    expect(isWellOrder(numericLeq, [1, 2, 3, 5, 8], [[1, 2, 3], [3, 5, 8], [1]])).toBe(true)
  })

  it('should find least element', () => {
    expect(leastElement(numericLeq, [5, 3, 8, 1, 2])).toBe(1)
  })

  it('should find greatest element', () => {
    expect(greatestElement(numericLeq, [5, 3, 8, 1, 2])).toBe(8)
  })

  it('should verify set subset is a partial order', () => {
    const sets = [new Set([1, 2]), new Set([1]), new Set([2, 3]), new Set([1, 2, 3])]
    expect(isPartialOrder(setSubsetLeq, sets)).toBe(true)
  })

  it('should verify set subset is NOT a total order', () => {
    const sets = [new Set([1, 2]), new Set([3, 4])]
    expect(isTotalOrder(setSubsetLeq, [...sets, new Set([1])])).toBe(false)
  })

  it('should verify string <= is a total order', () => {
    expect(isTotalOrder(stringLeq, ['apple', 'banana', 'cherry', 'date'])).toBe(true)
  })

  it('should verify monotonicity of x^2', () => {
    expect(isMonotone(numericLeq, (x: number) => x * x, [0, 1, 2, 3, 4, 5])).toBe(true)
  })

  it('should verify strict monotonicity of x^3', () => {
    expect(isStrictlyMonotone(numericLeq, (x: number) => x * x * x, [-2, -1, 0, 1, 2])).toBe(true)
  })

  it('should compute supremum and infimum', () => {
    const set = [1, 3, 5]
    const candidates = [0, 1, 2, 3, 4, 5, 6, 7]
    expect(supremum(numericLeq, set, candidates)).toBe(5)
    expect(infimum(numericLeq, set, candidates)).toBe(1)
  })

  it('should pass all order theory theorem tests', () => {
    const results = runOrderTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
