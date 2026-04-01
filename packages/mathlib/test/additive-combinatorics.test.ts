/**
 * Tests for Additive Combinatorics
 */

import { describe, it, expect } from 'vitest'
import {
  createAdditiveCombinatoricsEnv,
  sumset,
  sumsetSize,
  sumContains,
  differenceSet,
  sumsetEquality,
  subsequenceSumsetSize,
  isAdditiveBasis,
  erdosSumsetLowerBound,
  erdosSzekeres,
  longestIncreasingSubsequence,
  longestDecreasingSubsequence,
  freimansTheorem,
  ruzsaDiameter,
  runAdditiveCombinatoricsTheorems,
} from '../src/Combinatorics/AdditiveCombinatorics.js'

describe('Additive Combinatorics', () => {
  it('should create environment', () => {
    const env = createAdditiveCombinatoricsEnv()
    expect(env.has('AdditiveCombinatorics')).toBe(true)
    expect(env.has('Sumset')).toBe(true)
    expect(env.has('AdditiveBasis')).toBe(true)
  })

  it('should compute sumset', () => {
    const s = sumset([0, 1, 2], [1, 3])
    expect(s.has(1)).toBe(true) // 0+1
    expect(s.has(2)).toBe(true) // 1+1 or 0+2... actually: 0+1=1, 0+3=3, 1+1=2, 1+3=4, 2+1=3, 2+3=5
    expect(s.has(3)).toBe(true) // 0+3 or 2+1
    expect(s.has(4)).toBe(true) // 1+3
    expect(s.has(5)).toBe(true) // 2+3
    expect(s.size).toBe(5)
  })

  it('should compute sumset size', () => {
    expect(sumsetSize([0, 1], [0, 1])).toBe(3) // {0, 1, 2}
    expect(sumsetSize([0, 1, 2], [0, 1, 2])).toBe(5) // {0, 1, 2, 3, 4}
  })

  it('should detect sumset containment', () => {
    expect(sumContains([0, 1], [0, 1], 2)).toBe(true)
    expect(sumContains([0, 1], [0, 1], 3)).toBe(false)
  })

  it('should compute difference set', () => {
    const diff = differenceSet([0, 1, 2], [0, 1])
    expect(diff.has(0)).toBe(true) // 0-0, 1-1
    expect(diff.has(1)).toBe(true) // 1-0, 2-1
    expect(diff.has(-1)).toBe(true) // 0-1
    expect(diff.has(2)).toBe(true) // 2-0
    expect(diff.size).toBe(4) // {-1, 0, 1, 2}
  })

  it('should verify sumset equality', () => {
    expect(sumsetEquality([0, 1, 2], [0, 1, 2])).toBe(true)
    expect(sumsetEquality([0, 1, 2], [3, 4, 5])).toBe(false)
  })

  it('should compute subsequence sumset size', () => {
    expect(subsequenceSumsetSize([1, 2, 3], 2)).toBeGreaterThan(0)
    expect(subsequenceSumsetSize([1, 2, 3], 0)).toBe(0)
  })

  it('should check additive basis', () => {
    expect(isAdditiveBasis([1], 5)).toBe(true)
    expect(isAdditiveBasis([1, 2], 10)).toBe(true)
    expect(isAdditiveBasis([2, 4], 5)).toBe(false)
    expect(isAdditiveBasis([], 1)).toBe(false)
  })

  it('should compute Erdos sumset lower bound', () => {
    expect(erdosSumsetLowerBound([0, 1, 2], [0, 1, 2, 3])).toBeGreaterThanOrEqual(3)
  })

  it('should verify Erdos-Szekeres theorem', () => {
    expect(erdosSzekeres([3, 2, 1, 4, 5], 3, 3)).toBe(true)
    expect(erdosSzekeres([5, 4, 2, 1, 3, 6], 2, 3)).toBe(true)
  })

  it('should compute longest increasing subsequence', () => {
    expect(longestIncreasingSubsequence([1, 2, 3, 4, 5])).toBe(5)
    expect(longestIncreasingSubsequence([5, 4, 3, 2, 1])).toBe(1)
    expect(longestIncreasingSubsequence([1, 3, 2, 4])).toBe(3)
    expect(longestIncreasingSubsequence([])).toBe(0)
  })

  it('should compute longest decreasing subsequence', () => {
    expect(longestDecreasingSubsequence([1, 2, 3, 4, 5])).toBe(1)
    expect(longestDecreasingSubsequence([5, 4, 3, 2, 1])).toBe(5)
    expect(longestDecreasingSubsequence([1, 3, 2, 4])).toBe(2)
  })

  it('should apply Freiman theorem', () => {
    expect(freimansTheorem([0, 1, 2, 3, 4])).toBe(true) // Arithmetic progression, small doubling
    expect(freimansTheorem([0, 10, 100, 1000])).toBe(false) // Sparse set with large doubling constant
  })

  it('should compute Ruzsa diameter', () => {
    expect(ruzsaDiameter([0, 1, 2])).toBe(2)
    expect(ruzsaDiameter([0, 1, 2, 3, 4])).toBe(4)
    expect(ruzsaDiameter([5])).toBe(0)
    expect(ruzsaDiameter([])).toBe(0)
  })

  it('should pass all theorem tests', () => {
    const results = runAdditiveCombinatoricsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
