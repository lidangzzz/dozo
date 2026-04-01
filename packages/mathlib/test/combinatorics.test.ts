/**
 * Tests for Combinatorics (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  factorial,
  choose,
  perm,
  multinomial,
  stirling2,
  bell,
  catalan,
  derangements,
  fibonacci,
  lucas,
  powerSet,
  permutations,
  combinations,
  runCombinatoricsTheorems
} from '../src/Combinatorics/Basic'

describe('Combinatorics', () => {
  it('should compute factorial', () => {
    expect(factorial(0)).toBe(1)
    expect(factorial(1)).toBe(1)
    expect(factorial(5)).toBe(120)
    expect(factorial(10)).toBe(3628800)
  })

  it('should compute binomial coefficients', () => {
    expect(choose(5, 0)).toBe(1)
    expect(choose(5, 2)).toBe(10)
    expect(choose(5, 3)).toBe(10)
    expect(choose(10, 4)).toBe(210)
    expect(choose(5, 5)).toBe(1)
  })

  it('should compute permutations', () => {
    expect(perm(5, 0)).toBe(1)
    expect(perm(5, 2)).toBe(20)
    expect(perm(5, 5)).toBe(120)
  })

  it('should compute multinomial coefficients', () => {
    expect(multinomial(6, [2, 2, 2])).toBe(90)
    expect(multinomial(5, [5])).toBe(1)
    expect(multinomial(4, [2, 2])).toBe(6)
  })

  it('should compute Stirling numbers', () => {
    expect(stirling2(3, 1)).toBe(1)
    expect(stirling2(3, 2)).toBe(3)
    expect(stirling2(3, 3)).toBe(1)
    expect(stirling2(4, 2)).toBe(7)
  })

  it('should compute Bell numbers', () => {
    expect(bell(0)).toBe(1)
    expect(bell(1)).toBe(1)
    expect(bell(2)).toBe(2)
    expect(bell(3)).toBe(5)
    expect(bell(4)).toBe(15)
  })

  it('should compute Catalan numbers', () => {
    expect(catalan(0)).toBe(1)
    expect(catalan(1)).toBe(1)
    expect(catalan(2)).toBe(2)
    expect(catalan(3)).toBe(5)
    expect(catalan(4)).toBe(14)
    expect(catalan(5)).toBe(42)
  })

  it('should compute derangements', () => {
    expect(derangements(0)).toBe(1)
    expect(derangements(1)).toBe(0)
    expect(derangements(2)).toBe(1)
    expect(derangements(3)).toBe(2)
    expect(derangements(4)).toBe(9)
    expect(derangements(5)).toBe(44)
  })

  it('should compute Fibonacci numbers', () => {
    expect(fibonacci(0)).toBe(0)
    expect(fibonacci(1)).toBe(1)
    expect(fibonacci(2)).toBe(1)
    expect(fibonacci(3)).toBe(2)
    expect(fibonacci(10)).toBe(55)
  })

  it('should compute Lucas numbers', () => {
    expect(lucas(0)).toBe(2)
    expect(lucas(1)).toBe(1)
    expect(lucas(2)).toBe(3)
    expect(lucas(3)).toBe(4)
    expect(lucas(5)).toBe(11)
  })

  it('should generate power sets', () => {
    expect(powerSet([])).toEqual([[]])
    expect(powerSet([1])).toEqual([[], [1]])
    expect(powerSet([1, 2]).length).toBe(4)
  })

  it('should generate permutations', () => {
    expect(permutations([])).toEqual([[]])
    expect(permutations([1])).toEqual([[1]])
    expect(permutations([1, 2]).length).toBe(2)
    expect(permutations([1, 2, 3]).length).toBe(6)
  })

  it('should generate combinations', () => {
    expect(combinations([1, 2, 3], 0)).toEqual([[]])
    expect(combinations([1, 2, 3], 1).length).toBe(3)
    expect(combinations([1, 2, 3], 3)).toEqual([[1, 2, 3]])
  })

  it('should pass all combinatorics theorem tests', () => {
    const results = runCombinatoricsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
