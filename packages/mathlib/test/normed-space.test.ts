/**
 * Tests for Normed Spaces (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createNormedSpaceEnv,
  l1Space,
  l2Space,
  linfSpace,
  lpNorm,
  innerProduct,
  normNonNeg,
  normDefiniteness,
  normHomogeneity,
  triangleInequality,
  cauchySchwarz,
  runNormedSpaceTheorems
} from '../src/Analysis/NormedSpace'

describe('Normed Spaces', () => {
  it('should create environment', () => {
    const env = createNormedSpaceEnv()
    expect(env.has('NormedSpace')).toBe(true)
    expect(env.has('BanachSpace')).toBe(true)
    expect(env.has('InnerProductSpace')).toBe(true)
  })

  it('should compute L1 norm', () => {
    expect(l1Space.norm([1, 2, 3])).toBe(6)
    expect(l1Space.norm([-1, 2, -3])).toBe(6)
    expect(l1Space.norm([])).toBe(0)
  })

  it('should compute L2 norm', () => {
    expect(l2Space.norm([3, 4])).toBeCloseTo(5, 10)
    expect(l2Space.norm([1, 0])).toBeCloseTo(1, 10)
    expect(l2Space.norm([])).toBeCloseTo(0, 10)
  })

  it('should compute infinity norm', () => {
    expect(linfSpace.norm([1, -3, 2])).toBe(3)
    expect(linfSpace.norm([5, 2, 3])).toBe(5)
    expect(linfSpace.norm([])).toBe(0)
  })

  it('should compute Lp norm', () => {
    // L2 norm via lpNorm
    expect(lpNorm(2, [3, 4])).toBeCloseTo(5, 10)
    // L1 norm via lpNorm
    expect(lpNorm(1, [1, 2, 3])).toBeCloseTo(6, 10)
  })

  it('should compute inner product', () => {
    expect(innerProduct([1, 0], [0, 1])).toBe(0)
    expect(innerProduct([1, 2, 3], [4, 5, 6])).toBe(32)
  })

  it('should satisfy norm axioms for L2', () => {
    const v = [1, 2, 3]
    expect(normNonNeg(l2Space, v)).toBe(true)
    expect(normDefiniteness(l2Space, v)).toBe(true)
    expect(normHomogeneity(l2Space, 2, v)).toBe(true)
    expect(triangleInequality(l2Space, [1, 2], [3, 4])).toBe(true)
  })

  it('should satisfy Cauchy-Schwarz', () => {
    expect(cauchySchwarz([1, 2, 3], [4, 5, 6])).toBe(true)
    expect(cauchySchwarz([1, 0], [0, 1])).toBe(true)
  })

  it('should satisfy norm equivalence', () => {
    const v = [1, 2, 3]
    // ||x||_inf <= ||x||_2 <= ||x||_1
    expect(linfSpace.norm(v)).toBeLessThanOrEqual(l2Space.norm(v) + 1e-10)
    expect(l2Space.norm(v)).toBeLessThanOrEqual(l1Space.norm(v) + 1e-10)
  })

  it('should pass all normed space theorem tests', () => {
    const results = runNormedSpaceTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
