/**
 * Tests for Measure Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMeasureEnv,
  discreteSigmaAlgebra,
  countingMeasure,
  diracMeasure,
  uniformMeasure,
  measureNonNeg,
  measureEmpty,
  measureUnionDisjoint,
  measureSubset,
  containsEmpty,
  containsUniverse,
  complementInvolution,
  demorganUnion,
  demorganIntersection,
  probabilityAxioms,
  bayesTheorem,
  inclusionExclusion,
  runMeasureTheorems
} from '../src/Measure/Basic'

describe('Measure Theory', () => {
  it('should create environment', () => {
    const env = createMeasureEnv()
    expect(env.has('MeasureSpace')).toBe(true)
    expect(env.has('Measurable')).toBe(true)
  })

  it('should create discrete sigma-algebra', () => {
    const universe = new Set([1, 2, 3])
    const sa = discreteSigmaAlgebra(universe)
    expect(sa.contains(new Set())).toBe(true)
    expect(sa.contains(universe)).toBe(true)
  })

  it('should compute complement', () => {
    const universe = new Set([1, 2, 3, 4, 5])
    const sa = discreteSigmaAlgebra(universe)
    const s = new Set([1, 2])
    const comp = sa.complement(s)
    expect(comp.has(1)).toBe(false)
    expect(comp.has(2)).toBe(false)
    expect(comp.has(3)).toBe(true)
    expect(comp.has(4)).toBe(true)
    expect(comp.has(5)).toBe(true)
  })

  it('should compute union and intersection', () => {
    const universe = new Set([1, 2, 3, 4, 5])
    const sa = discreteSigmaAlgebra(universe)
    const a = new Set([1, 2, 3])
    const b = new Set([3, 4, 5])
    expect(sa.union(a, b).size).toBe(5)
    expect(sa.intersection(a, b).size).toBe(1)
  })

  it('should compute counting measure', () => {
    const universe = new Set([1, 2, 3, 4])
    const sa = discreteSigmaAlgebra(universe)
    const m = countingMeasure(sa)
    expect(m.measure(new Set([1, 2, 3]))).toBe(3)
    expect(m.measure(new Set())).toBe(0)
    expect(m.measure(universe)).toBe(4)
  })

  it('should compute dirac measure', () => {
    const universe = new Set([1, 2, 3])
    const sa = discreteSigmaAlgebra(universe)
    const m = diracMeasure(2, sa)
    expect(m.measure(new Set([1, 2]))).toBe(1)
    expect(m.measure(new Set([1]))).toBe(0)
    expect(m.measure(new Set([2]))).toBe(1)
  })

  it('should compute uniform measure', () => {
    const universe = new Set([1, 2, 3, 4])
    const sa = discreteSigmaAlgebra(universe)
    const m = uniformMeasure(sa)
    expect(m.measure(universe)).toBeCloseTo(1)
    expect(m.measure(new Set([1, 2]))).toBeCloseTo(0.5)
  })

  it('should satisfy measure properties', () => {
    const universe = new Set([1, 2, 3, 4, 5, 6])
    const sa = discreteSigmaAlgebra(universe)
    const m = countingMeasure(sa)
    expect(measureNonNeg(m, new Set([1, 2]))).toBe(true)
    expect(measureEmpty(m)).toBe(true)
    expect(measureUnionDisjoint(m, new Set([1, 2]), new Set([5, 6]))).toBe(true)
    expect(measureSubset(m, new Set([1]), new Set([1, 2, 3]))).toBe(true)
  })

  it('should satisfy sigma-algebra laws', () => {
    const universe = new Set([1, 2, 3, 4, 5])
    const sa = discreteSigmaAlgebra(universe)
    expect(containsEmpty(sa)).toBe(true)
    expect(containsUniverse(sa)).toBe(true)
    expect(complementInvolution(sa, new Set([1, 2, 3]))).toBe(true)
  })

  it('should satisfy De Morgan laws', () => {
    const universe = new Set([1, 2, 3, 4, 5])
    const sa = discreteSigmaAlgebra(universe)
    const a = new Set([1, 2, 3])
    const b = new Set([3, 4, 5])
    expect(demorganUnion(sa, a, b)).toBe(true)
    expect(demorganIntersection(sa, a, b)).toBe(true)
  })

  it('should satisfy probability axioms', () => {
    const universe = new Set([1, 2, 3, 4])
    const sa = discreteSigmaAlgebra(universe)
    const m = uniformMeasure(sa)
    expect(probabilityAxioms(m)).toBe(true)
  })

  it('should satisfy Bayes theorem', () => {
    const universe = new Set([1, 2, 3, 4, 5, 6])
    const sa = discreteSigmaAlgebra(universe)
    const m = uniformMeasure(sa)
    expect(bayesTheorem(m, new Set([1, 2, 3]), new Set([3, 4, 5]))).toBe(true)
  })

  it('should satisfy inclusion-exclusion', () => {
    const universe = new Set([1, 2, 3, 4, 5, 6])
    const sa = discreteSigmaAlgebra(universe)
    const m = uniformMeasure(sa)
    expect(inclusionExclusion(m, new Set([1, 2, 3]), new Set([3, 4, 5]))).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runMeasureTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
