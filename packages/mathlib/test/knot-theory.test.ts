/**
 * Tests for Knot Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createKnotTheoryEnv,
  writheNumber,
  linkingNumber,
  writheOfKnot,
  jonesPolynomialEval,
  knotDeterminant,
  isReidemeisterInvariant,
  runKnotTheoryTheorems,
} from '../src/Topology/KnotTheory'

describe('Knot Theory', () => {
  it('should create environment', () => {
    const env = createKnotTheoryEnv()
    expect(env.has('Knot')).toBe(true)
    expect(env.has('LinkingNumber')).toBe(true)
    expect(env.has('JonesPolynomial')).toBe(true)
  })

  // --- Writhe Number ---

  describe('writheNumber', () => {
    it('should return 0 for empty crossings (unknot)', () => {
      expect(writheNumber([])).toBe(0)
    })

    it('should compute writhe of trefoil (3 positive crossings)', () => {
      const crossings = [
        { over: 0, under: 1, sign: 1 },
        { over: 1, under: 2, sign: 1 },
        { over: 2, under: 0, sign: 1 },
      ]
      expect(writheNumber(crossings)).toBe(3)
    })

    it('should compute writhe with mixed signs', () => {
      const crossings = [
        { over: 0, under: 1, sign: 1 },
        { over: 1, under: 0, sign: -1 },
      ]
      expect(writheNumber(crossings)).toBe(0)
    })
  })

  // --- Writhe of Knot (simple) ---

  describe('writheOfKnot', () => {
    it('should return 0 for empty', () => {
      expect(writheOfKnot([])).toBe(0)
    })

    it('should sum signs', () => {
      expect(writheOfKnot([{ sign: 1 }, { sign: 1 }, { sign: 1 }])).toBe(3)
      expect(writheOfKnot([{ sign: 1 }, { sign: -1 }])).toBe(0)
    })
  })

  // --- Linking Number ---

  describe('linkingNumber', () => {
    it('should return 0 for unlinked curves', () => {
      const c1: [number, number][] = [[1, 0], [0, 1], [-1, 0], [0, -1]]
      const c2: [number, number][] = [[5, 0], [5, 1], [4, 0], [4, -1]]
      expect(linkingNumber(c1, c2)).toBe(0)
    })

    it('should return 0 for same non-intersecting circles', () => {
      const c1: [number, number][] = [[1, 0], [0, 1], [-1, 0], [0, -1]]
      expect(linkingNumber(c1, c1)).toBe(0)
    })
  })

  // --- Jones Polynomial ---

  describe('jonesPolynomialEval', () => {
    it('should return ~1 for unknot at t=1', () => {
      const result = jonesPolynomialEval([], 1)
      expect(result).toBeCloseTo(1, 1)
    })

    it('should give different values for trefoil vs figure-eight', () => {
      const trefoil = [{ sign: 1 }, { sign: 1 }, { sign: 1 }]
      const fig8 = [{ sign: 1 }, { sign: -1 }, { sign: 1 }, { sign: -1 }]
      const tVal = jonesPolynomialEval(trefoil, 0.5)
      const fVal = jonesPolynomialEval(fig8, 0.5)
      expect(Math.abs(tVal - fVal)).toBeGreaterThan(0.001)
    })

    it('should produce a finite value for small knots', () => {
      const crossings = [{ sign: 1 }, { sign: 1 }]
      const result = jonesPolynomialEval(crossings, 2)
      expect(isFinite(result)).toBe(true)
    })
  })

  // --- Knot Determinant ---

  describe('knotDeterminant', () => {
    it('should return 1 for unknot', () => {
      expect(knotDeterminant([])).toBe(1)
    })

    it('should return positive for trefoil', () => {
      const crossings = [
        { over: 0, under: 1 },
        { over: 1, under: 2 },
        { over: 2, under: 0 },
      ]
      expect(knotDeterminant(crossings)).toBeGreaterThan(0)
    })

    it('should return positive for figure-eight', () => {
      const crossings = [
        { over: 0, under: 1 },
        { over: 1, under: 2 },
        { over: 2, under: 3 },
        { over: 3, under: 0 },
      ]
      expect(knotDeterminant(crossings)).toBeGreaterThan(0)
    })
  })

  // --- Reidemeister Invariant ---

  describe('isReidemeisterInvariant', () => {
    it('should return true for same values', () => {
      expect(isReidemeisterInvariant(7, 7)).toBe(true)
      expect(isReidemeisterInvariant(0, 0)).toBe(true)
    })

    it('should return false for different values', () => {
      expect(isReidemeisterInvariant(3, 5)).toBe(false)
      expect(isReidemeisterInvariant(-1, 1)).toBe(false)
    })
  })

  it('should pass all theorem tests', () => {
    const results = runKnotTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
