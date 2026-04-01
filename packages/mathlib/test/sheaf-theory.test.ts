/**
 * Tests for Sheaf Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createSheafTheoryEnv,
  presheafCondition,
  sheafCondition,
  stalkAtPoint,
  cohomologyGroupDimension,
  cechComplex,
  runSheafTheoryTheorems,
} from '../src/Topology/SheafTheory'

describe('Sheaf Theory', () => {
  it('should create environment', () => {
    const env = createSheafTheoryEnv()
    expect(env.has('Presheaf')).toBe(true)
    expect(env.has('Sheaf')).toBe(true)
    expect(env.has('Cohomology')).toBe(true)
  })

  // --- Presheaf Condition ---

  describe('presheafCondition', () => {
    it('should satisfy identity restriction', () => {
      const sections = new Map<string, number[]>([
        ['U', [1, 2, 3]],
        ['V', [2, 3, 4]],
      ])
      const restrictions = new Map<string, number>([
        ['U,U', 1],
        ['V,V', 2],
      ])
      expect(presheafCondition(sections, restrictions)).toBe(true)
    })

    it('should pass with empty sections', () => {
      const sections = new Map<string, number[]>([
        ['U', []],
      ])
      const restrictions = new Map<string, number>()
      expect(presheafCondition(sections, restrictions)).toBe(true)
    })
  })

  // --- Sheaf Condition ---

  describe('sheafCondition', () => {
    it('should return true for compatible sections', () => {
      expect(sheafCondition([[1, 2], [2, 3]], true)).toBe(true)
    })

    it('should return false for incompatible flag', () => {
      expect(sheafCondition([[1, 2], [5, 6]], false)).toBe(false)
    })

    it('should return false when no overlap exists', () => {
      // Adjacent sections must share a value
      expect(sheafCondition([[1, 2], [5, 6]], true)).toBe(false)
    })

    it('should handle single section', () => {
      expect(sheafCondition([[1, 2, 3]], true)).toBe(true)
    })
  })

  // --- Stalk at Point ---

  describe('stalkAtPoint', () => {
    it('should return unique values from a section', () => {
      const sections = [[1, 2], [3, 4], [5, 6]]
      const stalk = stalkAtPoint(sections, 1)
      expect(stalk.sort()).toEqual([3, 4])
    })

    it('should return empty for out-of-range point', () => {
      const sections = [[1, 2], [3, 4]]
      expect(stalkAtPoint(sections, 100)).toEqual([])
    })

    it('should handle duplicate values', () => {
      const sections = [[1, 1, 2]]
      const stalk = stalkAtPoint(sections, 0)
      expect(stalk.sort()).toEqual([1, 2])
    })
  })

  // --- Cohomology Group Dimension ---

  describe('cohomologyGroupDimension', () => {
    it('should return 0 for empty complex', () => {
      expect(cohomologyGroupDimension([])).toBe(0)
    })

    it('should return non-negative dimension', () => {
      const complex = [[1, 0], [0, 1]]
      expect(cohomologyGroupDimension(complex)).toBeGreaterThanOrEqual(0)
    })

    it('should compute for single level', () => {
      expect(cohomologyGroupDimension([[1, 1, 1]])).toBeGreaterThanOrEqual(0)
    })
  })

  // --- Cech Complex ---

  describe('cechComplex', () => {
    it('should build levels from cover and intersections', () => {
      const cover = [[1, 2, 3], [2, 3, 4], [3, 4, 5]]
      const intersections: boolean[][] = [
        [true, true, true],
        [true, true, true],
        [true, true, true],
      ]
      const cech = cechComplex(cover, intersections)
      expect(cech.length).toBeGreaterThanOrEqual(2)
      expect(cech[0].length).toBe(3) // 3 open sets
    })

    it('should handle no intersections', () => {
      const cover = [[1, 2], [3, 4]]
      const intersections: boolean[][] = [
        [true, false],
        [false, true],
      ]
      const cech = cechComplex(cover, intersections)
      expect(cech.length).toBeGreaterThanOrEqual(1)
      expect(cech[0].length).toBe(2)
    })

    it('should handle single open set', () => {
      const cover = [[1, 2, 3]]
      const intersections: boolean[][] = [[true]]
      const cech = cechComplex(cover, intersections)
      expect(cech.length).toBe(1)
      expect(cech[0]).toEqual([3])
    })
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runSheafTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
