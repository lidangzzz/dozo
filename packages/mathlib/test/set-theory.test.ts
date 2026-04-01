/**
 * Tests for Set Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createSetTheoryEnv,
  cardinality,
  powerSet,
  cantorsTheorem,
  setUnion,
  setIntersection,
  setDifference,
  setComplement,
  isSubset,
  setIsEqual,
  deMorgansUnion,
  deMorgansIntersection,
  isBijection,
  zfcExtensionality,
  zfcPairing,
  zfcUnion,
  ordinalAdd,
  ordinalMul,
  ordinalExp,
  runSetTheoryTheorems
} from '../src/SetTheory/Axioms'

describe('Set Theory', () => {
  it('should create environment', () => {
    const env = createSetTheoryEnv()
    expect(env.has('Ordinal')).toBe(true)
    expect(env.has('Cardinal')).toBe(true)
    expect(env.has('ZFC')).toBe(true)
  })

  it('should compute cardinality', () => {
    expect(cardinality([1, 2, 3])).toBe(3)
    expect(cardinality([1, 1, 2])).toBe(2)
    expect(cardinality([])).toBe(0)
  })

  it('should compute power set', () => {
    const ps = powerSet([1, 2])
    expect(ps.length).toBe(4)
    expect(ps.some(s => s.length === 0)).toBe(true)
    expect(ps.some(s => setIsEqual(s, [1]))).toBe(true)
    expect(ps.some(s => setIsEqual(s, [2]))).toBe(true)
    expect(ps.some(s => setIsEqual(s, [1, 2]))).toBe(true)
  })

  it('should verify Cantor\'s theorem', () => {
    expect(cantorsTheorem(0)).toBe(true) // 2^0 = 1 > 0
    expect(cantorsTheorem(1)).toBe(true) // 2^1 = 2 > 1
    expect(cantorsTheorem(10)).toBe(true) // 2^10 = 1024 > 10
  })

  it('should compute set operations', () => {
    expect(setIsEqual(setUnion([1, 2], [2, 3]), [1, 2, 3])).toBe(true)
    expect(setIsEqual(setIntersection([1, 2, 3], [2, 3, 4]), [2, 3])).toBe(true)
    expect(setIsEqual(setDifference([1, 2, 3], [2, 3, 4]), [1])).toBe(true)
    expect(setIsEqual(setComplement([1, 2, 3, 4, 5], [1, 3, 5]), [2, 4])).toBe(true)
  })

  it('should check subset', () => {
    expect(isSubset([1, 2], [1, 2, 3])).toBe(true)
    expect(isSubset([1, 4], [1, 2, 3])).toBe(false)
    expect(isSubset([], [1, 2, 3])).toBe(true)
  })

  it('should verify De Morgan\'s laws', () => {
    const U = [1, 2, 3, 4, 5]
    expect(deMorgansUnion(U, [1, 2], [2, 3])).toBe(true)
    expect(deMorgansIntersection(U, [1, 2], [2, 3])).toBe(true)
  })

  it('should check bijections', () => {
    expect(isBijection([1, 2, 3], ['a', 'b', 'c'], x => ['a', 'b', 'c'][x - 1])).toBe(true)
    expect(isBijection([1, 2], [1, 2, 3], x => x)).toBe(false)
  })

  it('should verify ZFC axioms', () => {
    expect(zfcExtensionality([1, 2], [2, 1])).toBe(true)
    expect(zfcPairing(1, 2)).toBe(true)
    expect(zfcUnion([[1, 2], [2, 3]])).toBe(true)
  })

  it('should compute ordinal arithmetic', () => {
    expect(ordinalAdd(3, 5)).toBe(8)
    expect(ordinalMul(3, 5)).toBe(15)
    expect(ordinalExp(2, 3)).toBe(8)
  })

  it('should pass all set theory theorem tests', () => {
    const results = runSetTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
