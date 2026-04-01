/**
 * Tests for Boolean Algebra
 */

import { describe, it, expect } from 'vitest'
import {
  createBooleanAlgebraEnv,
  verifyBooleanAlgebraLaws,
  isAtom,
  atoms,
  isAtomic,
  verifyAtomicRepresentation,
  isFilter,
  isUltrafilter,
  ultrafilters,
  verifyStoneDuality,
  stoneMap,
  freeBooleanAlgebra,
  verifyFreeBASize,
  toBooleanRing,
  verifyBooleanRingLaws,
  arbitraryMeet,
  arbitraryJoin,
  verifyInfiniteDistributive,
  bool2,
  powersetBA,
  runBooleanAlgebraTheorems,
} from '../src/Order/BooleanAlgebra'

describe('Boolean Algebra', () => {
  it('should create environment', () => {
    const env = createBooleanAlgebraEnv()
    expect(env.has('BooleanAlgebra')).toBe(true)
    expect(env.has('Atom')).toBe(true)
    expect(env.has('Ultrafilter')).toBe(true)
    expect(env.has('StoneSpace')).toBe(true)
    expect(env.has('BooleanRing')).toBe(true)
  })

  it('should verify 2-element Boolean algebra laws', () => {
    expect(verifyBooleanAlgebraLaws(bool2)).toBe(true)
  })

  it('should find atoms in 2-element BA', () => {
    const atms = atoms(bool2)
    expect(atms.length).toBe(1)
    expect(atms[0]).toBe(true)
    expect(isAtom(bool2, true)).toBe(true)
    expect(isAtom(bool2, false)).toBe(false)
  })

  it('should verify atomicity', () => {
    expect(isAtomic(bool2)).toBe(true)
  })

  it('should verify atomic representation', () => {
    expect(verifyAtomicRepresentation(bool2)).toBe(true)
  })

  it('should find ultrafilters in 2-element BA', () => {
    const ufs = ultrafilters(bool2)
    expect(ufs.length).toBe(1)
    expect(ufs[0]).toEqual([true])
  })

  it('should verify ultrafilter properties', () => {
    const ufs = ultrafilters(bool2)
    expect(isFilter(bool2, ufs[0])).toBe(true)
    expect(isUltrafilter(bool2, ufs[0])).toBe(true)
  })

  it('should verify Stone duality for 2-element BA', () => {
    expect(verifyStoneDuality(bool2)).toBe(true)
  })

  it('should compute Stone map', () => {
    const map = stoneMap(bool2, true)
    expect(map.length).toBe(1)
    const mapBot = stoneMap(bool2, false)
    expect(mapBot.length).toBe(0)
  })

  it('should verify Boolean ring laws for 2-element BA', () => {
    expect(verifyBooleanRingLaws(bool2)).toBe(true)
  })

  it('should verify infinite distributive law for 2-element BA', () => {
    expect(verifyInfiniteDistributive(bool2)).toBe(true)
  })

  it('should verify powerset BA(2) laws', () => {
    const ps2 = powersetBA(2)
    expect(verifyBooleanAlgebraLaws(ps2)).toBe(true)
  })

  it('should find atoms in powerset BA', () => {
    const ps2 = powersetBA(2)
    const atms = atoms(ps2)
    expect(atms.length).toBe(2) // {[0], [1]}
  })

  it('should verify Stone duality for powerset BA(2)', () => {
    const ps2 = powersetBA(2)
    expect(verifyStoneDuality(ps2)).toBe(true)
  })

  it('should find ultrafilters in powerset BA(2)', () => {
    const ps2 = powersetBA(2)
    const ufs = ultrafilters(ps2)
    // For powerset BA on 2 elements, there are 2 ultrafilters (one per atom)
    expect(ufs.length).toBe(2)
  })

  it('should verify free Boolean algebra sizes', () => {
    expect(verifyFreeBASize(0)).toBe(true) // 2^(2^0) = 2 elements
    expect(verifyFreeBASize(1)).toBe(true) // 2^(2^1) = 4 elements
    expect(verifyFreeBASize(2)).toBe(true) // 2^(2^2) = 16 elements
  })

  it('should verify free BA(1) laws', () => {
    const freeBA = freeBooleanAlgebra(1)
    expect(verifyBooleanAlgebraLaws(freeBA)).toBe(true)
    expect(freeBA.elements.length).toBe(4)
  })

  it('should verify powerset BA(3) laws', () => {
    const ps3 = powersetBA(3)
    expect(verifyBooleanAlgebraLaws(ps3)).toBe(true)
    expect(atoms(ps3).length).toBe(3)
  })

  it('should verify Boolean ring for powerset BA', () => {
    const ps2 = powersetBA(2)
    expect(verifyBooleanRingLaws(ps2)).toBe(true)
  })

  it('should compute arbitrary meet and join', () => {
    const ps2 = powersetBA(2)
    const meet = arbitraryMeet(ps2, [[0], [0, 1]])
    expect(meet).toEqual([0])
    const join = arbitraryJoin(ps2, [[0], [1]])
    expect(join).toEqual([0, 1])
  })

  it('should verify infinite distributive for powerset BA', () => {
    const ps2 = powersetBA(2)
    expect(verifyInfiniteDistributive(ps2)).toBe(true)
  })

  it('should pass all Boolean algebra theorem tests', () => {
    const results = runBooleanAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem ${r.name} failed`).toBe(true)
    })
  })
})
