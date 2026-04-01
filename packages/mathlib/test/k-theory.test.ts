/**
 * Tests for K-Theory Basics (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createKTheoryEnv,
  trivialBundle,
  lineBundle,
  bundleAdd,
  bundleTensor,
  isTrivial,
  isomorphicBundle,
  kElement,
  kAdd,
  kSubtract,
  kNegate,
  kTensor,
  kIsZero,
  kGroupOfSphere,
  reducedKGroupOfSphere,
  verifyBottPeriodicity,
  chernCharacter,
  chernCharacterAdditive,
  kGroupOfProjectiveSpace,
  kGroupOfTorus,
  kGroupOfGrassmannian,
  runKTheoryTheorems,
} from '../src/Topology/KTheory'

describe('KTheory', () => {
  it('should create environment with all axioms', () => {
    const env = createKTheoryEnv()
    expect(env.has('VectorBundle')).toBe(true)
    expect(env.has('GrothendieckGroup')).toBe(true)
    expect(env.has('BottPeriodicity')).toBe(true)
    expect(env.has('ChernCharacter')).toBe(true)
    expect(env.has('KGroup')).toBe(true)
  })

  // --- Vector Bundle ---

  describe('trivialBundle', () => {
    it('should create trivial bundle with zero Chern classes', () => {
      const t = trivialBundle(3)
      expect(t.rank).toBe(3)
      expect(t.chernClasses).toEqual([0, 0, 0])
      expect(isTrivial(t)).toBe(true)
    })
  })

  describe('lineBundle', () => {
    it('should create line bundle with given c1', () => {
      const L = lineBundle(5)
      expect(L.rank).toBe(1)
      expect(L.chernClasses[0]).toBe(5)
    })
  })

  describe('bundleAdd', () => {
    it('should add ranks for Whitney sum', () => {
      const t1 = trivialBundle(2)
      const t2 = trivialBundle(3)
      const sum = bundleAdd(t1, t2)
      expect(sum.rank).toBe(5)
      expect(isTrivial(sum)).toBe(true)
    })

    it('should compute Chern classes for Whitney sum of line bundles', () => {
      const L1 = lineBundle(2)
      const L2 = lineBundle(3)
      const sum = bundleAdd(L1, L2)
      expect(sum.rank).toBe(2)
      // c1(L1+L2) = c1(L1) + c1(L2) = 5
      expect(sum.chernClasses[0]).toBe(5)
      // c2(L1+L2) = c1(L1)*c1(L2) = 6
      expect(sum.chernClasses[1]).toBe(6)
    })
  })

  describe('bundleTensor', () => {
    it('should multiply ranks for tensor product', () => {
      const E = { rank: 2, chernClasses: [3, 0] }
      const F = { rank: 3, chernClasses: [1, 0, 0] }
      const T = bundleTensor(E, F)
      expect(T.rank).toBe(6)
    })

    it('should compute c1 for tensor of line bundles', () => {
      const L1 = lineBundle(3)
      const L2 = lineBundle(5)
      const T = bundleTensor(L1, L2)
      expect(T.rank).toBe(1)
      expect(T.chernClasses[0]).toBe(8)
    })
  })

  describe('isomorphicBundle', () => {
    it('should identify identical bundles', () => {
      const L1 = lineBundle(3)
      const L2 = lineBundle(3)
      expect(isomorphicBundle(L1, L2)).toBe(true)
    })

    it('should distinguish different bundles', () => {
      const L1 = lineBundle(1)
      const L2 = lineBundle(2)
      expect(isomorphicBundle(L1, L2)).toBe(false)
    })
  })

  // --- Grothendieck Group ---

  describe('Grothendieck group', () => {
    it('should have [E] - [E] = 0', () => {
      const E = lineBundle(3)
      const elem = kSubtract(kElement(E), kElement(E))
      expect(kIsZero(elem)).toBe(true)
    })

    it('should have [E] + [F] - [F] = [E]', () => {
      const E = lineBundle(2)
      const F = lineBundle(3)
      const elem = kSubtract(kAdd(kElement(E), kElement(F)), kElement(F))
      expect(kIsZero(kSubtract(elem, kElement(E)))).toBe(true)
    })

    it('should support negation', () => {
      const E = lineBundle(1)
      const a = kElement(E)
      const neg = kNegate(a)
      expect(kIsZero(kAdd(a, neg))).toBe(true)
    })

    it('should support tensor product in K-group', () => {
      const a = kElement(trivialBundle(1))
      const b = kElement(trivialBundle(1))
      const t = kTensor(a, b)
      expect(kIsZero(kSubtract(t, kElement(trivialBundle(1))))).toBe(true)
    })
  })

  // --- Bott Periodicity ---

  describe('Bott periodicity', () => {
    it('should verify Bott periodicity', () => {
      expect(verifyBottPeriodicity()).toBe(true)
    })

    it('should have reduced K(S^2) = Z', () => {
      expect(reducedKGroupOfSphere(2)).toBe(1)
    })

    it('should have reduced K(S^1) = 0', () => {
      expect(reducedKGroupOfSphere(1)).toBe(0)
    })

    it('should have K(S^4) = K(S^2)', () => {
      expect(reducedKGroupOfSphere(4)).toBe(reducedKGroupOfSphere(2))
    })
  })

  // --- Chern Character ---

  describe('Chern character', () => {
    it('should compute ch of trivial bundle as [rank, 0, 0]', () => {
      const t = trivialBundle(3)
      const ch = chernCharacter(t)
      expect(ch[0]).toBe(3)
      expect(ch[1]).toBe(0)
      expect(ch[2]).toBe(0)
    })

    it('should compute ch of line bundle', () => {
      const L = lineBundle(2)
      const ch = chernCharacter(L, 4)
      expect(ch[0]).toBeCloseTo(1, 10)
      expect(ch[1]).toBeCloseTo(2, 10)
      expect(ch[2]).toBeCloseTo(2, 10) // 2^2/2 = 2
      expect(ch[3]).toBeCloseTo(4 / 3, 5) // 2^3/6 = 4/3
    })

    it('should be additive', () => {
      const E = lineBundle(2)
      const F = lineBundle(3)
      expect(chernCharacterAdditive(E, F)).toBe(true)
    })
  })

  // --- K-Groups for Basic Spaces ---

  describe('K-groups of spaces', () => {
    it('should compute K(CP^n)', () => {
      expect(kGroupOfProjectiveSpace(1)).toBe(2)
      expect(kGroupOfProjectiveSpace(2)).toBe(3)
    })

    it('should compute K(T^n)', () => {
      expect(kGroupOfTorus(1)).toBe(2)
      expect(kGroupOfTorus(2)).toBe(4)
    })

    it('should compute K(Gr(k,n))', () => {
      expect(kGroupOfGrassmannian(1, 3)).toBe(3)
      expect(kGroupOfGrassmannian(2, 4)).toBe(6)
    })
  })

  // --- Theorems ---

  it('should pass all K-theory theorem tests', () => {
    const results = runKTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
