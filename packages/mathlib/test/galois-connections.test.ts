/**
 * Tests for Galois Connections (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createGaloisConnectionsEnv,
  Poset,
  createPoset,
  isValidPoset,
  isIsotone,
  isAntitone,
  GaloisConnection,
  isGaloisConnection,
  createGaloisConnection,
  isClosureOperator,
  AntitoneGaloisConnection,
  isAntitoneGaloisConnection,
  relationGaloisConnection,
  powersetGaloisConnection,
  runGaloisConnectionsTheorems
} from '../src/Order/GaloisConnections'

describe('Galois Connections', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createGaloisConnectionsEnv()
      expect(env.has('GaloisConnection')).toBe(true)
      expect(env.has('Antitone')).toBe(true)
      expect(env.has('Isotone')).toBe(true)
      expect(env.has('Adjunction')).toBe(true)
    })
  })

  describe('Posets', () => {
    it('should create a valid poset', () => {
      const poset = createPoset([1, 2, 3], [[1, 1], [2, 2], [3, 3], [1, 2], [2, 3], [1, 3]])
      expect(isValidPoset(poset)).toBe(true)
    })

    it('should detect valid poset with explicit reflexivity', () => {
      const poset = createPoset([1, 2], [[1, 1], [2, 2], [1, 2]])
      expect(isValidPoset(poset)).toBe(true)
    })

    it('should detect invalid poset (antisymmetry)', () => {
      const poset = createPoset([1, 2], [[1, 1], [2, 2], [1, 2], [2, 1]])
      expect(isValidPoset(poset)).toBe(false)
    })
  })

  describe('Monotone Functions', () => {
    it('should check isotone function', () => {
      const poset = createPoset([1, 2, 3], [[1, 1], [2, 2], [3, 3], [1, 2], [2, 3], [1, 3]])
      const identity = (x: number) => x
      expect(isIsotone(identity, poset, poset)).toBe(true)
    })

    it('should detect non-isotone function', () => {
      const poset = createPoset([1, 2], [[1, 1], [2, 2], [1, 2]])
      const swap = (x: number) => x === 1 ? 2 : 1
      expect(isIsotone(swap, poset, poset)).toBe(false)
    })

    it('should check antitone function', () => {
      const poset = createPoset([1, 2, 3], [[1, 1], [2, 2], [3, 3], [1, 2], [2, 3], [1, 3]])
      const reverse = (x: number) => 4 - x
      expect(isAntitone(reverse, poset, poset)).toBe(true)
    })
  })

  describe('Galois Connections', () => {
    it('should verify identity Galois connection', () => {
      const poset = createPoset([1, 2], [[1, 1], [2, 2], [1, 2]])
      const identity = (x: number) => x
      expect(isGaloisConnection(poset, poset, identity, identity)).toBe(true)
    })

    it('should create Galois connection', () => {
      const poset = createPoset([1], [[1, 1]])
      const gc = createGaloisConnection(poset, poset, (x) => x, (x) => x)
      expect(gc).not.toBeNull()
    })

    it('should check closure operator', () => {
      const poset = createPoset([1], [[1, 1]])
      const gc = createGaloisConnection(poset, poset, (x) => x, (x) => x)
      expect(gc && isClosureOperator(gc)).toBe(true)
    })
  })

  describe('Antitone Galois Connections', () => {
    it('should check antitone Galois connection', () => {
      const poset1 = createPoset([1, 2], [[1, 1], [2, 2], [1, 2]])
      const poset2 = createPoset([3, 4], [[3, 3], [4, 4], [3, 4]])
      // Both f and g should be antitone: larger input → smaller output
      const f = (x: number) => x === 1 ? 4 : 3  // 1 < 2, but f(1) > f(2), so antitone
      const g = (x: number) => x === 3 ? 2 : 1  // 3 < 4, but g(3) > g(4), so antitone
      expect(isAntitone(f, poset1, poset2)).toBe(true)
      expect(isAntitone(g, poset2, poset1)).toBe(true)
    })
  })

  describe('Examples', () => {
    it('should create powerset Galois connection', () => {
      const gc = powersetGaloisConnection([1, 2])
      expect(isGaloisConnection(gc.poset1, gc.poset2, gc.f, gc.g)).toBe(true)
    })

    it('should create relation Galois connection', () => {
      const relation: [number, number][] = [[1, 2], [1, 3], [2, 3]]
      const gc = relationGaloisConnection(relation, [1, 2], [2, 3])
      expect(gc.poset1.elements.length).toBe(4) // 2^2 subsets
      expect(gc.poset2.elements.length).toBe(4) // 2^2 subsets
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runGaloisConnectionsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
