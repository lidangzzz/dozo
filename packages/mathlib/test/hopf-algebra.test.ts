/**
 * Tests for Hopf Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createHopfAlgebraEnv,
  groupHopfAlgebra,
  universalEnvelopingHopf,
  runHopfAlgebraTheorems
} from '../src/Algebra/HopfAlgebra'

describe('Hopf Algebra', () => {
  it('should create environment', () => {
    const env = createHopfAlgebraEnv()
    expect(env.has('HopfAlgebra')).toBe(true)
    expect(env.has('Coalgebra')).toBe(true)
    expect(env.has('Bialgebra')).toBe(true)
    expect(env.has('Antipode')).toBe(true)
  })

  describe('Z/2 Group Hopf Algebra', () => {
    const Z2 = groupHopfAlgebra(
      [0, 1],
      (a, b) => (a + b) % 2,
      (a) => (2 - a) % 2
    )

    it('should have dimension 2', () => {
      expect(Z2.dimension).toBe(2)
    })

    it('should compute counit of identity', () => {
      const e: number[] = [1, 0]
      expect(Z2.counit(e)).toBe(1)
    })

    it('should compute counit of generator', () => {
      const g: number[] = [0, 1]
      // ε(Σ a_g · g) = Σ a_g, so ε(g) = 0 + 1 = 1
      expect(Z2.counit(g)).toBe(1)
    })

    it('should compute antipode of identity (self-inverse)', () => {
      const e: number[] = [1, 0]
      const S_e = Z2.antipode(e)
      expect(S_e[0]).toBeCloseTo(1, 10)
      expect(S_e[1]).toBeCloseTo(0, 10)
    })

    it('should compute antipode of generator (involution in Z/2)', () => {
      const g: number[] = [0, 1]
      const S_g = Z2.antipode(g)
      // In Z/2, g^{-1} = g
      expect(S_g[0]).toBeCloseTo(0, 10)
      expect(S_g[1]).toBeCloseTo(1, 10)
    })

    it('should compute multiplication g * g = e', () => {
      const g: number[] = [0, 1]
      const gg = Z2.multiplication(g, g)
      expect(gg[0]).toBeCloseTo(1, 10) // g*g = e
      expect(gg[1]).toBeCloseTo(0, 10)
    })
  })

  describe('Z/3 Group Hopf Algebra', () => {
    const Z3 = groupHopfAlgebra(
      [0, 1, 2],
      (a, b) => (a + b) % 3,
      (a) => (3 - a) % 3
    )

    it('should have dimension 3', () => {
      expect(Z3.dimension).toBe(3)
    })

    it('should compute antipode of generator (1 -> 2)', () => {
      const g: number[] = [0, 1, 0]
      const S_g = Z3.antipode(g)
      // S(1) = 2 in Z/3
      expect(S_g[2]).toBeCloseTo(1, 10)
    })
  })

  describe('Universal Enveloping Hopf U(sl_2)', () => {
    const Usl2 = universalEnvelopingHopf(3)

    it('should have dimension 3', () => {
      expect(Usl2.dimension).toBe(3)
    })

    it('should compute antipode S(h) = -h', () => {
      const h: number[] = [0, 0, 1]
      const S_h = Usl2.antipode(h)
      expect(S_h[2]).toBeCloseTo(-1, 10)
    })
  })

  it('should pass all Hopf algebra theorem tests', () => {
    const results = runHopfAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
