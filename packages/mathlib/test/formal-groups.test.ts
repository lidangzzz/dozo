/**
 * Tests for Formal Groups (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFormalGroupsEnv,
  additiveFormalGroupLaw,
  multiplicativeFormalGroupLaw,
  customFormalGroupLaw,
  lubinTateFormalGroupLaw,
  verifyIdentity,
  verifyCommutativity,
  verifyAssociativity,
  verifyInverse,
  verifyHomomorphism,
  formalLogarithm,
  formalGroupHeight,
  runFormalGroupsTheorems
} from '../src/Algebra/FormalGroups'

describe('Formal Groups', () => {
  it('should create environment', () => {
    const env = createFormalGroupsEnv()
    expect(env.has('FormalGroupLaw')).toBe(true)
    expect(env.has('LazardRing')).toBe(true)
    expect(env.has('HondaGroup')).toBe(true)
  })

  describe('Additive Formal Group Law', () => {
    const Ga = additiveFormalGroupLaw()

    it('should satisfy identity', () => {
      expect(verifyIdentity(Ga)).toBe(true)
    })

    it('should be commutative', () => {
      expect(verifyCommutativity(Ga)).toBe(true)
    })

    it('should be associative', () => {
      expect(verifyAssociativity(Ga)).toBe(true)
    })

    it('should have inverses', () => {
      expect(verifyInverse(Ga)).toBe(true)
    })

    it('should compute F(x, y) = x + y', () => {
      expect(Ga.compute(3, 5)).toBe(8)
    })
  })

  describe('Multiplicative Formal Group Law', () => {
    const Gm = multiplicativeFormalGroupLaw()

    it('should satisfy identity', () => {
      expect(verifyIdentity(Gm)).toBe(true)
    })

    it('should be commutative', () => {
      expect(verifyCommutativity(Gm)).toBe(true)
    })

    it('should be associative', () => {
      expect(verifyAssociativity(Gm)).toBe(true)
    })

    it('should have inverses', () => {
      expect(verifyInverse(Gm)).toBe(true)
    })

    it('should compute F(x, y) = x + y + xy', () => {
      expect(Gm.compute(2, 3)).toBe(2 + 3 + 6) // = 11
    })
  })

  describe('Custom Formal Group Law', () => {
    it('should create custom law with coefficient', () => {
      const F = customFormalGroupLaw([2])
      expect(verifyIdentity(F)).toBe(true)
      expect(verifyCommutativity(F)).toBe(true)
    })
  })

  describe('Homomorphisms', () => {
    it('should verify identity is homomorphism', () => {
      const Ga = additiveFormalGroupLaw()
      expect(verifyHomomorphism(Ga, Ga, x => x)).toBe(true)
    })

    it('should verify doubling is homomorphism for additive', () => {
      const Ga = additiveFormalGroupLaw()
      expect(verifyHomomorphism(Ga, Ga, x => 2 * x)).toBe(true)
    })
  })

  describe('Formal Logarithm', () => {
    it('should compute logarithm for additive group', () => {
      const Ga = additiveFormalGroupLaw()
      expect(formalLogarithm(Ga, 5)).toBe(5)
    })

    it('should compute logarithm for multiplicative group', () => {
      const Gm = multiplicativeFormalGroupLaw()
      const log = formalLogarithm(Gm, 0.5)
      expect(typeof log).toBe('number')
    })
  })

  describe('Height', () => {
    it('should compute height of additive group', () => {
      const Ga = additiveFormalGroupLaw()
      expect(formalGroupHeight(Ga, 2)).toBe(1)
    })

    it('should compute height of multiplicative group', () => {
      const Gm = multiplicativeFormalGroupLaw()
      expect(formalGroupHeight(Gm, 2)).toBe(1)
    })
  })

  describe('Lubin-Tate Formal Group', () => {
    it('should satisfy axioms', () => {
      const LT = lubinTateFormalGroupLaw()
      expect(verifyIdentity(LT)).toBe(true)
      expect(verifyAssociativity(LT)).toBe(true)
    })
  })

  it('should pass all formal groups theorem tests', () => {
    const results = runFormalGroupsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
