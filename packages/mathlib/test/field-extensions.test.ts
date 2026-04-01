/**
 * Tests for Field Extensions and Galois Theory Computations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createFieldExtensionsEnv,
  fieldExtension,
  extensionDegree,
  minimalPolynomial,
  isAlgebraic,
  isTranscendental,
  fieldAdjoin,
  splittingField,
  galoisGroup,
  isGaloisExtension,
  fixedField,
  fundamentalTheoremGalois,
  fieldAutomorphisms,
  isSeparable,
  isNormalExtension,
  primitiveElement,
  runFieldExtensionsTheorems,
} from '../src/Algebra/FieldExtensions.js'

describe('Field Extensions', () => {
  it('should create environment with field extension definitions', () => {
    const env = createFieldExtensionsEnv()
    expect(env.has('BaseField')).toBe(true)
    expect(env.has('ExtendedField')).toBe(true)
    expect(env.has('ExtensionDegree')).toBe(true)
    expect(env.has('GaloisGroup')).toBe(true)
    expect(env.has('MinimalPolynomial')).toBe(true)
  })

  // --- Field Extension creation ---
  describe('field extension creation', () => {
    it('should create extension with correct degree', () => {
      const ext = fieldExtension(5, [1, 0, 1]) // x^2 + 1 over F_5
      expect(extensionDegree(ext)).toBe(2)
    })

    it('should create degree 1 extension for linear polynomial', () => {
      const ext = fieldExtension(3, [2, 1]) // x + 2 over F_3
      expect(extensionDegree(ext)).toBe(1)
    })

    it('should create degree 3 extension', () => {
      const ext = fieldExtension(2, [1, 1, 0, 1]) // x^3 + x + 1 over F_2
      expect(extensionDegree(ext)).toBe(3)
    })
  })

  // --- Algebraic / Transcendental ---
  describe('algebraic and transcendental', () => {
    const ext = fieldExtension(5, [1, 0, 1])

    it('should report elements as algebraic in finite extension', () => {
      expect(isAlgebraic([1, 0], ext)).toBe(true)
      expect(isAlgebraic([0, 1], ext)).toBe(true)
      expect(isAlgebraic([3, 2], ext)).toBe(true)
    })

    it('should report no elements as transcendental in finite extension', () => {
      expect(isTranscendental([1, 0], ext)).toBe(false)
      expect(isTranscendental([0, 1], ext)).toBe(false)
    })
  })

  // --- Field Adjoin ---
  describe('field adjoin', () => {
    it('should create extension by adjoining a root', () => {
      const ext = fieldAdjoin(7, [1, 0, 1]) // F_7[alpha] where alpha^2 = -1
      expect(extensionDegree(ext)).toBe(2)
    })

    it('should create trivial extension for degree 1', () => {
      const ext = fieldAdjoin(5, [3, 1]) // F_5[alpha] where alpha = -3
      expect(extensionDegree(ext)).toBe(1)
    })
  })

  // --- Minimal Polynomial ---
  describe('minimal polynomial', () => {
    it('should return non-zero polynomial for element in extension', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const minPoly = minimalPolynomial([1, 0], ext)
      expect(minPoly.some(c => c !== 0)).toBe(true)
    })

    it('should return non-zero polynomial for another element', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const minPoly = minimalPolynomial([0, 1], ext)
      expect(minPoly.some(c => c !== 0)).toBe(true)
    })
  })

  // --- Splitting Field ---
  describe('splitting field', () => {
    it('should create a splitting field', () => {
      const sf = splittingField([1, 0, 1], 5) // x^2 + 1 over F_5
      expect(sf.degree).toBeGreaterThanOrEqual(1)
      expect(sf.basePrime).toBe(5)
    })

    it('should create splitting field for linear polynomial', () => {
      const sf = splittingField([2, 1], 3) // x + 2 over F_3
      expect(sf.degree).toBeGreaterThanOrEqual(1)
    })
  })

  // --- Galois Extension Properties ---
  describe('Galois extension properties', () => {
    const ext = fieldExtension(5, [1, 0, 1])

    it('should confirm finite extension is Galois', () => {
      expect(isGaloisExtension(ext)).toBe(true)
    })

    it('should confirm finite extension is separable', () => {
      expect(isSeparable(ext)).toBe(true)
    })

    it('should confirm finite extension is normal', () => {
      expect(isNormalExtension(ext)).toBe(true)
    })
  })

  // --- Galois Group ---
  describe('Galois group', () => {
    it('should have order 2 for F_{p^2}/F_p', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const gal = galoisGroup(ext)
      expect(gal.length).toBe(2)
    })

    it('should have order 1 for F_p/F_p', () => {
      const ext = fieldExtension(5, [3, 1]) // degree 1
      const gal = galoisGroup(ext)
      expect(gal.length).toBe(1)
    })

    it('should have order 3 for F_{2^3}/F_2', () => {
      const ext = fieldExtension(2, [1, 1, 0, 1]) // x^3 + x + 1 over F_2
      const gal = galoisGroup(ext)
      expect(gal.length).toBe(3)
    })

    it('should include identity permutation', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const gal = galoisGroup(ext)
      // First element should be identity
      const id = gal[0]
      expect(id.every((v, i) => v === i)).toBe(true)
    })
  })

  // --- Field Automorphisms ---
  describe('field automorphisms', () => {
    it('should return same count as Galois group for Galois extensions', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const gal = galoisGroup(ext)
      const autos = fieldAutomorphisms(ext)
      expect(autos.length).toBe(gal.length)
    })
  })

  // --- Fundamental Theorem of Galois Theory ---
  describe('fundamental theorem of Galois theory', () => {
    it('should return correct subgroup count for degree 2 extension', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const ftg = fundamentalTheoremGalois(ext)
      // Divisors of 2: {1, 2}
      expect(ftg.subgroups.length).toBe(2)
      expect(ftg.intermediateDegrees.length).toBe(2)
    })

    it('should return correct subgroup count for degree 3 extension', () => {
      const ext = fieldExtension(2, [1, 1, 0, 1])
      const ftg = fundamentalTheoremGalois(ext)
      // Divisors of 3: {1, 3}
      expect(ftg.subgroups.length).toBe(2)
    })

    it('should include trivial subgroup', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const ftg = fundamentalTheoremGalois(ext)
      // One of the subgroups should be the full group (trivial fixed field = base)
      expect(ftg.subgroups.some(sg => sg.length > 0)).toBe(true)
    })
  })

  // --- Fixed Field ---
  describe('fixed field', () => {
    it('should return elements for trivial subgroup', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const gal = galoisGroup(ext)
      // The identity automorphism should fix all elements
      const fixed = fixedField(ext, [gal[0]])
      expect(fixed.length).toBeGreaterThan(0)
    })
  })

  // --- Primitive Element ---
  describe('primitive element', () => {
    it('should find a primitive element for F_{5^2}', () => {
      const ext = fieldExtension(5, [1, 0, 1])
      const prim = primitiveElement(ext)
      expect(prim.length).toBe(2)
      // Should be non-zero
      expect(prim.some(c => c !== 0)).toBe(true)
    })

    it('should find a primitive element for F_{2^3}', () => {
      const ext = fieldExtension(2, [1, 1, 0, 1])
      const prim = primitiveElement(ext)
      expect(prim.length).toBe(3)
      expect(prim.some(c => c !== 0)).toBe(true)
    })
  })

  // --- Theorems ---
  it('should pass all field extensions theorem tests', () => {
    const results = runFieldExtensionsTheorems()
    expect(results.length).toBeGreaterThanOrEqual(15)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
