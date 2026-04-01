/**
 * Tests for Class Field Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createClassFieldTheoryEnv,
  legendreSymbol,
  classNumber,
  isClassNumberOne,
  isHeegnerNumber,
  artinMapQuadratic,
  quadraticReciprocityViaArtin,
  eulerTotient,
  rayClassGroupSize,
  hilbertNormResidue,
  hilbertClassFieldDegree,
  hilbertClassFieldTrivial,
  hilbertReciprocityProduct,
  runClassFieldTheoryTheorems
} from '../src/NumberTheory/ClassFieldTheory'

describe('Class Field Theory', () => {
  it('should create environment', () => {
    const env = createClassFieldTheoryEnv()
    expect(env.has('HilbertClassField')).toBe(true)
    expect(env.has('ArtinMap')).toBe(true)
    expect(env.has('ClassGroup')).toBe(true)
    expect(env.has('RayClassGroup')).toBe(true)
    expect(env.has('NormResidueSymbol')).toBe(true)
  })

  it('should compute class numbers for imaginary quadratic fields', () => {
    // Heegner numbers have class number 1
    expect(classNumber(-1)).toBe(1)
    expect(classNumber(-2)).toBe(1)
    expect(classNumber(-3)).toBe(1)
    expect(classNumber(-7)).toBe(1)
    expect(classNumber(-11)).toBe(1)
    expect(classNumber(-19)).toBe(1)
    // Non-Heegner
    expect(classNumber(-5)).toBe(2)
    expect(classNumber(-23)).toBe(3)
  })

  it('should detect Heegner numbers', () => {
    expect(isHeegnerNumber(-1)).toBe(true)
    expect(isHeegnerNumber(-2)).toBe(true)
    expect(isHeegnerNumber(-163)).toBe(true)
    expect(isHeegnerNumber(-5)).toBe(false)
    expect(isHeegnerNumber(-6)).toBe(false)
  })

  it('should detect class number one fields', () => {
    expect(isClassNumberOne(-1)).toBe(true)
    expect(isClassNumberOne(-3)).toBe(true)
    expect(isClassNumberOne(-5)).toBe(false)
  })

  it('should compute Artin map for quadratic fields', () => {
    // Artin map for Q(sqrt(5)): Frobenius at p is (5/p)
    expect(artinMapQuadratic(3, 5)).toBe(legendreSymbol(5, 3))
    expect(artinMapQuadratic(7, 5)).toBe(legendreSymbol(5, 7))
    // Artin map for Q(sqrt(7)): Frobenius at p is (7/p)
    expect(artinMapQuadratic(5, 7)).toBe(legendreSymbol(7, 5))
  })

  it('should verify quadratic reciprocity via Artin map', () => {
    expect(quadraticReciprocityViaArtin(5, 7)).toBe(true)
    expect(quadraticReciprocityViaArtin(3, 11)).toBe(true)
    expect(quadraticReciprocityViaArtin(7, 13)).toBe(true)
    expect(quadraticReciprocityViaArtin(11, 13)).toBe(true)
    expect(quadraticReciprocityViaArtin(3, 7)).toBe(true)
    expect(quadraticReciprocityViaArtin(5, 11)).toBe(true)
  })

  it('should compute Hilbert class field degree', () => {
    // Degree equals class number
    expect(hilbertClassFieldDegree(-1)).toBe(1)
    expect(hilbertClassFieldDegree(-5)).toBe(2)
    expect(hilbertClassFieldDegree(-23)).toBe(3)
  })

  it('should identify trivial Hilbert class field', () => {
    expect(hilbertClassFieldTrivial(-1)).toBe(true)
    expect(hilbertClassFieldTrivial(-7)).toBe(true)
    expect(hilbertClassFieldTrivial(-5)).toBe(false)
  })

  it('should compute Euler totient', () => {
    expect(eulerTotient(1)).toBe(1)
    expect(eulerTotient(7)).toBe(6)
    expect(eulerTotient(12)).toBe(4)
    expect(eulerTotient(15)).toBe(8)
    expect(eulerTotient(10)).toBe(4)
  })

  it('should compute ray class group size', () => {
    // ray class group size = phi(modulus)
    expect(rayClassGroupSize(7)).toBe(6)
    expect(rayClassGroupSize(8)).toBe(4)
    expect(rayClassGroupSize(12)).toBe(4)
  })

  it('should compute norm residue symbol', () => {
    // (a,b)_p should be +/- 1 or 0
    const result = hilbertNormResidue(2, 3, 5)
    expect(Math.abs(result)).toBeLessThanOrEqual(1)
  })

  it('should verify Hilbert reciprocity product', () => {
    // Product of (a,b)_p over all primes should be 1
    expect(hilbertReciprocityProduct(2, 3)).toBe(true)
    expect(hilbertReciprocityProduct(3, 5)).toBe(true)
    expect(hilbertReciprocityProduct(2, -1)).toBe(true)
  })

  it('should pass all class field theory theorem tests', () => {
    const results = runClassFieldTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
