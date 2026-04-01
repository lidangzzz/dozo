/**
 * Tests for Legendre Symbol and Quadratic Reciprocity (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLegendreEnv,
  isQuadraticResidue,
  legendreSymbol,
  eulerCriterion,
  jacobiSymbol,
  quadraticReciprocity,
  wilsonTheorem,
  fermatLittleTheorem,
  runLegendreTheorems
} from '../src/NumberTheory/LegendreSymbol'

describe('Legendre Symbol and Quadratic Reciprocity', () => {
  it('should create environment', () => {
    const env = createLegendreEnv()
    expect(env.has('LegendreSymbol')).toBe(true)
    expect(env.has('QuadraticResidue')).toBe(true)
  })

  it('should detect quadratic residues', () => {
    // 1 is always a quadratic residue
    expect(isQuadraticResidue(1, 7)).toBe(true)
    // 2 is a quadratic residue mod 7: 3² = 9 ≡ 2 (mod 7)
    expect(isQuadraticResidue(2, 7)).toBe(true)
    // 3 is not a quadratic residue mod 7
    expect(isQuadraticResidue(3, 7)).toBe(false)
  })

  it('should compute Legendre symbol', () => {
    // (1/p) = 1 for any prime p
    expect(legendreSymbol(1, 7)).toBe(1)
    // (2/7) = 1 (since 2 is QR mod 7)
    expect(legendreSymbol(2, 7)).toBe(1)
    // (3/7) = -1 (since 3 is not QR mod 7)
    expect(legendreSymbol(3, 7)).toBe(-1)
    // (0/p) = 0
    expect(legendreSymbol(0, 7)).toBe(0)
  })

  it('should satisfy Euler criterion', () => {
    // Euler's criterion: a^((p-1)/2) ≡ (a/p) (mod p)
    expect(eulerCriterion(2, 7)).toBe(legendreSymbol(2, 7))
    expect(eulerCriterion(3, 7)).toBe(legendreSymbol(3, 7))
    expect(eulerCriterion(5, 11)).toBe(legendreSymbol(5, 11))
  })

  it('should compute Jacobi symbol', () => {
    // Jacobi symbol extends Legendre to composite denominators
    expect(jacobiSymbol(2, 15)).toBe(1)
    expect(jacobiSymbol(3, 5)).toBe(-1)
  })

  it('should satisfy quadratic reciprocity', () => {
    // For distinct odd primes p and q:
    // (p/q) * (q/p) = (-1)^((p-1)(q-1)/4)
    expect(quadraticReciprocity(5, 7)).toBe(true)
    expect(quadraticReciprocity(3, 11)).toBe(true)
  })

  it('should satisfy Wilson theorem', () => {
    // Wilson's theorem: (p-1)! ≡ -1 (mod p) iff p is prime
    expect(wilsonTheorem(5)).toBe(true)
    expect(wilsonTheorem(7)).toBe(true)
    expect(wilsonTheorem(11)).toBe(true)
    // Should be false for composite
    expect(wilsonTheorem(4)).toBe(false)
  })

  it('should satisfy Fermat little theorem', () => {
    // Fermat's little theorem: a^(p-1) ≡ 1 (mod p)
    expect(fermatLittleTheorem(2, 5)).toBe(true)
    expect(fermatLittleTheorem(3, 7)).toBe(true)
    expect(fermatLittleTheorem(2, 11)).toBe(true)
  })

  it('should pass all Legendre theorem tests', () => {
    const results = runLegendreTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
