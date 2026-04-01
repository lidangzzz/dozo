/**
 * Tests for Operator Algebras (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createOperatorAlgebrasEnv,
  matMul,
  matAdd,
  matScale,
  matTranspose,
  matConjugateTranspose,
  matIdentity,
  matTrace,
  frobeniusNorm,
  operatorNorm,
  verifyCStarIdentity,
  verifyInvolution,
  verifyAntiMultiplicative,
  isPositiveSemiDefinite,
  positiveElement,
  eigenvalues2x2,
  spectralRadius,
  functionalCalculus,
  runOperatorAlgebrasTheorems
} from '../src/Analysis/OperatorAlgebras'

describe('Operator Algebras', () => {
  it('should create environment', () => {
    const env = createOperatorAlgebrasEnv()
    expect(env.has('CStarAlgebra')).toBe(true)
    expect(env.has('VonNeumannAlgebra')).toBe(true)
    expect(env.has('HilbertSpace')).toBe(true)
  })

  describe('Matrix Operations', () => {
    it('should multiply matrices', () => {
      const A = [[1, 2], [3, 4]]
      const B = [[5, 6], [7, 8]]
      const AB = matMul(A, B)
      expect(AB[0][0]).toBe(19)
      expect(AB[0][1]).toBe(22)
      expect(AB[1][0]).toBe(43)
      expect(AB[1][1]).toBe(50)
    })

    it('should add matrices', () => {
      const A = [[1, 2], [3, 4]]
      const B = [[5, 6], [7, 8]]
      const sum = matAdd(A, B)
      expect(sum[0][0]).toBe(6)
      expect(sum[1][1]).toBe(12)
    })

    it('should scale matrices', () => {
      const A = [[1, 2], [3, 4]]
      const scaled = matScale(2, A)
      expect(scaled[0][0]).toBe(2)
      expect(scaled[1][1]).toBe(8)
    })

    it('should compute transpose', () => {
      const A = [[1, 2], [3, 4]]
      const At = matTranspose(A)
      expect(At[0][1]).toBe(3)
      expect(At[1][0]).toBe(2)
    })

    it('should compute identity', () => {
      const I = matIdentity(3)
      expect(matTrace(I)).toBe(3)
    })
  })

  describe('Norms', () => {
    it('should compute Frobenius norm', () => {
      const A = [[3, 4], [0, 0]]
      expect(frobeniusNorm(A)).toBe(5)
    })

    it('should compute operator norm for diagonal', () => {
      const A = [[3, 0], [0, 4]]
      expect(operatorNorm(A)).toBeCloseTo(4, 1)
    })
  })

  describe('C*-Algebra Axioms', () => {
    it('should verify involution', () => {
      const A = [[1, 2], [3, 4]]
      expect(verifyInvolution(A)).toBe(true)
    })

    it('should verify anti-multiplicative', () => {
      const A = [[1, 2], [3, 4]]
      const B = [[5, 6], [7, 8]]
      expect(verifyAntiMultiplicative(A, B)).toBe(true)
    })

    it('should verify C*-identity', () => {
      const A = [[1, 2], [3, 4]]
      expect(verifyCStarIdentity(A)).toBe(true)
    })
  })

  describe('Positive Elements', () => {
    it('should create positive element', () => {
      const A = [[1, 2], [3, 4]]
      const AsA = positiveElement(A)
      expect(isPositiveSemiDefinite(AsA)).toBe(true)
    })

    it('should detect PSD matrix', () => {
      const PSD = [[2, 1], [1, 2]]
      expect(isPositiveSemiDefinite(PSD)).toBe(true)
    })
  })

  describe('Spectrum', () => {
    it('should compute eigenvalues of 2x2', () => {
      const A = [[2, 1], [1, 2]]
      const eigs = eigenvalues2x2(A)
      expect(eigs[0]).toBeCloseTo(3, 8)
      expect(eigs[1]).toBeCloseTo(1, 8)
    })

    it('should compute spectral radius', () => {
      const A = [[2, 1], [1, 2]]
      expect(spectralRadius(A)).toBeCloseTo(3, 8)
    })
  })

  describe('Functional Calculus', () => {
    it('should apply sqrt to identity', () => {
      const I = [[1, 0], [0, 1]]
      const sqrtI = functionalCalculus(I, Math.sqrt)
      expect(sqrtI[0][0]).toBeCloseTo(1, 8)
      expect(sqrtI[1][1]).toBeCloseTo(1, 8)
    })
  })

  it('should pass all operator algebras theorem tests', () => {
    const results = runOperatorAlgebrasTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
