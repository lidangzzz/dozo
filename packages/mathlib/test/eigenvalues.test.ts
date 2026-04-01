/**
 * Tests for Eigenvalues (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createEigenvalueEnv,
  dominantEigenvalue,
  eigenvalues2x2,
  eigenvector,
  qrDecomposition,
  allEigenvalues,
  characteristicPolynomial2x2,
  spectralRadius,
  conditionNumber,
  powerMethod,
  runEigenvalueTheorems
} from '../src/LinearAlgebra/Eigenvalues'

describe('Eigenvalues', () => {
  it('should create environment', () => {
    const env = createEigenvalueEnv()
    expect(env.has('Eigenvalue')).toBe(true)
    expect(env.has('Eigenvector')).toBe(true)
    expect(env.has('Diagonalizable')).toBe(true)
  })

  it('should compute dominant eigenvalue', () => {
    const A = [[2, 1], [1, 1]]
    const lambda = dominantEigenvalue(A, 50)
    // Eigenvalues of [[2,1],[1,1]] are (3±√5)/2 ≈ 2.618 and 0.382
    expect(Math.abs(lambda)).toBeGreaterThan(2)
    expect(Math.abs(lambda)).toBeLessThan(3)
  })

  it('should find 2x2 eigenvalues analytically', () => {
    const A = [[2, 1], [1, 2]]
    const eigs = eigenvalues2x2(A)
    expect(eigs[0]).toBeCloseTo(3)
    expect(eigs[1]).toBeCloseTo(1)
  })

  it('should find characteristic polynomial', () => {
    const A = [[2, 1], [1, 2]]
    const poly = characteristicPolynomial2x2(A)
    // λ² - 4λ + 3
    expect(poly[0]).toBe(1)
    expect(poly[1]).toBe(-4)
    expect(poly[2]).toBe(3)
  })

  it('should compute spectral radius', () => {
    const A = [[4, 1], [2, 3]]
    const sr = spectralRadius(A)
    expect(sr).toBeGreaterThan(0)
  })

  it('should compute condition number', () => {
    const A = [[2, 1], [1, 2]]
    const cn = conditionNumber(A)
    expect(cn).toBeGreaterThan(0)
    expect(cn).toBeLessThan(100)
  })

  it('should compute power method', () => {
    const A = [[2, 0], [0, 3]]
    const v = powerMethod(A, 50)
    expect(v.length).toBe(2)
    expect(v.some(x => Math.abs(x) > 0.1)).toBe(true)
  })

  it('should perform QR decomposition', () => {
    const A = [[1, 2], [3, 4]]
    const { Q, R } = qrDecomposition(A)
    expect(Q.length).toBe(2)
    expect(R.length).toBe(2)
    expect(R[0][0]).toBeGreaterThan(0)
  })

  it('should find all eigenvalues via QR iteration', () => {
    const A = [[2, 0], [0, 3]]
    const eigs = allEigenvalues(A, 20)
    expect(eigs.length).toBe(2)
    // Should be close to 2 and 3
    const sorted = eigs.map(Math.abs).sort((a, b) => b - a)
    expect(sorted[0]).toBeGreaterThan(1)
  })

  it('should pass all eigenvalue theorem tests', () => {
    const results = runEigenvalueTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
