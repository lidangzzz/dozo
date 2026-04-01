/**
 * Tests for Spectral Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createSpectralTheoryEnv,
  spectralRadius,
  powerIteration,
  spectralDecomposition,
  rayleighQuotient,
  gershgorinCircles,
  isHermitian,
  runSpectralTheoryTheorems,
} from '../src/Analysis/SpectralTheory'

const EPS = 1e-6

describe('Spectral Theory', () => {
  it('should create environment', () => {
    const env = createSpectralTheoryEnv()
    expect(env.has('SpectralMeasure')).toBe(true)
    expect(env.has('Eigenvalue')).toBe(true)
    expect(env.has('SpectralDecomposition')).toBe(true)
  })

  it('should compute spectral radius of identity', () => {
    expect(spectralRadius([[1, 0], [0, 1]])).toBeCloseTo(1, 8)
  })

  it('should compute spectral radius of triangular matrix', () => {
    // [[2, 1], [0, 3]] has eigenvalues 2 and 3
    expect(spectralRadius([[2, 1], [0, 3]])).toBeCloseTo(3, 8)
  })

  it('should find dominant eigenvalue via power iteration', () => {
    // [[2, 1], [1, 2]] has eigenvalues 3 and 1
    const eig = powerIteration([[2, 1], [1, 2]], 100)
    expect(eig).toBeCloseTo(3, 1)
  })

  it('should compute spectral decomposition', () => {
    const M = [[1, 0], [0, 2]]
    const decomp = spectralDecomposition(M)
    expect(decomp.eigenvalues.length).toBe(2)
    expect(decomp.eigenvectors.length).toBe(2)
  })

  it('should compute Rayleigh quotient', () => {
    const M = [[2, 0], [0, 5]]
    const v = [0, 1] // eigenvector for eigenvalue 5
    expect(rayleighQuotient(M, v)).toBeCloseTo(5, 10)
  })

  it('should bound Rayleigh quotient by eigenvalues', () => {
    const M = [[2, 0], [0, 5]]
    const v = [1, 1]
    const rq = rayleighQuotient(M, v)
    expect(rq).toBeGreaterThanOrEqual(2 - EPS)
    expect(rq).toBeLessThanOrEqual(5 + EPS)
  })

  it('should compute Gershgorin circles', () => {
    const M = [[4, 1], [1, 2]]
    const circles = gershgorinCircles(M)
    expect(circles.length).toBe(2)
    expect(circles[0].center).toBeCloseTo(4, 10)
    expect(circles[0].radius).toBeCloseTo(1, 10)
    expect(circles[1].center).toBeCloseTo(2, 10)
    expect(circles[1].radius).toBeCloseTo(1, 10)
  })

  it('should detect Gershgorin circles contain eigenvalues', () => {
    const M = [[4, 1], [1, 2]]
    const circles = gershgorinCircles(M)
    // Eigenvalues: (6 +/- sqrt(4+4))/2 = (6 +/- 2sqrt(2))/2 = 3 +/- sqrt(2)
    const eig1 = 3 + Math.sqrt(2)
    const eig2 = 3 - Math.sqrt(2)
    const contained1 = circles.some(c => Math.abs(eig1 - c.center) <= c.radius + EPS)
    const contained2 = circles.some(c => Math.abs(eig2 - c.center) <= c.radius + EPS)
    expect(contained1).toBe(true)
    expect(contained2).toBe(true)
  })

  it('should detect symmetric matrices', () => {
    expect(isHermitian([[1, 2], [2, 3]])).toBe(true)
    expect(isHermitian([[1, 0, 0], [0, 2, 0], [0, 0, 3]])).toBe(true)
  })

  it('should detect non-symmetric matrices', () => {
    expect(isHermitian([[1, 2], [3, 4]])).toBe(false)
  })

  it('should pass all spectral theory theorem tests', () => {
    const results = runSpectralTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
