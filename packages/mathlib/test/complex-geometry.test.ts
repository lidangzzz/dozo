/**
 * Tests for Complex Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createComplexGeometryEnv,
  complex,
  cAdd,
  cSub,
  cMul,
  cConj,
  cAbs,
  cAbs2,
  cDiv,
  cExp,
  cLog,
  cScale,
  cZero,
  cOne,
  cI,
  isHermitian,
  createComplexManifold,
  createCP1,
  fubiniStudyMetric,
  fubiniStudyPotential,
  kaehlerMetricFromPotential,
  isPositiveDefinite,
  determinant,
  hodgeNumbersTorus,
  hodgeNumbersCPn,
  verifyHodgeSymmetry,
  eulerCharacteristicFromHodge,
  bettiNumbersFromHodge,
  verifyHodgeDecomposition,
  chernClasses,
  chernNumber,
  flatTorusLaplacianSpectrum,
  runComplexGeometryTheorems,
} from '../src/Geometry/ComplexGeometry'

describe('Complex Geometry', () => {
  it('should create environment', () => {
    const env = createComplexGeometryEnv()
    expect(env.has('ComplexManifold')).toBe(true)
    expect(env.has('KaehlerMetric')).toBe(true)
    expect(env.has('HodgeTheory')).toBe(true)
  })

  it('should perform complex arithmetic', () => {
    const a = complex(1, 2)
    const b = complex(3, -1)
    const sum = cAdd(a, b)
    expect(sum.re).toBe(4)
    expect(sum.im).toBe(1)

    const prod = cMul(a, b)
    expect(Math.abs(prod.re - 5)).toBeLessThan(1e-10)
    expect(Math.abs(prod.im - 5)).toBeLessThan(1e-10)

    const diff = cSub(b, a)
    expect(diff.re).toBe(2)
    expect(diff.im).toBe(-3)
  })

  it('should satisfy z * conj(z) = |z|^2', () => {
    const z = complex(3, 4)
    const conj = cConj(z)
    expect(conj.re).toBe(3)
    expect(conj.im).toBe(-4)

    const prod = cMul(z, conj)
    expect(Math.abs(prod.re - 25)).toBeLessThan(1e-10)
    expect(Math.abs(prod.im)).toBeLessThan(1e-10)
  })

  it('should compute complex absolute value and squared', () => {
    const z = complex(3, 4)
    expect(Math.abs(cAbs(z) - 5)).toBeLessThan(1e-10)
    expect(cAbs2(z)).toBe(25)
  })

  it('should perform complex division', () => {
    const a = complex(1, 1)
    const b = complex(1, -1)
    const quot = cDiv(a, b)
    expect(Math.abs(quot.re)).toBeLessThan(1e-10)
    expect(Math.abs(quot.im - 1)).toBeLessThan(1e-10)
  })

  it('should compute complex exponential and logarithm', () => {
    const z = complex(0, Math.PI)
    const e = cExp(z)
    expect(Math.abs(e.re + 1)).toBeLessThan(1e-10)
    expect(Math.abs(e.im)).toBeLessThan(1e-10)
  })

  it('should define complex constants', () => {
    expect(cZero.re).toBe(0)
    expect(cZero.im).toBe(0)
    expect(cOne.re).toBe(1)
    expect(cOne.im).toBe(0)
    expect(cI.re).toBe(0)
    expect(cI.im).toBe(1)
  })

  it('should scale complex numbers', () => {
    const z = complex(1, 2)
    const s = cScale(3, z)
    expect(s.re).toBe(3)
    expect(s.im).toBe(6)
  })

  it('should create complex manifolds', () => {
    const chart1 = [complex(0, 0), complex(1, 0), complex(0, 1)]
    const m = createComplexManifold(1, [chart1])
    expect(m.dim).toBe(1)
    expect(m.charts.length).toBe(1)
  })

  it('should create CP^1', () => {
    const cp1 = createCP1(50)
    expect(cp1.dim).toBe(1)
    expect(cp1.charts.length).toBe(1)
    expect(cp1.charts[0].length).toBe(50)
  })

  it('should compute Fubini-Study potential', () => {
    expect(fubiniStudyPotential(complex(0, 0))).toBeCloseTo(0)
    expect(fubiniStudyPotential(complex(1, 0))).toBeCloseTo(Math.log(2))
  })

  it('should produce positive definite Fubini-Study metric', () => {
    const metric = fubiniStudyMetric()
    for (const z of [complex(0, 0), complex(1, 0), complex(1, 1)]) {
      const g = metric.metricTensor(z)
      expect(isPositiveDefinite(g)).toBe(true)
    }
  })

  it('should have Fubini-Study metric equal 1 at origin', () => {
    const metric = fubiniStudyMetric()
    const g = metric.metricTensor(complex(0, 0))
    expect(Math.abs(g[0][0] - 1)).toBeLessThan(0.01)
  })

  it('should check Hermitian matrices', () => {
    const hermitian = [
      [{ re: 2, im: 0 }, { re: 1, im: 1 }],
      [{ re: 1, im: -1 }, { re: 3, im: 0 }],
    ]
    expect(isHermitian(hermitian)).toBe(true)

    const notHermitian = [
      [{ re: 1, im: 1 }, { re: 0, im: 0 }],
      [{ re: 0, im: 0 }, { re: 1, im: 1 }],
    ]
    expect(isHermitian(notHermitian)).toBe(false)
  })

  it('should compute determinants', () => {
    expect(Math.abs(determinant([[2, 1], [1, 3]]) - 5)).toBeLessThan(1e-10)
    expect(Math.abs(determinant([[1, 2, 3], [0, 1, 4], [5, 6, 0]]) - 1)).toBeLessThan(1e-10)
  })

  it('should check positive definiteness', () => {
    expect(isPositiveDefinite([[2, 0], [0, 3]])).toBe(true)
    expect(isPositiveDefinite([[-1, 0], [0, -2]])).toBe(false)
    expect(isPositiveDefinite([[1, 1], [1, 1]])).toBe(false)
  })

  it('should compute Hodge numbers for CP^n', () => {
    const h1 = hodgeNumbersCPn(1)
    expect(h1[0][0]).toBe(1)
    expect(h1[1][1]).toBe(1)
    expect(h1[0][1]).toBe(0)
    expect(h1[1][0]).toBe(0)

    const h2 = hodgeNumbersCPn(2)
    expect(h2[0][0]).toBe(1)
    expect(h2[1][1]).toBe(1)
    expect(h2[2][2]).toBe(1)
    expect(h2[0][1]).toBe(0)
  })

  it('should compute Hodge numbers for complex torus', () => {
    const h = hodgeNumbersTorus(2)
    expect(h[0][0]).toBe(1)
    expect(h[1][0]).toBe(2)
    expect(h[1][1]).toBe(4)
  })

  it('should verify Hodge symmetry', () => {
    expect(verifyHodgeSymmetry(hodgeNumbersCPn(1), 1)).toBe(true)
    expect(verifyHodgeSymmetry(hodgeNumbersTorus(2), 2)).toBe(true)
  })

  it('should compute Euler characteristic from Hodge numbers', () => {
    // CP^1: chi = 2
    expect(eulerCharacteristicFromHodge(hodgeNumbersCPn(1))).toBe(2)
    // CP^2: chi = 3
    expect(eulerCharacteristicFromHodge(hodgeNumbersCPn(2))).toBe(3)
  })

  it('should verify Hodge decomposition', () => {
    expect(verifyHodgeDecomposition(hodgeNumbersTorus(2), 2)).toBe(true)
  })

  it('should compute Betti numbers from Hodge numbers', () => {
    const h = hodgeNumbersCPn(1)
    const betti = bettiNumbersFromHodge(h, 1)
    expect(betti[0]).toBe(1)
    expect(betti[2]).toBe(1)
  })

  it('should compute Chern classes', () => {
    const g = [[1, 0], [0, 1]]
    const classes = chernClasses(g, 2)
    expect(classes[0]).toBe(1) // c_0 = 1
  })

  it('should compute flat torus Laplacian spectrum', () => {
    const spectrum = flatTorusLaplacianSpectrum(1, 10)
    expect(spectrum[0]).toBe(0)
    expect(spectrum.length).toBeGreaterThan(1)
  })

  it('should pass all complex geometry theorem tests', () => {
    const results = runComplexGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
