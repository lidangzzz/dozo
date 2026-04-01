/**
 * Tests for Manifolds (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createManifoldEnv,
  createChart,
  transitionMap,
  isCompatible,
  tangentVector,
  pushforward,
  jacobian,
  oneForm,
  exteriorDerivative,
  wedgeProduct,
  d2IsZero,
  vectorField,
  lieBracketOfFields,
  flow,
  integrateOneForm,
  stokesTheoremCheck,
  sphereChart,
  torusChart,
  metricTensor,
  christoffelSymbols,
  christoffelSymbolsFromChart,
  sectionalCurvature,
  runManifoldTheorems
} from '../src/Geometry/Manifold'

describe('Manifolds', () => {
  it('should create environment', () => {
    const env = createManifoldEnv()
    expect(env.has('Manifold')).toBe(true)
    expect(env.has('TangentSpace')).toBe(true)
    expect(env.has('DifferentialForm')).toBe(true)
  })

  // --- Charts and Atlases ---

  it('should create charts with round-trip property', () => {
    const chart = createChart(
      (p) => p,
      (x) => x,
      { min: [-1, -1], max: [1, 1] }
    )
    const p = [0.5, -0.3]
    const roundTrip = chart.phiInv(chart.phi(p))
    expect(roundTrip[0]).toBeCloseTo(p[0], 8)
    expect(roundTrip[1]).toBeCloseTo(p[1], 8)
  })

  it('should compute transition maps', () => {
    const idChart = createChart(
      (p) => p,
      (x) => x,
      { min: [-1, -1], max: [1, 1] }
    )
    const swapChart = createChart(
      (p) => [p[1], p[0]],
      (x) => [x[1], x[0]],
      { min: [-1, -1], max: [1, 1] }
    )
    const result = transitionMap(idChart, swapChart, [1, 2])
    // transitionMap = swapChart.phiInv(idChart.phi([1,2])) = swapChart.phiInv([1,2]) = [2,1]
    expect(result[0]).toBeCloseTo(2, 8)
    expect(result[1]).toBeCloseTo(1, 8)
  })

  it('should check chart compatibility', () => {
    const idChart = createChart(
      (p) => p,
      (x) => x,
      { min: [-1, -1], max: [1, 1] }
    )
    const swapChart = createChart(
      (p) => [p[1], p[0]],
      (x) => [x[1], x[0]],
      { min: [-1, -1], max: [1, 1] }
    )
    expect(isCompatible(idChart, swapChart)).toBe(true)
  })

  // --- Tangent Space ---

  it('should compute Jacobian of identity function', () => {
    const J = jacobian((x) => x, [1, 2])
    expect(J.length).toBe(2)
    expect(J[0][0]).toBeCloseTo(1, 6)
    expect(J[0][1]).toBeCloseTo(0, 6)
    expect(J[1][0]).toBeCloseTo(0, 6)
    expect(J[1][1]).toBeCloseTo(1, 6)
  })

  it('should compute Jacobian of non-trivial function', () => {
    // f(x,y) = (x^2, y^2) => J = [[2x, 0], [0, 2y]]
    const J = jacobian((p) => [p[0] * p[0], p[1] * p[1]], [3, 4])
    expect(J[0][0]).toBeCloseTo(6, 4)
    expect(J[0][1]).toBeCloseTo(0, 4)
    expect(J[1][0]).toBeCloseTo(0, 4)
    expect(J[1][1]).toBeCloseTo(8, 4)
  })

  it('should compute pushforward', () => {
    const idChart = createChart(
      (p) => p,
      (x) => x,
      { min: [-1, -1], max: [1, 1] }
    )
    const pf = pushforward(idChart, idChart, [1, 2], [3, 4])
    expect(pf[0]).toBeCloseTo(3, 4)
    expect(pf[1]).toBeCloseTo(4, 4)
  })

  it('should create tangent vectors', () => {
    const chart = createChart(
      (p) => p,
      (x) => x,
      { min: [-1, -1], max: [1, 1] }
    )
    const tv = tangentVector(chart, [0, 0], [1, 0])
    expect(tv.components).toEqual([1, 0])
    expect(tv.point).toEqual([0, 0])
  })

  // --- Differential Forms ---

  it('should compute exterior derivative (curl)', () => {
    // omega = (-y, x, 0) => curl = (0, 0, 2)
    const form = oneForm((p) => [-p[1], p[0], 0])
    const curl = exteriorDerivative(form, [1, 0, 0])
    expect(curl[0]).toBeCloseTo(0, 3)
    expect(curl[1]).toBeCloseTo(0, 3)
    expect(curl[2]).toBeCloseTo(2, 3)
  })

  it('should have zero curl for exact forms', () => {
    // f(x,y,z) = x^2 + yz => df = (2x, z, y), curl(df) = 0
    const exactForm = oneForm((p) => [2 * p[0], p[2], p[1]])
    const curl = exteriorDerivative(exactForm, [1, 2, 3])
    expect(curl[0]).toBeCloseTo(0, 3)
    expect(curl[1]).toBeCloseTo(0, 3)
    expect(curl[2]).toBeCloseTo(0, 3)
  })

  it('should compute wedge product with antisymmetry', () => {
    const alpha = oneForm((p) => [p[0], p[1], p[2]])
    const beta = oneForm((p) => [p[1], -p[0], p[0] * p[1]])
    const wedgeAB = wedgeProduct(alpha, beta, [1, 2, 3])
    const wedgeBA = wedgeProduct(beta, alpha, [1, 2, 3])
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        expect(wedgeAB[i][j]).toBeCloseTo(-wedgeBA[i][j], 8)
      }
    }
  })

  it('should satisfy d^2 = 0', () => {
    const form = oneForm((p) => [p[0] * p[1], p[2] * p[0], p[1] * p[2]])
    expect(d2IsZero(form, [1, 2, 3])).toBe(true)
  })

  // --- Vector Fields ---

  it('should compute Lie bracket of vector fields', () => {
    const vf1 = vectorField((_p) => [1, 0, 0])
    const vf2 = vectorField((_p) => [0, 1, 0])
    // [e1, e2] = 0 for constant vector fields
    const lb = lieBracketOfFields(vf1, vf2, [1, 2, 3])
    expect(lb[0]).toBeCloseTo(0, 3)
    expect(lb[1]).toBeCloseTo(0, 3)
    expect(lb[2]).toBeCloseTo(0, 3)
  })

  it('should have antisymmetric Lie bracket', () => {
    const vf1 = vectorField((p) => [p[1], -p[0], 0])
    const vf2 = vectorField((p) => [0, p[2], -p[1]])
    const lb12 = lieBracketOfFields(vf1, vf2, [1, 2, 3])
    const lb21 = lieBracketOfFields(vf2, vf1, [1, 2, 3])
    expect(lb12[0]).toBeCloseTo(-lb21[0], 3)
    expect(lb12[1]).toBeCloseTo(-lb21[1], 3)
    expect(lb12[2]).toBeCloseTo(-lb21[2], 3)
  })

  it('should compute flow along constant vector field', () => {
    const vf = vectorField((_p) => [1, 0, 0])
    const result = flow(vf, [0, 0, 0], 0.1, 10)
    expect(result[0]).toBeCloseTo(1, 6)
    expect(result[1]).toBeCloseTo(0, 6)
    expect(result[2]).toBeCloseTo(0, 6)
  })

  it('should compute flow along rotating vector field', () => {
    // vf = (-y, x) => circular flow
    const vf = vectorField((p) => [-p[1], p[0]])
    // After 2*pi steps with small dt, should return near starting point
    const dt = 0.001
    const steps = Math.round(2 * Math.PI / dt)
    const result = flow(vf, [1, 0], dt, steps)
    expect(result[0]).toBeCloseTo(1, 1)
    expect(result[1]).toBeCloseTo(0, 1)
  })

  // --- Integration ---

  it('should compute line integral of exact form along closed path as zero', () => {
    const df = oneForm((p) => [2 * p[0], 2 * p[1]])
    const closedPath = [[0, 0], [1, 0], [0, 1], [0, 0]]
    const result = integrateOneForm(df, closedPath)
    expect(result).toBeCloseTo(0, 6)
  })

  it('should satisfy fundamental theorem for line integrals', () => {
    // f(x,y) = x^2 + y^2, df = (2x, 2y)
    const df = oneForm((p) => [2 * p[0], 2 * p[1]])
    const path = [[0, 0], [1, 0], [1, 1]]
    const result = integrateOneForm(df, path)
    // f(1,1) - f(0,0) = 2 - 0 = 2
    expect(result).toBeCloseTo(2, 4)
  })

  it('should check Stokes theorem', () => {
    // Simple square boundary in 2D
    const form = oneForm((p) => [p[1], p[0]])
    const boundary = [[0, 0], [1, 0], [1, 1], [0, 1], [0, 0]]
    const surface = [[0, 0], [1, 0], [1, 1], [0, 1], [0, 0]]
    expect(stokesTheoremCheck(form, boundary, surface)).toBe(true)
  })

  // --- Examples ---

  it('should parametrize S^2 correctly', () => {
    // North pole
    const np = sphereChart(0, 0)
    expect(np[0]).toBeCloseTo(0, 8)
    expect(np[1]).toBeCloseTo(0, 8)
    expect(np[2]).toBeCloseTo(1, 8)

    // Equator at phi=0
    const eq = sphereChart(Math.PI / 2, 0)
    expect(eq[0]).toBeCloseTo(1, 8)
    expect(eq[1]).toBeCloseTo(0, 8)
    expect(eq[2]).toBeCloseTo(0, 8)
  })

  it('should parametrize T^2 correctly', () => {
    // At (0, 0): (R+r, 0, 0) = (3, 0, 0)
    const pt = torusChart(0, 0)
    expect(pt[0]).toBeCloseTo(3, 8)
    expect(pt[1]).toBeCloseTo(0, 8)
    expect(pt[2]).toBeCloseTo(0, 8)
  })

  it('should compute metric tensor for sphere', () => {
    // At theta=pi/2, phi=0: g = [[1, 0], [0, 1]]
    const g = metricTensor(sphereChart, [Math.PI / 2, 0])
    expect(g[0][0]).toBeCloseTo(1, 4)
    expect(g[0][1]).toBeCloseTo(0, 4)
    expect(g[1][0]).toBeCloseTo(0, 4)
    expect(g[1][1]).toBeCloseTo(1, 4)
  })

  it('should compute metric tensor for torus', () => {
    const g = metricTensor(torusChart, [0, 0])
    // At theta=0, phi=0: g_{11} = r^2 = 1, g_{22} = (R+r)^2 = 9
    expect(g[0][0]).toBeCloseTo(1, 4)
    expect(g[0][1]).toBeCloseTo(0, 4)
    expect(g[1][0]).toBeCloseTo(0, 4)
    expect(g[1][1]).toBeCloseTo(9, 4)
  })

  it('should compute Christoffel symbols from chart', () => {
    const gamma = christoffelSymbolsFromChart(sphereChart, [Math.PI / 4, Math.PI / 4])
    expect(gamma.length).toBe(2)
    expect(gamma[0].length).toBe(2)
    expect(gamma[0][0].length).toBe(2)
    // Should have non-zero entries for sphere
    const hasNonZero = gamma.some(layer =>
      layer.some(row => row.some(v => Math.abs(v) > 1e-6))
    )
    expect(hasNonZero).toBe(true)
  })

  it('should compute Christoffel symbols (basic interface)', () => {
    const g = metricTensor(sphereChart, [Math.PI / 4, 0])
    const gamma = christoffelSymbols(g, [Math.PI / 4, 0])
    expect(gamma.length).toBe(2)
    expect(gamma[0].length).toBe(2)
    expect(gamma[0][0].length).toBe(2)
  })

  it('should compute sphere Gaussian curvature as 1', () => {
    const K = sectionalCurvature(sphereChart, [Math.PI / 4, Math.PI / 4], [1, 0], [0, 1])
    expect(K).toBeCloseTo(1, 1)
  })

  it('should compute torus Gaussian curvature', () => {
    // At theta=0: K = cos(0)/(r*(R+r*cos(0))) = 1/(1*3) = 1/3
    const K0 = sectionalCurvature(torusChart, [0, 0], [1, 0], [0, 1])
    expect(K0).toBeCloseTo(1 / 3, 1)

    // At theta=pi: K = cos(pi)/(r*(R+r*cos(pi))) = -1/(1*1) = -1
    const Kpi = sectionalCurvature(torusChart, [Math.PI, 0], [1, 0], [0, 1])
    expect(Kpi).toBeCloseTo(-1, 1)
  })

  it('should pass all manifold theorem tests', () => {
    const results = runManifoldTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
