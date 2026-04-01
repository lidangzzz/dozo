/**
 * Tests for Sobolev Spaces (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSobolevSpaceEnv,
  weakDerivative,
  sobolevNorm,
  isInSobolevSpace,
  traceOperator,
  poincareInequality,
  rellichKondrachov,
  weakConvergence,
  runSobolevSpaceTheorems
} from '../src/Analysis/SobolevSpace'

describe('Sobolev Spaces', () => {
  it('should create environment with all axioms', () => {
    const env = createSobolevSpaceEnv()
    expect(env.has('SobolevSpace')).toBe(true)
    expect(env.has('WeakDerivative')).toBe(true)
    expect(env.has('TraceOperator')).toBe(true)
  })

  it('should compute weak derivative of sin(x) as cos(x)', () => {
    const samples = [0, Math.PI / 4, Math.PI / 2, (3 * Math.PI) / 4, Math.PI]
    const wd = weakDerivative(Math.sin, samples, 1e-5)
    const expected = samples.map(x => Math.cos(x))
    wd.forEach((v, i) => {
      expect(v).toBeCloseTo(expected[i], 4)
    })
  })

  it('should compute weak derivative of x^2 as 2x', () => {
    const samples = [0, 0.5, 1.0, 1.5, 2.0]
    const wd = weakDerivative((x: number) => x * x, samples, 1e-5)
    const expected = samples.map(x => 2 * x)
    wd.forEach((v, i) => {
      expect(v).toBeCloseTo(expected[i], 4)
    })
  })

  it('should compute H^0 (L^2) norm of sin(x) on [0, pi]', () => {
    const norm = sobolevNorm(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      [0, Math.PI],
      1000,
      0
    )
    // ||sin||_{L^2([0,pi])} = sqrt(pi/2) ~ 1.2533
    expect(norm).toBeCloseTo(Math.sqrt(Math.PI / 2), 2)
  })

  it('should compute H^1 norm of sin(x) on [0, pi]', () => {
    const norm = sobolevNorm(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      [0, Math.PI],
      1000,
      1
    )
    // ||sin||_{H^1}^2 = pi/2 + pi/2 = pi, so norm = sqrt(pi) ~ 1.7725
    expect(norm).toBeCloseTo(Math.sqrt(Math.PI), 2)
  })

  it('should compute H^2 norm of sin(x) on [0, pi]', () => {
    const norm = sobolevNorm(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      [0, Math.PI],
      1000,
      2
    )
    // ||sin||_{H^2}^2 = pi/2 + pi/2 + pi/2 = 3*pi/2
    expect(norm).toBeCloseTo(Math.sqrt(3 * Math.PI / 2), 1)
  })

  it('should give zero H^1 norm for the zero function', () => {
    const norm = sobolevNorm(
      () => 0,
      () => 0,
      [0, 1],
      100,
      1
    )
    expect(norm).toBeCloseTo(0, 10)
  })

  it('should confirm smooth functions are in Sobolev spaces', () => {
    const inSpace = isInSobolevSpace(
      (x: number) => Math.exp(x),
      (x: number) => Math.exp(x),
      [0, 1],
      1000,
      1,
      10
    )
    expect(inSpace).toBe(true)
  })

  it('should reject functions exceeding the bound', () => {
    // A large function should not satisfy a tiny bound
    const inSpace = isInSobolevSpace(
      (x: number) => 1000 * Math.sin(x),
      (x: number) => 1000 * Math.cos(x),
      [0, Math.PI],
      1000,
      1,
      1 // bound is 1, but the norm will be ~1000*sqrt(pi)
    )
    expect(inSpace).toBe(false)
  })

  it('should evaluate trace operator at boundary points', () => {
    const trace = traceOperator(
      (x: number) => Math.sin(x),
      [0, Math.PI / 2, Math.PI]
    )
    expect(trace[0]).toBeCloseTo(0, 10)
    expect(trace[1]).toBeCloseTo(1, 10)
    expect(trace[2]).toBeCloseTo(0, 10)
  })

  it('should verify Poincare inequality for sin(x) on [0, pi]', () => {
    const result = poincareInequality(
      (x: number) => Math.sin(x),
      [0, Math.PI],
      1000
    )
    expect(result.holds).toBe(true)
    // ratio should be roughly (b-a)/pi = 1 for the optimal case
    expect(result.ratio).toBeGreaterThan(0)
    expect(result.ratio).toBeLessThanOrEqual(1.05)
  })

  it('should verify Poincare inequality for sin(2x) on [0, pi]', () => {
    // sin(2x) also vanishes at 0 and pi
    const result = poincareInequality(
      (x: number) => Math.sin(2 * x),
      [0, Math.PI],
      1000
    )
    expect(result.holds).toBe(true)
    // The ratio ||f||/||f'|| should be smaller for higher frequencies
    expect(result.ratio).toBeLessThan(1.0)
  })

  it('should satisfy Rellich-Kondrachov for identical functions', () => {
    const result = rellichKondrachov(
      (x: number) => Math.sin(x),
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      (x: number) => Math.cos(x),
      [0, Math.PI],
      1000
    )
    expect(result).toBe(true)
  })

  it('should satisfy Rellich-Kondrachov for close functions', () => {
    const result = rellichKondrachov(
      (x: number) => Math.sin(x),
      (x: number) => Math.sin(x) + 0.01 * Math.cos(5 * x),
      (x: number) => Math.cos(x),
      (x: number) => Math.cos(x) - 0.05 * Math.sin(5 * x),
      [0, Math.PI],
      1000
    )
    expect(result).toBe(true)
  })

  it('should detect weak convergence of oscillating sequence to zero', () => {
    // sin(nx)/n -> 0 weakly in L^2
    const seq = Array.from({ length: 20 }, (_, n) =>
      (x: number) => Math.sin((n + 10) * x) / (n + 10)
    )
    const result = weakConvergence(seq, () => 0, [0, Math.PI], 500, 0.1)
    expect(result).toBe(true)
  })

  it('should detect non-convergence when sequence does not converge', () => {
    // Constant sequence f_n = sin(x) does not converge weakly to 0
    const seq = Array.from({ length: 10 }, () => (x: number) => Math.sin(x))
    const result = weakConvergence(seq, () => 0, [0, Math.PI], 500, 0.1)
    expect(result).toBe(false)
  })

  it('should pass all Sobolev space theorem tests', () => {
    const results = runSobolevSpaceTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
