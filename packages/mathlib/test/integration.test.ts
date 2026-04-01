/**
 * Tests for Measure Theory & Integration
 */

import { describe, it, expect } from 'vitest'
import {
  createIntegrationEnv,
  lebesgueMeasure,
  lebesgueOuterMeasure,
  integralSimpleFunction,
  lebesgueIntegral,
  integralAbs,
  isIntegrable,
  dominatedConvergence,
  monotoneConvergence,
  fatousLemma,
  fubinisTheorem,
  holdersInequality,
  minkowskiInequality,
  markovInequality,
  chebyshevInequality,
  runIntegrationTheorems
} from '../src/Measure/Integration'

describe('Measure Theory & Integration', () => {
  it('should create environment', () => {
    const env = createIntegrationEnv()
    expect(env.has('LebesgueMeasure')).toBe(true)
    expect(env.has('Integrable')).toBe(true)
    expect(env.has('Measure')).toBe(true)
  })

  it('should compute Lebesgue measure', () => {
    expect(lebesgueMeasure(0, 1)).toBe(1)
    expect(lebesgueMeasure(1, 3)).toBe(2)
    expect(lebesgueMeasure(3, 1)).toBe(0)
  })

  it('should compute Lebesgue outer measure', () => {
    expect(lebesgueOuterMeasure([[0, 1], [2, 4]])).toBe(3)
    expect(lebesgueOuterMeasure([])).toBe(0)
  })

  it('should compute simple function integral', () => {
    const sf = { values: [1, 2, 3], sets: [[0, 1], [1, 2], [2, 3]] as [number, number][] }
    expect(integralSimpleFunction(sf)).toBe(6)
  })

  it('should compute Lebesgue integral', () => {
    expect(lebesgueIntegral(x => x, 0, 1)).toBeCloseTo(0.5, 2)
    expect(lebesgueIntegral(x => x * x, 0, 1)).toBeCloseTo(1 / 3, 2)
    expect(lebesgueIntegral(x => 1, 0, 1)).toBeCloseTo(1, 2)
  })

  it('should compute integral of absolute value', () => {
    expect(integralAbs(x => x, -1, 1)).toBeCloseTo(1, 1)
  })

  it('should check integrability', () => {
    expect(isIntegrable(x => x * x, -1, 1)).toBe(true)
    expect(isIntegrable(x => x * x, 0, 1)).toBe(true)
  })

  it('should verify Holder\'s inequality', () => {
    expect(holdersInequality(x => x, x => x * x, 2, 0, 1)).toBe(true)
  })

  it('should verify Minkowski inequality', () => {
    expect(minkowskiInequality(x => x, x => x * x, 2, 0, 1)).toBe(true)
  })

  it('should verify Fubini\'s theorem', () => {
    expect(fubinisTheorem((x, y) => x * y, 0, 1, 0, 1)).toBe(true)
    expect(fubinisTheorem((x, y) => x * x + y, 0, 1, 0, 1)).toBe(true)
  })

  it('should verify Markov\'s inequality', () => {
    const normalPdf = (x: number) => Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI)
    expect(markovInequality(normalPdf, 2, [-10, 10])).toBe(true)
  })

  it('should verify Chebyshev\'s inequality', () => {
    const normalPdf = (x: number) => Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI)
    expect(chebyshevInequality(normalPdf, 0, 1, 2, [-10, 10])).toBe(true)
  })

  it('should pass all integration theorem tests', () => {
    const results = runIntegrationTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
