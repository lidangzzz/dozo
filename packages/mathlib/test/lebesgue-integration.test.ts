/**
 * Tests for Lebesgue Integration module
 */

import { describe, it, expect } from 'vitest'
import {
  createLebesgueIntegrationEnv,
  simpleFunctionIntegral,
  isMeasurableFunction,
  lebesgueIntegral,
  dominatedConvergence,
  monotoneConvergence,
  fatousLemma,
  runLebesgueIntegrationTheorems,
} from '../src/Measure/LebesgueIntegration'

describe('LebesgueIntegration: Environment', () => {
  it('should create environment with correct axioms', () => {
    const env = createLebesgueIntegrationEnv()
    expect(env.has('LebesgueMeasure')).toBe(true)
    expect(env.has('MeasurableFunction')).toBe(true)
    expect(env.has('SimpleFunction')).toBe(true)
    expect(env.has('LebesgueIntegral')).toBe(true)
  })

  it('should have all axioms marked as axioms', () => {
    const env = createLebesgueIntegrationEnv()
    for (const name of ['LebesgueMeasure', 'MeasurableFunction', 'SimpleFunction', 'LebesgueIntegral']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('LebesgueIntegration: simpleFunctionIntegral', () => {
  it('should compute integral of a simple function', () => {
    // f takes value 3 on set of measure 2 and value 1 on set of measure 4
    // Integral = 3*2 + 1*4 = 10
    expect(simpleFunctionIntegral([3, 1], [2, 4])).toBeCloseTo(10)
  })

  it('should compute integral of characteristic function', () => {
    // chi_[0,1]: value 1 on measure 1, value 0 on measure 1
    expect(simpleFunctionIntegral([1, 0], [1, 1])).toBeCloseTo(1)
  })

  it('should compute integral of zero function', () => {
    expect(simpleFunctionIntegral([0, 0], [5, 3])).toBeCloseTo(0)
  })

  it('should compute integral of single-valued function', () => {
    expect(simpleFunctionIntegral([7], [2])).toBeCloseTo(14)
  })

  it('should throw on mismatched lengths', () => {
    expect(() => simpleFunctionIntegral([1, 2], [1])).toThrow()
  })
})

describe('LebesgueIntegration: isMeasurableFunction', () => {
  it('should find constant function measurable', () => {
    expect(isMeasurableFunction(() => 5, [[0, 1]])).toBe(true)
  })

  it('should find x^2 measurable', () => {
    expect(isMeasurableFunction((x: number) => x * x, [[0, 2]])).toBe(true)
  })

  it('should find sin(x) measurable', () => {
    expect(isMeasurableFunction(Math.sin, [[0, Math.PI]])).toBe(true)
  })

  it('should find exponential measurable', () => {
    expect(isMeasurableFunction(Math.exp, [[0, 1]])).toBe(true)
  })
})

describe('LebesgueIntegration: lebesgueIntegral', () => {
  it('should integrate constant function', () => {
    const result = lebesgueIntegral(() => 3, 0, 5, 100)
    expect(result).toBeCloseTo(15, 0)
  })

  it('should integrate x on [0,1]', () => {
    const result = lebesgueIntegral((x: number) => x, 0, 1, 1000)
    expect(result).toBeCloseTo(0.5, 1)
  })

  it('should integrate x^2 on [0,1]', () => {
    const result = lebesgueIntegral((x: number) => x * x, 0, 1, 1000)
    expect(result).toBeCloseTo(1 / 3, 1)
  })

  it('should integrate sin(x) on [0, pi]', () => {
    const result = lebesgueIntegral(Math.sin, 0, Math.PI, 1000)
    expect(result).toBeCloseTo(2, 0)
  })

  it('should integrate zero function', () => {
    const result = lebesgueIntegral(() => 0, 0, 10, 100)
    expect(result).toBeCloseTo(0)
  })

  it('should return 0 for n=0', () => {
    expect(lebesgueIntegral(() => 5, 0, 1, 0)).toBe(0)
  })
})

describe('LebesgueIntegration: dominatedConvergence', () => {
  it('should verify DCT for x^n on [0,1]', () => {
    const fs = [0, 1, 2, 3, 4].map(n => (x: number) => Math.pow(x, n))
    expect(dominatedConvergence(fs, () => 1, 0, 1)).toBe(true)
  })

  it('should fail DCT when domination condition is violated', () => {
    const fs = [(x: number) => 100 * x, (x: number) => 200 * x]
    expect(dominatedConvergence(fs, (x: number) => x, 0, 1)).toBe(false)
  })
})

describe('LebesgueIntegration: monotoneConvergence', () => {
  it('should verify MCT for 1 - x^n on [0,1]', () => {
    const fn = (n: number) => (x: number) => 1 - Math.pow(x, n)
    expect(monotoneConvergence(fn, 0, 1)).toBe(true)
  })

  it('should fail MCT for non-monotone sequence', () => {
    // Alternating: f_n(x) = (-1)^n * x
    const fn = (n: number) => (x: number) => n % 2 === 0 ? x : -x
    expect(monotoneConvergence(fn, 0, 1)).toBe(false)
  })
})

describe('LebesgueIntegration: fatousLemma', () => {
  it('should verify Fatou for x^n on [0,1]', () => {
    const fs = [1, 2, 3, 4, 5].map(n => (x: number) => Math.pow(x, n))
    expect(fatousLemma(fs, 0, 1)).toBe(true)
  })

  it('should verify Fatou for constant sequence', () => {
    const fs = [() => 1, () => 1, () => 1]
    expect(fatousLemma(fs, 0, 1)).toBe(true)
  })
})

describe('LebesgueIntegration: runLebesgueIntegrationTheorems', () => {
  it('should return non-empty results', () => {
    const results = runLebesgueIntegrationTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 10 theorems', () => {
    const results = runLebesgueIntegrationTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
  })

  it('should have all theorems pass', () => {
    const results = runLebesgueIntegrationTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })
})
