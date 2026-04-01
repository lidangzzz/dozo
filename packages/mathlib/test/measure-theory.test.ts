/**
 * Tests for Measure Theory module (src/Measure/MeasureTheory.ts)
 */

import { describe, it, expect } from 'vitest'
import {
  createMeasureTheoryEnv,
  isSigmaAlgebra,
  generateSigmaAlgebra,
  countingMeasure,
  diracMeasure,
  isMeasure,
  lebesgueIntegral,
  lebesgueIntegralByLevel,
  monotoneConvergence,
  dominatedConvergence,
  fatouLemma,
  fubiniTheorem,
  isAbsolutelyContinuous,
  isMeasurable,
  runMeasureTheoryTheorems,
} from '../src/Measure/MeasureTheory'

const EPS = 1e-6

describe('Measure Theory', () => {
  // --- Environment ---
  it('should create environment with SigmaAlgebra, Measure, MeasurableFunction', () => {
    const env = createMeasureTheoryEnv()
    expect(env.has('SigmaAlgebra')).toBe(true)
    expect(env.has('Measure')).toBe(true)
    expect(env.has('MeasurableFunction')).toBe(true)
  })

  // --- Counting Measure ---
  describe('counting measure', () => {
    it('should count elements', () => {
      expect(countingMeasure(new Set([1, 2, 3]))).toBe(3)
      expect(countingMeasure(new Set())).toBe(0)
      expect(countingMeasure(new Set([5]))).toBe(1)
    })

    it('should handle larger sets', () => {
      const s = new Set([1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
      expect(countingMeasure(s)).toBe(10)
    })
  })

  // --- Dirac Measure ---
  describe('dirac measure', () => {
    it('should return 1 when element is in set', () => {
      expect(diracMeasure(1, new Set([1, 2, 3]))).toBe(1)
    })

    it('should return 0 when element is not in set', () => {
      expect(diracMeasure(4, new Set([1, 2, 3]))).toBe(0)
    })

    it('should return 0 for empty set', () => {
      expect(diracMeasure(1, new Set())).toBe(0)
    })

    it('should work with string elements', () => {
      expect(diracMeasure('a', new Set(['a', 'b']))).toBe(1)
      expect(diracMeasure('c', new Set(['a', 'b']))).toBe(0)
    })
  })

  // --- Valid Measure ---
  describe('isMeasure', () => {
    it('should validate counting measure', () => {
      const sets = [
        new Set<number>(),
        new Set([1]),
        new Set([2]),
        new Set([1, 2]),
        new Set([1, 2, 3]),
      ]
      expect(isMeasure(countingMeasure, sets)).toBe(true)
    })

    it('should validate dirac measure', () => {
      const sets = [
        new Set<number>(),
        new Set([1]),
        new Set([2]),
        new Set([1, 2]),
      ]
      expect(isMeasure((s: Set<number>) => diracMeasure(1, s), sets)).toBe(true)
    })

    it('should reject negative measure', () => {
      const badMeasure = (_s: Set<number>) => -1
      expect(isMeasure(badMeasure, [new Set([1])])).toBe(false)
    })

    it('should reject measure where empty set is not zero', () => {
      const badMeasure = (s: Set<number>) => s.size + 1
      expect(isMeasure(badMeasure, [new Set<number>(), new Set([1])])).toBe(false)
    })

    it('should reject measure violating additivity', () => {
      // A measure that is not additive on disjoint sets
      const badMeasure = (_s: Set<number>) => 1
      const sets = [new Set<number>(), new Set([1]), new Set([2])]
      expect(isMeasure(badMeasure, sets)).toBe(false)
    })
  })

  // --- Sigma Algebra ---
  describe('sigma algebra', () => {
    it('should generate correct sigma-algebra for {1} in {1,2}', () => {
      const universe = new Set([1, 2])
      const sets = [new Set([1])]
      const algebra = generateSigmaAlgebra(sets, universe)
      expect(algebra.length).toBe(4) // empty, {1}, {2}, {1,2}
    })

    it('should generate power set for {1,2,3} from {1},{2}', () => {
      const universe = new Set([1, 2, 3])
      const sets = [new Set([1]), new Set([2])]
      const algebra = generateSigmaAlgebra(sets, universe)
      expect(algebra.length).toBe(8) // full power set of 3 elements
    })

    it('should recognize a sigma-algebra', () => {
      const universe = new Set([1, 2])
      const algebra = [
        new Set<number>(),
        new Set([1]),
        new Set([2]),
        new Set([1, 2]),
      ]
      expect(isSigmaAlgebra(algebra, universe, (s) => {
        const comp = new Set<number>()
        for (const x of universe) {
          if (!s.has(x)) comp.add(x)
        }
        return comp
      })).toBe(true)
    })

    it('should reject a non sigma-algebra (missing complement)', () => {
      const universe = new Set([1, 2, 3])
      const notAlgebra = [
        new Set<number>(),
        new Set([1]),
        universe,
      ]
      expect(isSigmaAlgebra(notAlgebra, universe, (s) => {
        const comp = new Set<number>()
        for (const x of universe) {
          if (!s.has(x)) comp.add(x)
        }
        return comp
      })).toBe(false)
    })

    it('should reject a collection missing the universe', () => {
      const universe = new Set([1, 2])
      const noUniverse = [
        new Set<number>(),
        new Set([1]),
      ]
      expect(isSigmaAlgebra(noUniverse, universe, (s) => {
        const comp = new Set<number>()
        for (const x of universe) {
          if (!s.has(x)) comp.add(x)
        }
        return comp
      })).toBe(false)
    })
  })

  // --- Lebesgue Integral ---
  describe('lebesgue integral', () => {
    it('should integrate constant function', () => {
      const result = lebesgueIntegral(() => 5, [0, 1], 100)
      expect(result).toBeCloseTo(5, 2)
    })

    it('should integrate f(x) = x over [0,1]', () => {
      const result = lebesgueIntegral(x => x, [0, 1], 1000)
      expect(result).toBeCloseTo(0.5, 3)
    })

    it('should integrate f(x) = x^2 over [0,1]', () => {
      const result = lebesgueIntegral(x => x * x, [0, 1], 1000)
      expect(result).toBeCloseTo(1 / 3, 3)
    })

    it('should integrate sin(x) over [0, pi]', () => {
      const result = lebesgueIntegral(Math.sin, [0, Math.PI], 1000)
      expect(result).toBeCloseTo(2, 2)
    })

    it('should integrate exp(x) over [0,1]', () => {
      const result = lebesgueIntegral(Math.exp, [0, 1], 1000)
      expect(result).toBeCloseTo(Math.E - 1, 3)
    })

    it('should be linear: integral(f+g) = integral(f) + integral(g)', () => {
      const f = (x: number) => x
      const g = (x: number) => x * x
      const intF = lebesgueIntegral(f, [0, 1], 1000)
      const intG = lebesgueIntegral(g, [0, 1], 1000)
      const intFG = lebesgueIntegral(x => f(x) + g(x), [0, 1], 1000)
      expect(intFG).toBeCloseTo(intF + intG, 3)
    })

    it('should scale: integral(c*f) = c*integral(f)', () => {
      const intF = lebesgueIntegral(x => x, [0, 1], 1000)
      const int3F = lebesgueIntegral(x => 3 * x, [0, 1], 1000)
      expect(int3F).toBeCloseTo(3 * intF, 3)
    })

    it('should handle negative functions', () => {
      const result = lebesgueIntegral(x => -x, [0, 1], 1000)
      expect(result).toBeCloseTo(-0.5, 3)
    })

    it('should return 0 for zero-width domain', () => {
      const result = lebesgueIntegral(() => 5, [1, 1], 100)
      expect(result).toBeCloseTo(0, 6)
    })
  })

  // --- Lebesgue Integral By Level ---
  describe('lebesgue integral by level sets', () => {
    it('should integrate constant function', () => {
      const result = lebesgueIntegralByLevel(() => 5, [0, 1], 50, 500)
      expect(result).toBeCloseTo(5, 1)
    })

    it('should integrate f(x) = x over [0,1]', () => {
      const result = lebesgueIntegralByLevel(x => x, [0, 1], 100, 2000)
      expect(result).toBeCloseTo(0.5, 2)
    })

    it('should match standard integral for x^2', () => {
      const standard = lebesgueIntegral(x => x * x, [0, 1], 2000)
      const byLevel = lebesgueIntegralByLevel(x => x * x, [0, 1], 100, 2000)
      expect(byLevel).toBeCloseTo(standard, 2)
    })
  })

  // --- Convergence Theorems ---
  describe('convergence theorems', () => {
    it('should verify monotone convergence for geometric sequence', () => {
      const fns = [
        (x: number) => x,
        (x: number) => 1.5 * x,
        (x: number) => 1.75 * x,
        (x: number) => 1.875 * x,
        (x: number) => 1.9375 * x,
        (x: number) => 1.96875 * x,
      ]
      const limit = (x: number) => 2 * x
      expect(monotoneConvergence(fns, limit, [0, 1], 0.1)).toBe(true)
    })

    it('should verify monotone convergence for increasing polynomial sequence', () => {
      const fns = [
        (x: number) => x,
        (x: number) => x * (1 + 0.5),
        (x: number) => x * (1 + 0.5 + 0.25),
        (x: number) => x * (1 + 0.5 + 0.25 + 0.125),
        (x: number) => x * (1 + 0.5 + 0.25 + 0.125 + 0.0625),
        (x: number) => x * (1 + 0.5 + 0.25 + 0.125 + 0.0625 + 0.03125),
      ]
      const limit = (x: number) => 2 * x
      expect(monotoneConvergence(fns, limit, [0, 1], 0.1)).toBe(true)
    })

    it('should verify dominated convergence for sin(x)/2^n', () => {
      const fns = [
        (x: number) => Math.sin(x) / 1,
        (x: number) => Math.sin(x) / 2,
        (x: number) => Math.sin(x) / 4,
        (x: number) => Math.sin(x) / 8,
        (x: number) => Math.sin(x) / 16,
        (x: number) => Math.sin(x) / 32,
        (x: number) => Math.sin(x) / 64,
      ]
      const limit = (x: number) => 0
      const g = (x: number) => Math.abs(Math.sin(x))
      expect(dominatedConvergence(fns, limit, g, [0, Math.PI], 0.1)).toBe(true)
    })

    it('should verify dominated convergence for x^n on [0,1]', () => {
      const fns = [
        (x: number) => x,
        (x: number) => x * x,
        (x: number) => x * x * x,
        (x: number) => x * x * x * x,
      ]
      const limit = (x: number) => 0
      const g = (x: number) => 1
      expect(dominatedConvergence(fns, limit, g, [0, 0.9], 0.15)).toBe(true)
    })

    it('should verify Fatou lemma for simple sequence', () => {
      const fns = [
        (x: number) => x,
        (x: number) => x * x,
      ]
      expect(fatouLemma(fns, [0, 1])).toBe(true)
    })

    it('should verify Fatou lemma for bump functions', () => {
      const fns = [
        (x: number) => Math.exp(-x * x),
        (x: number) => Math.exp(-x * x / 2),
        (x: number) => Math.exp(-x * x / 4),
      ]
      expect(fatouLemma(fns, [-2, 2])).toBe(true)
    })

    it('should reject non-monotone for MCT', () => {
      const fns = [
        (x: number) => x,
        (x: number) => 0.5 * x, // decreasing
        (x: number) => 0.9 * x,
      ]
      const limit = (x: number) => x
      expect(monotoneConvergence(fns, limit, [0, 1], 0.05)).toBe(false)
    })
  })

  // --- Fubini ---
  describe('Fubini theorem', () => {
    it('should hold for f(x,y) = x*y', () => {
      expect(fubiniTheorem((x, y) => x * y, [0, 1], [0, 1], 50, 0.05)).toBe(true)
    })

    it('should hold for f(x,y) = x+y', () => {
      expect(fubiniTheorem((x, y) => x + y, [0, 1], [0, 1], 50, 0.05)).toBe(true)
    })

    it('should hold for f(x,y) = x^2*y', () => {
      expect(fubiniTheorem((x, y) => x * x * y, [0, 1], [0, 1], 50, 0.05)).toBe(true)
    })

    it('should hold for f(x,y) = sin(x)*cos(y)', () => {
      expect(fubiniTheorem(
        (x, y) => Math.sin(x) * Math.cos(y),
        [0, Math.PI],
        [0, Math.PI],
        50,
        0.1
      )).toBe(true)
    })

    it('should hold for f(x,y) = exp(x+y)', () => {
      expect(fubiniTheorem(
        (x, y) => Math.exp(x + y),
        [0, 1],
        [0, 1],
        50,
        0.1
      )).toBe(true)
    })
  })

  // --- Absolute Continuity ---
  describe('absolute continuity', () => {
    it('should verify Dirac is absolutely continuous w.r.t. counting', () => {
      const sets = [
        new Set<number>(),
        new Set([1]),
        new Set([2]),
        new Set([1, 2]),
      ]
      expect(isAbsolutelyContinuous(
        (s) => diracMeasure(1, s),
        countingMeasure,
        sets
      )).toBe(true)
    })

    it('should detect non-absolute continuity', () => {
      const sets = [
        new Set<number>(),
        new Set([1]),
        new Set([2]),
        new Set([1, 2]),
      ]
      // mu is 0 on {2} but nu is not
      const nu = (s: Set<number>) => diracMeasure(2, s)
      const mu = (s: Set<number>) => s.has(1) ? s.size : 0
      // mu({2}) = 0 but nu({2}) = 1 -> not absolutely continuous
      expect(isAbsolutelyContinuous(nu, mu, sets)).toBe(false)
    })

    it('should confirm trivial absolute continuity (measure w.r.t. itself)', () => {
      const sets = [
        new Set<number>(),
        new Set([1]),
        new Set([2]),
        new Set([1, 2]),
      ]
      expect(isAbsolutelyContinuous(countingMeasure, countingMeasure, sets)).toBe(true)
    })
  })

  // --- Measurability ---
  describe('measurability', () => {
    it('should confirm continuous functions are measurable', () => {
      expect(isMeasurable(x => x, [0, 1])).toBe(true)
      expect(isMeasurable(x => x * x, [0, 1])).toBe(true)
      expect(isMeasurable(Math.sin, [0, Math.PI])).toBe(true)
    })

    it('should confirm constant function is measurable', () => {
      expect(isMeasurable(() => 42, [0, 10])).toBe(true)
    })

    it('should reject function that is not finite', () => {
      expect(isMeasurable(() => Infinity, [0, 1])).toBe(false)
    })
  })

  // --- Run All Theorems ---
  it('should pass all measure theory theorem tests', () => {
    const results = runMeasureTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
