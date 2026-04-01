/**
 * Tests for Quadratic Forms module (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createQuadraticFormsEnv,
  binaryFormEval,
  quadraticFormEval,
  binaryFormToMatrix,
  discriminant,
  classifyForm,
  isPositiveDefinite,
  transformForm,
  gaussReduce,
  isReduced,
  gaussCompose,
  hasseInvariant,
  hasseMinkowskiCheck,
  classNumber,
  runQuadraticFormsTheorems,
} from '../src/Algebra/QuadraticForms'

describe('QuadraticForms', () => {
  it('should create environment with all axioms', () => {
    const env = createQuadraticFormsEnv()
    expect(env.has('QuadraticForm')).toBe(true)
    expect(env.has('Discriminant')).toBe(true)
    expect(env.has('HasseInvariant')).toBe(true)
    expect(env.has('GaussComposition')).toBe(true)
  })

  // --- Binary Form Evaluation ---

  describe('binaryFormEval', () => {
    it('should evaluate x^2 + 2xy + 3y^2 at (2,1)', () => {
      const val = binaryFormEval([1, 2, 3], 2, 1)
      expect(val).toBeCloseTo(11, 10)
    })

    it('should evaluate x^2 - y^2 at (3,2)', () => {
      const val = binaryFormEval([1, 0, -1], 3, 2)
      expect(val).toBeCloseTo(5, 10)
    })
  })

  // --- Matrix Form ---

  describe('quadraticFormEval', () => {
    it('should evaluate using matrix representation', () => {
      const A = [[1, 0.5], [0.5, 1]] // x^2 + xy + y^2
      const val = quadraticFormEval(A, [2, 3])
      expect(val).toBeCloseTo(19, 10)
    })
  })

  describe('binaryFormToMatrix', () => {
    it('should convert binary form to symmetric matrix', () => {
      const mat = binaryFormToMatrix([2, 6, 3])
      expect(mat[0][0]).toBe(2)
      expect(mat[0][1]).toBeCloseTo(3, 10)
      expect(mat[1][0]).toBeCloseTo(3, 10)
      expect(mat[1][1]).toBe(3)
    })
  })

  // --- Discriminant ---

  describe('discriminant', () => {
    it('should compute disc(x^2 + xy + y^2) = -3', () => {
      expect(discriminant([1, 1, 1])).toBeCloseTo(-3, 10)
    })

    it('should compute disc(x^2 + 3xy + y^2) = 5', () => {
      expect(discriminant([1, 3, 1])).toBeCloseTo(5, 10)
    })

    it('should compute disc((x+y)^2) = 0', () => {
      expect(discriminant([1, 2, 1])).toBeCloseTo(0, 10)
    })
  })

  // --- Classification ---

  describe('classifyForm', () => {
    it('should classify x^2 + y^2 as positive definite', () => {
      expect(classifyForm([1, 0, 1])).toBe('positive_definite')
    })

    it('should classify x^2 - y^2 as indefinite', () => {
      expect(classifyForm([1, 0, -1])).toBe('indefinite')
    })

    it('should classify (x+y)^2 as degenerate', () => {
      expect(classifyForm([1, 2, 1])).toBe('degenerate')
    })
  })

  describe('isPositiveDefinite', () => {
    it('should identify positive definite forms', () => {
      expect(isPositiveDefinite([1, 0, 1])).toBe(true)
      expect(isPositiveDefinite([2, 1, 3])).toBe(true)
    })

    it('should reject indefinite forms', () => {
      expect(isPositiveDefinite([1, 3, 1])).toBe(false)
    })
  })

  // --- Transform ---

  describe('transformForm', () => {
    it('should preserve discriminant under SL(2,Z)', () => {
      const form: [number, number, number] = [2, 1, 3]
      const M: [[number, number], [number, number]] = [[1, 1], [0, 1]]
      const transformed = transformForm(form, M)
      expect(discriminant(form)).toBeCloseTo(discriminant(transformed), 10)
    })

    it('should be identity for identity matrix', () => {
      const form: [number, number, number] = [3, 2, 5]
      const M: [[number, number], [number, number]] = [[1, 0], [0, 1]]
      const transformed = transformForm(form, M)
      expect(transformed[0]).toBe(3)
      expect(transformed[1]).toBe(2)
      expect(transformed[2]).toBe(5)
    })
  })

  // --- Gauss Reduction ---

  describe('gaussReduce', () => {
    it('should produce a reduced form', () => {
      // Use a positive definite form: [5, 8, 3] has disc=4 (perfect square, reducible)
      // Instead use [3, 2, 5] with disc=4-60=-56 (positive definite)
      const reduced = gaussReduce([3, 2, 5])
      expect(isReduced(reduced)).toBe(true)
    })

    it('should preserve discriminant', () => {
      const form: [number, number, number] = [3, 2, 5]
      const reduced = gaussReduce(form)
      expect(discriminant(form)).toBeCloseTo(discriminant(reduced), 10)
    })
  })

  describe('isReduced', () => {
    it('should identify x^2 + y^2 as reduced', () => {
      expect(isReduced([1, 0, 1])).toBe(true)
    })

    it('should reject non-reduced forms', () => {
      expect(isReduced([5, 8, 3])).toBe(false)
    })
  })

  // --- Gauss Composition ---

  describe('gaussCompose', () => {
    it('should preserve discriminant', () => {
      const f1: [number, number, number] = [1, 1, 1]
      const f2: [number, number, number] = [1, 1, 1]
      const composed = gaussCompose(f1, f2)
      expect(discriminant(composed)).toBeCloseTo(discriminant(f1), 8)
    })
  })

  // --- Hasse-Minkowski ---

  describe('hasseMinkowskiCheck', () => {
    it('should pass for indefinite forms', () => {
      expect(hasseMinkowskiCheck([1, 0, -1])).toBe(true)
    })

    it('should fail for definite forms', () => {
      expect(hasseMinkowskiCheck([1, 0, 1])).toBe(false)
    })
  })

  // --- Class Number ---

  describe('classNumber', () => {
    it('should compute class number for disc=-3', () => {
      expect(classNumber(-3)).toBe(1)
    })

    it('should compute class number for disc=-4', () => {
      expect(classNumber(-4)).toBe(1)
    })
  })

  // --- Theorems ---

  it('should pass all quadratic forms theorem tests', () => {
    const results = runQuadraticFormsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
