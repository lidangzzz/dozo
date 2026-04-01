/**
 * Tests for Lie Groups (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLieGroupsEnv,
  isGL,
  isSL,
  isOrthogonal,
  isSO,
  isUnitary,
  isSU,
  isSkewSymmetric,
  isTraceZero,
  lieBracket,
  verifyJacobiIdentity,
  matrixExponential,
  matrixLogarithm,
  verifyExpMapSoToSO,
  verifyExpMapSlToSL,
  adjointAction,
  killingForm,
  isNegativeDefiniteKilling,
  runLieGroupsTheorems
} from '../src/Geometry/LieGroups'

describe('Lie Groups', () => {
  describe('Matrix Lie Groups', () => {
    it('should identify invertible matrix as GL', () => {
      const g = [[1, 2], [3, 4]]
      expect(isGL(g)).toBe(true)
    })

    it('should identify singular matrix as not GL', () => {
      const g = [[1, 2], [2, 4]]
      expect(isGL(g)).toBe(false)
    })

    it('should identify SL matrix', () => {
      const g = [[2, 1], [3, 2]] // det = 4 - 3 = 1
      expect(isSL(g)).toBe(true)
    })

    it('should identify orthogonal matrix', () => {
      const theta = Math.PI / 4
      const R = [[Math.cos(theta), -Math.sin(theta)], [Math.sin(theta), Math.cos(theta)]]
      expect(isOrthogonal(R)).toBe(true)
    })

    it('should identify SO matrix (orthogonal with det=1)', () => {
      const theta = Math.PI / 3
      const R = [[Math.cos(theta), -Math.sin(theta)], [Math.sin(theta), Math.cos(theta)]]
      expect(isSO(R)).toBe(true)
    })

    it('should reject non-orthogonal matrix', () => {
      const g = [[1, 1], [0, 1]]
      expect(isOrthogonal(g)).toBe(false)
    })

    it('should identify unitary matrix (same as orthogonal for real)', () => {
      const theta = Math.PI / 6
      const R = [[Math.cos(theta), -Math.sin(theta)], [Math.sin(theta), Math.cos(theta)]]
      expect(isUnitary(R)).toBe(true)
    })
  })

  describe('Lie Algebras', () => {
    it('should identify skew-symmetric matrix', () => {
      const X = [[0, -1, 2], [1, 0, -3], [-2, 3, 0]]
      expect(isSkewSymmetric(X)).toBe(true)
    })

    it('should reject non-skew-symmetric matrix', () => {
      const X = [[1, 0], [0, 1]]
      expect(isSkewSymmetric(X)).toBe(false)
    })

    it('should identify trace zero matrix', () => {
      const X = [[1, 2], [3, -1]]
      expect(isTraceZero(X)).toBe(true)
    })

    it('should reject non-trace-zero matrix', () => {
      const X = [[2, 0], [0, 2]]
      expect(isTraceZero(X)).toBe(false)
    })

    it('should compute Lie bracket', () => {
      const X = [[0, 1], [-1, 0]]
      const Y = [[0, 2], [-2, 0]]
      const bracket = lieBracket(X, Y)
      // [X, Y] should be zero for these proportional matrices
      expect(bracket[0][0]).toBeCloseTo(0)
      expect(bracket[0][1]).toBeCloseTo(0)
    })

    it('should verify Jacobi identity', () => {
      const X = [[0, 1, 0], [-1, 0, 0], [0, 0, 0]]
      const Y = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]
      const Z = [[0, 0, 0], [0, 0, 1], [0, -1, 0]]
      expect(verifyJacobiIdentity(X, Y, Z)).toBe(true)
    })
  })

  describe('Exponential Map', () => {
    it('should compute matrix exponential of zero as identity', () => {
      const O = [[0, 0], [0, 0]]
      const expO = matrixExponential(O)
      expect(expO[0][0]).toBeCloseTo(1)
      expect(expO[0][1]).toBeCloseTo(0)
      expect(expO[1][0]).toBeCloseTo(0)
      expect(expO[1][1]).toBeCloseTo(1)
    })

    it('should compute matrix exponential of identity', () => {
      const I = [[1, 0], [0, 1]]
      const expI = matrixExponential(I)
      expect(expI[0][0]).toBeCloseTo(Math.E)
      expect(expI[1][1]).toBeCloseTo(Math.E)
    })

    it('should map so(2) to SO(2)', () => {
      const X = [[0, -0.5], [0.5, 0]]
      expect(verifyExpMapSoToSO(X, 0.01)).toBe(true)
    })

    it('should map sl(2) to SL(2)', () => {
      const X = [[0.1, 0], [0, -0.1]] // trace zero
      expect(verifyExpMapSlToSL(X, 0.01)).toBe(true)
    })

    it('should compute matrix logarithm near identity', () => {
      const A = [[1.1, 0], [0, 0.9]]
      const logA = matrixLogarithm(A)
      expect(logA).not.toBeNull()
      if (logA) {
        expect(logA[0][0]).toBeCloseTo(Math.log(1.1), 1)
        expect(logA[1][1]).toBeCloseTo(Math.log(0.9), 1)
      }
    })
  })

  describe('Adjoint Representation', () => {
    it('should compute adjoint action', () => {
      const g = [[2, 0], [0, 0.5]]
      const X = [[0, 1], [-1, 0]]
      const Ad_g_X = adjointAction(g, X)
      // g X g^{-1}: g=[[2,0],[0,0.5]], g^{-1}=[[0.5,0],[0,2]]
      // gX = [[0,2],[-0.5,0]], gXg^{-1} = [[0,4],[-0.25,0]]
      expect(Ad_g_X[0][1]).toBeCloseTo(4)
      expect(Ad_g_X[1][0]).toBeCloseTo(-0.25)
    })

    it('should have adjoint action preserving identity', () => {
      const I = [[1, 0], [0, 1]]
      const X = [[0, 1], [-1, 0]]
      const Ad_I_X = adjointAction(I, X)
      expect(Ad_I_X[0][0]).toBeCloseTo(X[0][0])
      expect(Ad_I_X[0][1]).toBeCloseTo(X[0][1])
    })
  })

  describe('Killing Form', () => {
    it('should compute Killing form', () => {
      const X = [[0, 1], [-1, 0]]
      const B_XX = killingForm(X, X)
      expect(B_XX).toBeLessThan(0) // Negative for compact algebras
    })

    it('should be symmetric', () => {
      const X = [[0, 1], [-1, 0]]
      const Y = [[0, 2], [-2, 0]]
      const B_XY = killingForm(X, Y)
      const B_YX = killingForm(Y, X)
      expect(B_XY).toBeCloseTo(B_YX)
    })

    it('should be bilinear', () => {
      const X = [[0, 1], [-1, 0]]
      const Y = [[0, 2], [-2, 0]]
      const B_XY = killingForm(X, Y)
      const scaledY = [[0, 4], [-4, 0]] // 2Y
      const B_X_2Y = killingForm(X, scaledY)
      expect(B_X_2Y).toBeCloseTo(2 * B_XY)
    })

    it('should be negative definite for so(3)', () => {
      const e1 = [[0, 0, 0], [0, 0, -1], [0, 1, 0]]
      const e2 = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]
      const e3 = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]
      expect(isNegativeDefiniteKilling([e1, e2, e3])).toBe(true)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createLieGroupsEnv()
      expect(env.has('LieGroup')).toBe(true)
      expect(env.has('LieAlgebra')).toBe(true)
      expect(env.has('ExponentialMap')).toBe(true)
      expect(env.has('AdjointRepresentation')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runLieGroupsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
