/**
 * Tests for Control Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createControlTheoryEnv,
  matVecMul,
  matMul,
  matTranspose,
  matAdd,
  matSub,
  matScale,
  identity,
  matrixRank,
  determinant,
  eigenvalues2x2,
  isDiscreteStable,
  isContinuousStable,
  simulateDiscrete,
  controllabilityMatrix,
  isControllable,
  observabilityMatrix,
  isObservable,
  solveDare,
  isLyapunovStable,
  solveDiscreteLyapunov,
  isPositiveDefinite,
  characteristicPolynomial2x2,
  poleZeroAnalysis,
  runControlTheoryTheorems,
} from '../src/Analysis/ControlTheory'
import type { StateSpace } from '../src/Analysis/ControlTheory'

describe('Control Theory', () => {
  it('should create environment', () => {
    const env = createControlTheoryEnv()
    expect(env.has('StateSpace')).toBe(true)
    expect(env.has('Controllability')).toBe(true)
    expect(env.has('LQR')).toBe(true)
    expect(env.has('LyapunovStability')).toBe(true)
  })

  it('should multiply matrix by vector', () => {
    const A = [[1, 2], [3, 4]]
    const x = [1, 2]
    const y = matVecMul(A, x)
    expect(y[0]).toBe(5)
    expect(y[1]).toBe(11)
  })

  it('should multiply matrices', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[2, 0], [1, 3]]
    const C = matMul(A, B)
    expect(C[0][0]).toBe(4)
    expect(C[0][1]).toBe(6)
    expect(C[1][0]).toBe(10)
    expect(C[1][1]).toBe(12)
  })

  it('should transpose matrices', () => {
    const A = [[1, 2, 3], [4, 5, 6]]
    const AT = matTranspose(A)
    expect(AT.length).toBe(3)
    expect(AT[0]).toEqual([1, 4])
    expect(AT[1]).toEqual([2, 5])
    expect(AT[2]).toEqual([3, 6])
  })

  it('should add and subtract matrices', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [7, 8]]
    const sum = matAdd(A, B)
    expect(sum[0][0]).toBe(6)
    expect(sum[1][1]).toBe(12)

    const diff = matSub(B, A)
    expect(diff[0][0]).toBe(4)
    expect(diff[1][1]).toBe(4)
  })

  it('should scale matrices', () => {
    const A = [[1, 2], [3, 4]]
    const s = matScale(2, A)
    expect(s[0][0]).toBe(2)
    expect(s[1][1]).toBe(8)
  })

  it('should create identity matrix', () => {
    const I = identity(3)
    expect(I.length).toBe(3)
    expect(I[0]).toEqual([1, 0, 0])
    expect(I[1]).toEqual([0, 1, 0])
    expect(I[2]).toEqual([0, 0, 1])
  })

  it('should compute matrix rank', () => {
    expect(matrixRank(identity(3))).toBe(3)
    expect(matrixRank([[1, 0], [2, 0]])).toBe(1)
    expect(matrixRank([[0, 0], [0, 0]])).toBe(0)
  })

  it('should compute determinants', () => {
    expect(determinant([[1, 2], [3, 4]])).toBe(-2)
    expect(determinant(identity(2))).toBe(1)
  })

  it('should compute eigenvalues of 2x2 matrices', () => {
    const A = [[2, 1], [0, 3]]
    const [l1, l2] = eigenvalues2x2(A)
    const eigenvalues = [l1, l2].sort((a, b) => a - b)
    expect(Math.abs(eigenvalues[0] - 2)).toBeLessThan(1e-10)
    expect(Math.abs(eigenvalues[1] - 3)).toBeLessThan(1e-10)
  })

  it('should check discrete stability', () => {
    expect(isDiscreteStable([[0.5, 0], [0, 0.3]])).toBe(true)
    expect(isDiscreteStable([[2, 0], [0, 0.5]])).toBe(false)
  })

  it('should check continuous stability', () => {
    expect(isContinuousStable([[-1, 0], [0, -2]])).toBe(true)
    expect(isContinuousStable([[1, 0], [0, -1]])).toBe(false)
  })

  it('should simulate discrete systems', () => {
    const sys: StateSpace = {
      A: [[1, 0], [0, 1]],
      B: [[1], [0]],
      C: [[1, 0]],
      D: [[0]],
    }
    const x0 = [0, 0]
    const inputs = [[1], [1], [1]]
    const { states, outputs } = simulateDiscrete(sys, x0, inputs)
    expect(states.length).toBe(4) // x0 + 3 steps
    expect(outputs.length).toBe(3)
    // After 3 unit inputs, x0 should be [3, 0]
    expect(states[3][0]).toBe(3)
    expect(states[3][1]).toBe(0)
  })

  it('should check controllability', () => {
    // Double integrator: controllable
    const sys1: StateSpace = {
      A: [[1, 1], [0, 1]],
      B: [[0], [1]],
      C: [[1, 0]],
      D: [[0]],
    }
    expect(isControllable(sys1)).toBe(true)

    // System with unreachable state: not controllable
    const sys2: StateSpace = {
      A: [[1, 0], [0, 2]],
      B: [[1], [0]],
      C: [[1, 0]],
      D: [[0]],
    }
    expect(isControllable(sys2)).toBe(false)
  })

  it('should check observability', () => {
    // Observable system
    const sys1: StateSpace = {
      A: [[1, 1], [0, 1]],
      B: [[0], [1]],
      C: [[1, 0]],
      D: [[0]],
    }
    expect(isObservable(sys1)).toBe(true)

    // Unobservable system
    const sys2: StateSpace = {
      A: [[1, 0], [0, 2]],
      B: [[1], [1]],
      C: [[1, 0]],
      D: [[0]],
    }
    expect(isObservable(sys2)).toBe(false)
  })

  it('should check Lyapunov stability', () => {
    expect(isLyapunovStable([[0.5, 0], [0, 0.3]])).toBe(true)
    expect(isLyapunovStable([[2, 0], [0, 0.5]])).toBe(false)
  })

  it('should solve discrete Lyapunov equation', () => {
    const A = [[0.5, 0], [0, 0.3]]
    const Q = identity(2)
    const P = solveDiscreteLyapunov(A, Q, 200, 1e-12)
    expect(isPositiveDefinite(P)).toBe(true)
  })

  it('should detect positive definite matrices', () => {
    expect(isPositiveDefinite([[2, 0], [0, 3]])).toBe(true)
    expect(isPositiveDefinite([[1, 0], [0, 1]])).toBe(true)
    expect(isPositiveDefinite([[-1, 0], [0, 1]])).toBe(false)
  })

  it('should compute characteristic polynomial', () => {
    const A = [[2, 1], [0, 3]]
    const p = characteristicPolynomial2x2(A)
    // char poly: s^2 - 5s + 6 = det - trace*s + s^2
    expect(Math.abs(p[0] - 6)).toBeLessThan(1e-10)
    expect(Math.abs(p[1] + 5)).toBeLessThan(1e-10)
    expect(Math.abs(p[2] - 1)).toBeLessThan(1e-10)
  })

  it('should perform pole-zero analysis', () => {
    const sys: StateSpace = {
      A: [[0.5, 0], [0, 0.8]],
      B: [[1], [0]],
      C: [[1, 0]],
      D: [[0]],
    }
    const pz = poleZeroAnalysis(sys)
    const polesSorted = pz.poles.sort((a, b) => a - b)
    expect(Math.abs(polesSorted[0] - 0.5)).toBeLessThan(1e-6)
    expect(Math.abs(polesSorted[1] - 0.8)).toBeLessThan(1e-6)
  })

  it('should solve DARE and produce stable closed-loop', () => {
    const A = [[1, 1], [0, 1]]
    const B = [[0], [1]]
    const Q = [[1, 0], [0, 1]]
    const R = [[1]]
    const { K } = solveDare(A, B, Q, R, 200)
    const BK = matMul(B, K)
    const Acl = matSub(A, BK)
    expect(isLyapunovStable(Acl)).toBe(true)
  })

  it('should pass all control theory theorem tests', () => {
    const results = runControlTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
