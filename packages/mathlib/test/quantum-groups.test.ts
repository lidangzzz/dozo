/**
 * Tests for Quantum Groups (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createQuantumGroupsEnv,
  quantumParameter,
  qNumber,
  qBinomial,
  qFactorial,
  rootOfUnityOrder,
  isRootOfUnity,
  casimirEigenvalue,
  irrepDimension,
  isIntegrable,
  quantumSl2,
  kAction,
  rMatrixSl2,
  verifyYangBaxter,
  runQuantumGroupsTheorems
} from '../src/Algebra/QuantumGroups'

describe('Quantum Parameter', () => {
  it('should create quantum parameter', () => {
    const q = quantumParameter(2)
    expect(q.q).toBe(2)
    expect(q.qInverse).toBeCloseTo(0.5)
  })

  describe('q-numbers', () => {
    it('should compute [0]_q = 0 and [1]_q = 1', () => {
      const q = quantumParameter(2)
      expect(qNumber(q, 0)).toBe(0)
      expect(qNumber(q, 1)).toBe(1)
    })

    it('should compute [2]_q for n=2 with q=2', () => {
      // [2]_2 = (4 - 0.25) / 1.5 = 2.5
      const q = quantumParameter(2)
      expect(qNumber(q, 2)).toBeCloseTo(2.5)
    })

    it('should compute [3]_q for n=3 with q=2', () => {
      // [3]_2 = (8 - 0.125) / 1.5 = 5.25
      const q = quantumParameter(2)
      expect(qNumber(q, 3)).toBeCloseTo(5.25)
    })

    it('should compute q-factorial [0]_q! = 1', () => {
      const q = quantumParameter(2)
      expect(qFactorial(q, 0)).toBe(1)
    })

    it('should compute q-factorial [1]_q! = 1', () => {
      const q = quantumParameter(2)
      expect(qFactorial(q, 1)).toBe(1)
    })

    it('should compute q-factorial [5]_q!', () => {
      // [5]_2! = 1 * 2.5 * 5.25 * 10.625 * 21.3125 ≈ 2972
      const q = quantumParameter(2)
      expect(qFactorial(q, 5)).toBeCloseTo(2972.09, -1)
    })

    it('should compute q-binomial C_q(5, 0) = 1 and C_q(5, 5) = 1', () => {
      const q = quantumParameter(2)
      expect(qBinomial(q, 5, 0)).toBe(1)
      expect(qBinomial(q, 5, 5)).toBe(1)
    })

    it('should compute q-binomial C_q(5, 2) positive', () => {
      const q = quantumParameter(2)
      expect(qBinomial(q, 5, 2)).toBeGreaterThan(0)
    })

    it('should compute q-binomial C_q(5, 3) positive', () => {
      const q = quantumParameter(2)
      expect(qBinomial(q, 5, 3)).toBeGreaterThan(0)
    })

    it('should compute q -> 1 limit: [n]_q -> n', () => {
      const q = quantumParameter(1.001)
      const qn = qNumber(q, 5)
      expect(Math.abs(qn - 5)).toBeLessThan(0.01)
    })

    it('should create quantum sl(2)', () => {
      const uq = quantumSl2(2)
      expect(uq.dimension).toBe(4)
    })

    it('should compute K-action on weight space', () => {
      const q = quantumParameter(2)
      const kAct = kAction(q, 2, 1)
      expect(kAct).toBe(4) // q^2 * 1
    })

    it('should compute irrep dimension', () => {
      expect(irrepDimension(3)).toBe(4)
    })

    it('should create R-matrix for sl(2)', () => {
      const q = quantumParameter(2)
      const R = rMatrixSl2(q)
      expect(R.dimension).toBe(2)
    })

    it('should verify Yang-Baxter equation', () => {
      const q = quantumParameter(2)
      const R = rMatrixSl2(q)
      expect(verifyYangBaxter(R)).toBe(true)
    })

    it('should compute Casimir eigenvalue', () => {
      const q = quantumParameter(2)
      const c = casimirEigenvalue(q, 2)
      expect(isFinite(c)).toBe(true)
    })

    it('should check integrable representation', () => {
      const q = quantumParameter(2) // Not a root of unity
      expect(isIntegrable(q, 10)).toBe(true)
    })

    it('should verify q-inverse', () => {
      const q = quantumParameter(2)
      expect(Math.abs(q.q * q.qInverse - 1)).toBeLessThan(1e-10)
    })

    it('should have all environment axioms', () => {
      const env = createQuantumGroupsEnv()
      expect(env.has('QuantumGroup')).toBe(true)
      expect(env.has('RMatrix')).toBe(true)
      expect(env.has('QuantumEnvelopingAlgebra')).toBe(true)
    })

    it('should check root of unity order', () => {
      // q = 2 is not a root of unity (for real numbers)
      const order = rootOfUnityOrder(2, 100)
      expect(order).toBeNull()
    })

    it('should pass all theorem tests', () => {
      const results = runQuantumGroupsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
