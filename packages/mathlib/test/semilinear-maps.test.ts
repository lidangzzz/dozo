/**
 * Tests for Semilinear Maps (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSemilinearMapsEnv,
  conj,
  complexMul,
  complexAdd,
  complexScale,
  complexAbs,
  complexInner,
  standardInnerProduct,
  conjugateLinearMap,
  isConjugateLinear,
  sesquilinearForm,
  hermitianForm,
  isHermitianForm,
  isPositiveDefinite,
  adjointMatrix,
  isSelfAdjoint,
  isUnitary,
  runSemilinearMapsTheorems
} from '../src/Analysis/SemilinearMaps'

describe('Semilinear Maps', () => {
  describe('Complex Operations', () => {
    it('should compute conjugate', () => {
      const z = { re: 3, im: -4 }
      const c = conj(z)
      expect(c.re).toBe(3)
      expect(c.im).toBe(4)
    })

    it('should have conj(conj(z)) = z', () => {
      const z = { re: 3, im: -4 }
      const cc = conj(conj(z))
      expect(cc.re).toBe(z.re)
      expect(cc.im).toBe(z.im)
    })

    it('should compute complex multiplication', () => {
      const a = { re: 1, im: 2 }
      const b = { re: 3, im: 4 }
      const p = complexMul(a, b)
      // (1+2i)(3+4i) = 3 + 4i + 6i + 8i² = 3 + 10i - 8 = -5 + 10i
      expect(p.re).toBeCloseTo(-5, 10)
      expect(p.im).toBeCloseTo(10, 10)
    })

    it('should compute complex addition', () => {
      const a = { re: 1, im: 2 }
      const b = { re: 3, im: 4 }
      const s = complexAdd(a, b)
      expect(s.re).toBe(4)
      expect(s.im).toBe(6)
    })

    it('should compute complex absolute value', () => {
      const z = { re: 3, im: 4 }
      expect(complexAbs(z)).toBe(5)
    })
  })

  describe('Complex Inner Product', () => {
    it('should compute inner product', () => {
      const a = { re: 1, im: 0 }
      const b = { re: 1, im: 0 }
      const ip = complexInner(a, b)
      expect(ip.re).toBe(1)
      expect(ip.im).toBe(0)
    })

    it('should be conjugate-linear in first argument', () => {
      const v = [{ re: 1, im: 2 }]
      const w = [{ re: 3, im: 4 }]
      const alpha = { re: 2, im: 0 }

      const lhs = standardInnerProduct([complexMul(alpha, v[0])], w)
      const rhs = complexMul(conj(alpha), standardInnerProduct(v, w))

      expect(Math.abs(lhs.re - rhs.re)).toBeLessThan(1e-10)
      expect(Math.abs(lhs.im - rhs.im)).toBeLessThan(1e-10)
    })

    it('should be linear in second argument', () => {
      const v = [{ re: 1, im: 2 }]
      const w = [{ re: 3, im: 4 }]
      const alpha = { re: 2, im: 0 }

      const lhs = standardInnerProduct(v, [complexMul(alpha, w[0])])
      const rhs = complexMul(alpha, standardInnerProduct(v, w))

      expect(Math.abs(lhs.re - rhs.re)).toBeLessThan(1e-10)
      expect(Math.abs(lhs.im - rhs.im)).toBeLessThan(1e-10)
    })

    it('should produce real values for <v, v>', () => {
      const v = [{ re: 1, im: 2 }, { re: 3, im: 4 }]
      const vv = standardInnerProduct(v, v)
      expect(Math.abs(vv.im)).toBeLessThan(1e-10)
      expect(vv.re).toBeGreaterThan(0)
    })

    it('should satisfy Cauchy-Schwarz inequality', () => {
      const v = [{ re: 1, im: 2 }, { re: 3, im: 4 }]
      const w = [{ re: 5, im: 6 }, { re: 7, im: 8 }]

      const vw = standardInnerProduct(v, w)
      const vv = standardInnerProduct(v, v)
      const ww = standardInnerProduct(w, w)

      const lhs = complexAbs(vw) * complexAbs(vw)
      const rhs = vv.re * ww.re

      expect(lhs).toBeLessThanOrEqual(rhs + 1e-10)
    })
  })

  describe('Conjugate Linear Maps', () => {
    it('should create conjugate linear map from matrix', () => {
      const matrix = [
        [{ re: 1, im: 0 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 1, im: 0 }]
      ]
      const map = conjugateLinearMap(matrix)
      expect(map.domain).toBe(2)
      expect(map.codomain).toBe(2)
    })

    it('should apply conjugate to input', () => {
      const matrix = [
        [{ re: 1, im: 0 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 1, im: 0 }]
      ]
      const map = conjugateLinearMap(matrix)
      const v = [{ re: 1, im: 1 }, { re: 0, im: 0 }]
      const result = map.apply(v)
      // Conjugate of v[0] is applied, so result should be conj(1+i) = 1-i
      expect(result[0].re).toBeCloseTo(1, 10)
      expect(result[0].im).toBeCloseTo(-1, 10)
    })
  })

  describe('Sesquilinear Forms', () => {
    it('should create sesquilinear form', () => {
      const matrix = [
        [{ re: 1, im: 0 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 1, im: 0 }]
      ]
      const form = sesquilinearForm(matrix)
      expect(form.dim).toBe(2)
    })

    it('should compute standard inner product', () => {
      const form = sesquilinearForm([
        [{ re: 1, im: 0 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 1, im: 0 }]
      ])
      const v = [{ re: 1, im: 0 }, { re: 1, im: 0 }]
      const w = [{ re: 1, im: 0 }, { re: 1, im: 0 }]
      const result = form.apply(v, w)
      expect(result.re).toBe(2)
      expect(result.im).toBe(0)
    })
  })

  describe('Hermitian Forms', () => {
    it('should create Hermitian form', () => {
      const hermitianMatrix = [
        [{ re: 2, im: 0 }, { re: 1, im: 1 }],
        [{ re: 1, im: -1 }, { re: 3, im: 0 }]
      ]
      const form = hermitianForm(hermitianMatrix)
      expect(form.isHermitian).toBe(true)
    })

    it('should detect non-Hermitian matrix', () => {
      const nonHermitian = [
        [{ re: 1, im: 0 }, { re: 0, im: 0 }],
        [{ re: 1, im: 0 }, { re: 1, im: 0 }] // Different from conjugate transpose
      ]
      const form = hermitianForm(nonHermitian)
      expect(form.isHermitian).toBe(false)
    })

    it('should produce real values for B(x, x)', () => {
      const hermitianMatrix = [
        [{ re: 2, im: 0 }, { re: 1, im: 1 }],
        [{ re: 1, im: -1 }, { re: 3, im: 0 }]
      ]
      const form = sesquilinearForm(hermitianMatrix)
      const x = [{ re: 1, im: 0 }, { re: 0, im: 1 }]
      const bxx = form.apply(x, x)
      expect(Math.abs(bxx.im)).toBeLessThan(1e-10)
    })

    it('should verify isHermitianForm', () => {
      const hermitianMatrix = [
        [{ re: 2, im: 0 }, { re: 1, im: 1 }],
        [{ re: 1, im: -1 }, { re: 3, im: 0 }]
      ]
      const form = sesquilinearForm(hermitianMatrix)
      expect(isHermitianForm(form)).toBe(true)
    })

    it('should check positive definiteness', () => {
      const positiveDefinite = [
        [{ re: 2, im: 0 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 3, im: 0 }]
      ]
      const form = sesquilinearForm(positiveDefinite)
      expect(isPositiveDefinite(form)).toBe(true)
    })
  })

  describe('Adjoint Operators', () => {
    it('should compute adjoint matrix (conjugate transpose)', () => {
      const matrix = [
        [{ re: 1, im: 2 }, { re: 3, im: 4 }],
        [{ re: 5, im: 6 }, { re: 7, im: 8 }]
      ]
      const adj = adjointMatrix(matrix)
      expect(adj[0][0].re).toBe(1)
      expect(adj[0][0].im).toBe(-2)
      expect(adj[0][1].re).toBe(5)
      expect(adj[0][1].im).toBe(-6)
    })

    it('should have adjoint of adjoint equal original', () => {
      const matrix = [
        [{ re: 1, im: 2 }, { re: 3, im: -1 }],
        [{ re: 0, im: 1 }, { re: 2, im: 0 }]
      ]
      const adjAdj = adjointMatrix(adjointMatrix(matrix))
      for (let i = 0; i < 2; i++) {
        for (let j = 0; j < 2; j++) {
          expect(Math.abs(matrix[i][j].re - adjAdj[i][j].re)).toBeLessThan(1e-10)
          expect(Math.abs(matrix[i][j].im - adjAdj[i][j].im)).toBeLessThan(1e-10)
        }
      }
    })

    it('should check self-adjoint (Hermitian) matrix', () => {
      const identity = [
        [{ re: 1, im: 0 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 1, im: 0 }]
      ]
      expect(isSelfAdjoint(identity)).toBe(true)
    })

    it('should check unitary matrix', () => {
      // Pauli X gate is unitary
      const pauliX = [
        [{ re: 0, im: 0 }, { re: 1, im: 0 }],
        [{ re: 1, im: 0 }, { re: 0, im: 0 }]
      ]
      expect(isUnitary(pauliX)).toBe(true)
    })

    it('should verify rotation matrix is unitary', () => {
      // Phase rotation by 90 degrees
      const rotation = [
        [{ re: 0, im: 1 }, { re: 0, im: 0 }],
        [{ re: 0, im: 0 }, { re: 0, im: 1 }]
      ]
      expect(isUnitary(rotation)).toBe(true)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createSemilinearMapsEnv()
      expect(env.has('SemilinearMap')).toBe(true)
      expect(env.has('SesquilinearForm')).toBe(true)
      expect(env.has('HermitianForm')).toBe(true)
      expect(env.has('ConjugateLinear')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runSemilinearMapsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
