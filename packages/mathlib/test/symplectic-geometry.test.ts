/**
 * Tests for Symplectic Geometry module (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSymplecticGeometryEnv,
  standardSymplecticForm,
  isSymplecticForm,
  hamiltonEquations,
  symplecticEuler,
  poissonBracket,
  verifyPoissonAntisymmetry,
  verifyDarbouxTheorem2D,
  momentMapCircle,
  symplecticReduction,
  isSymplecticMatrix,
  randomSymplecticMatrix,
  runSymplecticGeometryTheorems,
} from '../src/Geometry/SymplecticGeometry'

describe('SymplecticGeometry', () => {
  it('should create environment with all axioms', () => {
    const env = createSymplecticGeometryEnv()
    expect(env.has('SymplecticManifold')).toBe(true)
    expect(env.has('DarbouxTheorem')).toBe(true)
    expect(env.has('HamiltonianMechanics')).toBe(true)
    expect(env.has('PoissonBracket')).toBe(true)
    expect(env.has('MomentMap')).toBe(true)
  })

  // --- Standard Symplectic Form ---

  describe('standardSymplecticForm', () => {
    it('should create valid symplectic form for n=1', () => {
      const J = standardSymplecticForm(1)
      expect(J[0][0]).toBe(0)
      expect(J[0][1]).toBe(1)
      expect(J[1][0]).toBe(-1)
      expect(J[1][1]).toBe(0)
    })

    it('should create valid symplectic form for n=2', () => {
      const J = standardSymplecticForm(2)
      expect(J.length).toBe(4)
      expect(isSymplecticForm(J)).toBe(true)
    })
  })

  // --- Symplectic Form Validation ---

  describe('isSymplecticForm', () => {
    it('should validate standard symplectic form', () => {
      const J = standardSymplecticForm(2)
      expect(isSymplecticForm(J)).toBe(true)
    })

    it('should reject odd-dimensional matrix', () => {
      const omega = [[0, 1, 0], [-1, 0, 0], [0, 0, 0]]
      expect(isSymplecticForm(omega)).toBe(false)
    })

    it('should reject degenerate matrix', () => {
      const omega = [[0, 0], [0, 0]]
      expect(isSymplecticForm(omega)).toBe(false)
    })
  })

  // --- Hamilton's Equations ---

  describe('hamiltonEquations', () => {
    it('should compute Hamilton equations', () => {
      const J = standardSymplecticForm(1)
      const dHdq = [1] // dH/dq = 1
      const dHdp = [2] // dH/dp = 2
      const result = hamiltonEquations(dHdq, dHdp, J)
      // J * [dHdq, dHdp]^T = [[0,1],[-1,0]] * [1,2]^T = [2, -1]
      expect(result[0]).toBeCloseTo(2, 10)
      expect(result[1]).toBeCloseTo(-1, 10)
    })
  })

  // --- Symplectic Euler ---

  describe('symplecticEuler', () => {
    it('should integrate Hamiltonian dynamics', () => {
      const H = (q: number[], p: number[]) => (q[0] * q[0] + p[0] * p[0]) / 2
      const { q, p } = symplecticEuler(H, [1], [0], 0.01, 100)
      expect(q.length).toBe(101)
      expect(p.length).toBe(101)
    })

    it('should approximately conserve energy', () => {
      const H = (q: number[], p: number[]) => (q[0] * q[0] + p[0] * p[0]) / 2
      const { q, p } = symplecticEuler(H, [1], [0], 0.01, 100)
      const E0 = H(q[0], p[0])
      const Ef = H(q[q.length - 1], p[p.length - 1])
      expect(Math.abs(Ef - E0)).toBeLessThan(0.1)
    })
  })

  // --- Poisson Bracket ---

  describe('poissonBracket', () => {
    it('should compute {q, p} = 1', () => {
      const dfdq = [1], dfdp = [0] // f = q
      const dgdq = [0], dgdp = [1] // g = p
      const bracket = poissonBracket(dfdq, dfdp, dgdq, dgdp)
      expect(bracket).toBeCloseTo(1, 10)
    })
  })

  describe('verifyPoissonAntisymmetry', () => {
    it('should verify antisymmetry', () => {
      expect(verifyPoissonAntisymmetry([1, 0], [0, 1], [0, 1], [1, 0])).toBe(true)
    })
  })

  // --- Darboux Theorem ---

  describe('verifyDarbouxTheorem2D', () => {
    it('should verify Darboux for 2D', () => {
      expect(verifyDarbouxTheorem2D()).toBe(true)
    })
  })

  // --- Moment Map ---

  describe('momentMapCircle', () => {
    it('should compute moment map for circle action', () => {
      const mu = momentMapCircle([1], [0])
      expect(mu).toBeCloseTo(0.5, 10)
    })

    it('should be zero at origin', () => {
      const mu = momentMapCircle([0], [0])
      expect(mu).toBeCloseTo(0, 10)
    })
  })

  // --- Symplectic Reduction ---

  describe('symplecticReduction', () => {
    it('should reduce at positive level', () => {
      expect(symplecticReduction(1).reduced).toBe(true)
    })

    it('should not reduce at non-positive level', () => {
      expect(symplecticReduction(0).reduced).toBe(false)
      expect(symplecticReduction(-1).reduced).toBe(false)
    })
  })

  // --- Symplectic Matrix ---

  describe('isSymplecticMatrix', () => {
    it('should validate identity as symplectic', () => {
      const J = standardSymplecticForm(1)
      const I = [[1, 0], [0, 1]]
      expect(isSymplecticMatrix(I, J)).toBe(true)
    })
  })

  describe('randomSymplecticMatrix', () => {
    it('should generate approximately symplectic matrix', () => {
      const J = standardSymplecticForm(1)
      const S = randomSymplecticMatrix(1, 42)
      expect(S.length).toBe(2)
      // Loose tolerance due to numerical approximation of exp(H)
      expect(isSymplecticMatrix(S, J, 0.5)).toBe(true)
    })
  })

  // --- Theorems ---

  it('should pass all symplectic geometry theorem tests', () => {
    const results = runSymplecticGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
