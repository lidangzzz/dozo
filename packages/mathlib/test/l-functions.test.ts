/**
 * Tests for L-Functions (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLFunctionsEnv,
  jacobiSymbol,
  quadraticCharacter,
  trivialCharacter,
  dirichletL,
  riemannZeta,
  riemannZetaAC,
  eulerProduct,
  gammaApprox,
  completedZeta,
  zetaEven,
  runLFunctionsTheorems
} from '../src/NumberTheory/LFunctions'

describe('L-Functions', () => {
  it('should create environment', () => {
    const env = createLFunctionsEnv()
    expect(env.has('LFunction')).toBe(true)
    expect(env.has('DirichletCharacter')).toBe(true)
    expect(env.has('FunctionalEquation')).toBe(true)
  })

  describe('Jacobi Symbol', () => {
    it('should compute (1/n) = 1', () => {
      expect(jacobiSymbol(1, 3)).toBe(1)
      expect(jacobiSymbol(1, 5)).toBe(1)
    })

    it('should compute (2/7) = 1 (2 is QR mod 7)', () => {
      expect(jacobiSymbol(2, 7)).toBe(1)
    })

    it('should compute (3/7)', () => {
      // 3 is not QR mod 7
      expect(jacobiSymbol(3, 7)).toBe(-1)
    })

    it('should compute (a/n) = 0 when a|n', () => {
      expect(jacobiSymbol(2, 2)).toBe(0)
      expect(jacobiSymbol(3, 9)).toBe(0)
    })
  })

  describe('Dirichlet Characters', () => {
    it('should create quadratic character mod 3', () => {
      const chi3 = quadraticCharacter(3)
      expect(chi3.modulus).toBe(3)
    })

    it('should evaluate quadratic character correctly', () => {
      const chi3 = quadraticCharacter(3)
      expect(chi3.evaluate(1)).toBe(1)
      expect(chi3.evaluate(2)).toBe(-1)
      expect(chi3.evaluate(3)).toBe(0)
    })

    it('should create trivial character', () => {
      const chi = trivialCharacter(5)
      expect(chi.evaluate(1)).toBe(1)
      expect(chi.evaluate(2)).toBe(1)
      expect(chi.evaluate(5)).toBe(0)
    })
  })

  describe('Dirichlet L-Functions', () => {
    it('should compute L(s, trivial) = ζ(s) approximately', () => {
      const trivial = trivialCharacter(1)
      const Ls = dirichletL(trivial, 2, 500)
      const zs = riemannZetaAC(2, 500)
      expect(Math.abs(Ls - zs)).toBeLessThan(0.1)
    })

    it('should compute L(1, χ_3) > 0', () => {
      const chi3 = quadraticCharacter(3)
      const L1 = dirichletL(chi3, 1, 1000)
      expect(L1).toBeGreaterThan(0)
    })
  })

  describe('Riemann Zeta', () => {
    it('should compute ζ(2) ≈ π²/6', () => {
      const z2 = riemannZetaAC(2)
      expect(Math.abs(z2 - Math.PI * Math.PI / 6)).toBeLessThan(0.01)
    })

    it('should compute ζ(4) ≈ π⁴/90', () => {
      const z4 = riemannZetaAC(4)
      expect(Math.abs(z4 - Math.PI * Math.PI * Math.PI * Math.PI / 90)).toBeLessThan(0.001)
    })

    it('should compute zetaEven(1) = π²/6 exactly', () => {
      const z2 = zetaEven(1)
      expect(Math.abs(z2 - Math.PI * Math.PI / 6)).toBeLessThan(1e-10)
    })
  })

  describe('Gamma Function', () => {
    it('should compute Γ(1) = 1', () => {
      expect(Math.abs(gammaApprox(1) - 1)).toBeLessThan(0.01)
    })

    it('should compute Γ(1/2) = √π', () => {
      expect(Math.abs(gammaApprox(0.5) - Math.sqrt(Math.PI))).toBeLessThan(0.01)
    })

    it('should compute Γ(2) = 1', () => {
      expect(Math.abs(gammaApprox(2) - 1)).toBeLessThan(0.01)
    })
  })

  describe('Euler Product', () => {
    it('should approximate L-function via Euler product', () => {
      const chi3 = quadraticCharacter(3)
      const lFunc = dirichletL(chi3, 2, 500)
      const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
      const eulerProd = eulerProduct(chi3, 2, primes)
      expect(Math.abs(lFunc - eulerProd) / Math.abs(lFunc)).toBeLessThan(0.1)
    })
  })

  describe('Completed Zeta', () => {
    it('should compute completed zeta at s=1/2', () => {
      const lambda = completedZeta(0.5)
      expect(typeof lambda).toBe('number')
      expect(isFinite(lambda)).toBe(true)
    })
  })

  it('should pass all L-functions theorem tests', () => {
    const results = runLFunctionsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
