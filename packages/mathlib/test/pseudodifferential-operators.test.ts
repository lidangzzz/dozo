/**
 * Tests for Pseudodifferential Operators (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createPseudodifferentialEnv,
  laplacianSymbol,
  multiplicationSymbol,
  constantSymbol,
  isElliptic,
  composeSymbols,
  adjointSymbol,
  parametrix,
  sobolevNorm,
  verifyLaplacianElliptic,
  runPseudodifferentialTheorems
} from '../src/Analysis/PseudodifferentialOperators'

describe('Pseudodifferential Operators', () => {
  it('should create environment', () => {
    const env = createPseudodifferentialEnv()
    expect(env.has('SymbolClass')).toBe(true)
    expect(env.has('PsiDO')).toBe(true)
    expect(env.has('EllipticOperator')).toBe(true)
  })

  describe('Symbol Classes', () => {
    it('should create Laplacian symbol', () => {
      const sigma = laplacianSymbol(2)
      expect(sigma.order).toBe(2)
      expect(sigma.dimension).toBe(2)
    })

    it('should compute Laplacian symbol at origin', () => {
      const sigma = laplacianSymbol(2)
      expect(sigma.evaluate([0, 0], [0, 0])).toBe(0)
    })

    it('should compute Laplacian symbol at (3,4)', () => {
      const sigma = laplacianSymbol(2)
      expect(sigma.evaluate([0, 0], [3, 4])).toBe(25) // |(3,4)|² = 25
    })

    it('should create multiplication symbol', () => {
      const f = (x: number[]) => x[0] * x[0] + x[1] * x[1]
      const sigma = multiplicationSymbol(2, f)
      expect(sigma.order).toBe(0)
    })

    it('should compute multiplication symbol value', () => {
      const f = (x: number[]) => x[0] * x[0] + x[1] * x[1]
      const sigma = multiplicationSymbol(2, f)
      expect(sigma.evaluate([3, 4], [0, 0])).toBe(25)
    })

    it('should create constant symbol', () => {
      const poly = (xi: number[]) => xi[0] * xi[0] + xi[1] * xi[1]
      const sigma = constantSymbol(2, 2, poly)
      expect(sigma.order).toBe(2)
    })
  })

  describe('Ellipticity', () => {
    it('should verify Laplacian is elliptic', () => {
      expect(verifyLaplacianElliptic()).toBe(true)
    })

    it('should detect elliptic symbol', () => {
      const sigma = laplacianSymbol(2)
      const testPoints: { x: number[]; xi: number[] }[] = []
      for (let i = -3; i <= 3; i++) {
        for (let j = -3; j <= 3; j++) {
          testPoints.push({ x: [0, 0], xi: [i, j] })
        }
      }
      expect(isElliptic(sigma, testPoints)).toBe(true)
    })
  })

  describe('Symbol Calculus', () => {
    it('should compose symbols with correct order', () => {
      const s1 = laplacianSymbol(2)
      const s2 = laplacianSymbol(2)
      const comp = composeSymbols(s1, s2)
      expect(comp.order).toBe(4)
    })

    it('should compose symbols with correct value', () => {
      const s1 = laplacianSymbol(2)
      const s2 = laplacianSymbol(2)
      const comp = composeSymbols(s1, s2)
      const xi = [1, 1]
      const val = comp.evaluate([0, 0], xi)
      const expected = s1.evaluate([0, 0], xi) * s2.evaluate([0, 0], xi)
      expect(Math.abs(val - expected)).toBeLessThan(1e-10)
    })

    it('should compute adjoint of real symbol', () => {
      const sigma = laplacianSymbol(2)
      const adj = adjointSymbol(sigma)
      const xi = [1, 2]
      expect(Math.abs(sigma.evaluate([0, 0], xi) - adj.evaluate([0, 0], xi))).toBeLessThan(1e-10)
    })
  })

  describe('Parametrix', () => {
    it('should compute parametrix of Laplacian', () => {
      const sigma = laplacianSymbol(2)
      const param = parametrix(sigma)
      const xi = [3, 4]
      const pVal = param.evaluate([0, 0], xi)
      const expected = 1 / sigma.evaluate([0, 0], xi)
      expect(Math.abs(pVal - expected)).toBeLessThan(1e-10)
    })
  })

  describe('Sobolev Norms', () => {
    it('should compute Sobolev norm', () => {
      const f = (x: number) => Math.exp(-x * x)
      const norm = sobolevNorm(f, 0, -5, 5, 100)
      expect(norm).toBeGreaterThan(0)
      expect(isFinite(norm)).toBe(true)
    })
  })

  it('should pass all pseudodifferential operator theorem tests', () => {
    const results = runPseudodifferentialTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
