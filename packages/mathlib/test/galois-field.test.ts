/**
 * Tests for Linear Algebra Galois Field operations
 */

import { describe, it, expect } from 'vitest'
import {
  createGaloisFieldEnv,
  gfAdd,
  gfSub,
  gfMul,
  gfDiv,
  gfInv,
  gfPow,
  gfPoly,
  gfMatrixAdd,
  gfMatrixMul,
  gfMatrixInv,
  gfDeterminant,
  gfRank,
  gfSolve,
  gfEigenvalues,
  gfCharacteristicPoly,
  createGF,
  runGaloisFieldTheorems,
} from '../src/LinearAlgebra/GaloisField.js'

describe('Galois Field (LinearAlgebra)', () => {
  it('should create Galois field environment', () => {
    const env = createGaloisFieldEnv()
    expect(env.has('GaloisField')).toBe(true)
    expect(env.has('FieldExtension')).toBe(true)
    expect(env.has('FiniteFieldMatrix')).toBe(true)
  })

  // GF(p) arithmetic tests (using p=7)
  it('should perform GF(p) addition', () => {
    expect(gfAdd(3, 5, 7)).toBe(1)   // 3+5=8 mod 7 = 1
    expect(gfAdd(0, 0, 7)).toBe(0)
    expect(gfAdd(6, 6, 7)).toBe(5)   // 12 mod 7 = 5
  })

  it('should perform GF(p) subtraction', () => {
    expect(gfSub(3, 5, 7)).toBe(5)   // 3-5 = -2 mod 7 = 5
    expect(gfSub(5, 3, 7)).toBe(2)
    expect(gfSub(0, 1, 7)).toBe(6)
  })

  it('should perform GF(p) multiplication', () => {
    expect(gfMul(3, 5, 7)).toBe(1)   // 15 mod 7 = 1
    expect(gfMul(2, 3, 7)).toBe(6)
    expect(gfMul(0, 5, 7)).toBe(0)
    expect(gfMul(6, 6, 7)).toBe(1)   // 36 mod 7 = 1
  })

  it('should perform GF(p) division', () => {
    expect(gfDiv(1, 3, 7)).toBe(5)   // 1 * 3^{-1} = 1 * 5 = 5 (since 3*5=15=1 mod 7)
    expect(gfDiv(6, 2, 7)).toBe(3)   // 6 * 4 = 24 = 3 mod 7 (since 2*4=8=1 mod 7)
  })

  it('should compute GF(p) inverse', () => {
    // a * a^{-1} = 1 mod p
    for (let a = 1; a < 7; a++) {
      expect(gfMul(a, gfInv(a, 7), 7)).toBe(1)
    }
  })

  it('should compute GF(p) exponentiation', () => {
    expect(gfPow(2, 3, 7)).toBe(1)   // 8 mod 7 = 1
    expect(gfPow(3, 0, 7)).toBe(1)
    expect(gfPow(3, 1, 7)).toBe(3)
    expect(gfPow(2, 10, 7)).toBe(2)  // 1024 mod 7 = 2
  })

  it('should verify Fermat\'s little theorem', () => {
    // a^{p-1} = 1 mod p for a != 0
    for (let a = 1; a < 7; a++) {
      expect(gfPow(a, 6, 7)).toBe(1)
    }
    // Also test with p=5
    for (let a = 1; a < 5; a++) {
      expect(gfPow(a, 4, 5)).toBe(1)
    }
  })

  it('should evaluate polynomials in GF(p)', () => {
    // p(x) = x^2 + 1 in GF(5): p(2) = 4+1 = 0
    expect(gfPoly([1, 0, 1], 2, 5)).toBe(0)
    // p(0) = 1
    expect(gfPoly([1, 0, 1], 0, 5)).toBe(1)
    // p(1) = 2
    expect(gfPoly([1, 0, 1], 1, 5)).toBe(2)
  })

  // Matrix operations over GF(p)
  it('should add matrices over GF(p)', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [0, 1]]
    const C = gfMatrixAdd(A, B, 7)
    expect(C[0][0]).toBe(6)
    expect(C[0][1]).toBe(1)   // 8 mod 7 = 1
    expect(C[1][0]).toBe(3)
    expect(C[1][1]).toBe(5)
  })

  it('should multiply matrices over GF(p)', () => {
    const A = [[1, 2], [3, 4]]
    const I = [[1, 0], [0, 1]]
    const AI = gfMatrixMul(A, I, 7)
    expect(AI[0][0]).toBe(1)
    expect(AI[0][1]).toBe(2)
    expect(AI[1][0]).toBe(3)
    expect(AI[1][1]).toBe(4)

    // A*A in GF(7)
    const AA = gfMatrixMul(A, A, 7)
    // [[1+6, 2+8], [3+12, 6+16]] = [[7, 10], [15, 22]] mod 7 = [[0, 3], [1, 1]]
    expect(AA[0][0]).toBe(0)
    expect(AA[0][1]).toBe(3)
    expect(AA[1][0]).toBe(1)
    expect(AA[1][1]).toBe(1)
  })

  it('should compute matrix inverse over GF(p)', () => {
    const A = [[1, 1], [0, 1]]
    const Ainv = gfMatrixInv(A, 7)
    // Inverse of [[1,1],[0,1]] is [[1,-1],[0,1]] = [[1,6],[0,1]] mod 7
    expect(Ainv[0][0]).toBe(1)
    expect(Ainv[0][1]).toBe(6)
    expect(Ainv[1][0]).toBe(0)
    expect(Ainv[1][1]).toBe(1)

    // Verify A * A^{-1} = I
    const prod = gfMatrixMul(A, Ainv, 7)
    expect(prod[0][0]).toBe(1)
    expect(prod[0][1]).toBe(0)
    expect(prod[1][0]).toBe(0)
    expect(prod[1][1]).toBe(1)
  })

  it('should compute determinant over GF(p)', () => {
    expect(gfDeterminant([[1, 0], [0, 1]], 7)).toBe(1)
    expect(gfDeterminant([[2, 0], [0, 3]], 7)).toBe(6) // 6 mod 7
    expect(gfDeterminant([[1, 1], [1, 1]], 7)).toBe(0)
    // 3x3 identity
    expect(gfDeterminant([[1, 0, 0], [0, 1, 0], [0, 0, 1]], 7)).toBe(1)
  })

  it('should compute rank over GF(p)', () => {
    expect(gfRank([[1, 0], [0, 1]], 7)).toBe(2)
    expect(gfRank([[1, 1], [1, 1]], 7)).toBe(1)
    expect(gfRank([[0, 0], [0, 0]], 7)).toBe(0)
    expect(gfRank([[1, 2, 3], [4, 5, 6], [7, 8, 9]], 11)).toBe(2)
  })

  it('should solve linear systems over GF(p)', () => {
    // x + y = 3, 2x + y = 5 in GF(7)
    // Subtract: x = 2, then y = 1
    const sol = gfSolve([[1, 1], [2, 1]], [3, 5], 7)
    // Verify: 1*sol[0] + 1*sol[1] = 3 and 2*sol[0] + 1*sol[1] = 5 mod 7
    expect(gfAdd(gfMul(1, sol[0], 7), gfMul(1, sol[1], 7), 7)).toBe(3)
    expect(gfAdd(gfMul(2, sol[0], 7), gfMul(1, sol[1], 7), 7)).toBe(5)

    // Identity solve
    const sol2 = gfSolve([[1, 0], [0, 1]], [3, 5], 7)
    expect(sol2[0]).toBe(3)
    expect(sol2[1]).toBe(5)
  })

  it('should compute characteristic polynomial over GF(p)', () => {
    // Identity 2x2: char poly = (1-x)^2 = x^2 - 2x + 1
    // In our format [a0, a1, a2]: [1, -2, 1] = [1, 5, 1] mod 7
    const charPoly = gfCharacteristicPoly([[1, 0], [0, 1]], 7)
    expect(charPoly.length).toBe(3) // degree 2 polynomial has 3 coefficients
    // Verify at x=1: should be 0 (eigenvalue 1)
    expect(gfPoly(charPoly, 1, 7)).toBe(0)
  })

  it('should find eigenvalues over GF(p)', () => {
    // Identity has eigenvalue 1 (with multiplicity)
    const eigs = gfEigenvalues([[1, 0], [0, 1]], 7)
    expect(eigs).toContain(1)

    // [[2,0],[0,3]] in GF(7) has eigenvalues 2 and 3
    const eigs2 = gfEigenvalues([[2, 0], [0, 3]], 7)
    expect(eigs2).toContain(2)
    expect(eigs2).toContain(3)
  })

  it('should create GF helper object', () => {
    const gf = createGF(5)
    expect(gf.p).toBe(5)
    expect(gf.add(2, 3)).toBe(0)   // 5 mod 5 = 0
    expect(gf.sub(1, 3)).toBe(3)   // -2 mod 5 = 3
    expect(gf.mul(2, 3)).toBe(1)   // 6 mod 5 = 1
    expect(gf.div(1, 2)).toBe(3)   // 1 * 3 = 3 (since 2*3=6=1 mod 5)
    expect(gf.inv(2)).toBe(3)
    expect(gf.pow(2, 3)).toBe(3)   // 8 mod 5 = 3
    expect(gf.neg(2)).toBe(3)      // -2 mod 5 = 3
  })

  it('should throw for invalid primes', () => {
    expect(() => createGF(1)).toThrow()
    expect(() => createGF(4)).toThrow()
    expect(() => createGF(6)).toThrow()
  })

  it('should handle operations in GF(2)', () => {
    const p = 2
    expect(gfAdd(0, 0, p)).toBe(0)
    expect(gfAdd(0, 1, p)).toBe(1)
    expect(gfAdd(1, 1, p)).toBe(0)
    expect(gfMul(0, 1, p)).toBe(0)
    expect(gfMul(1, 1, p)).toBe(1)
    expect(gfInv(1, p)).toBe(1)
  })

  it('should handle operations in GF(3)', () => {
    const p = 3
    expect(gfAdd(1, 2, p)).toBe(0)
    expect(gfMul(2, 2, p)).toBe(1)
    expect(gfInv(2, p)).toBe(2) // 2*2 = 4 = 1 mod 3
  })

  it('should pass all Galois field theorem tests', () => {
    const results = runGaloisFieldTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
