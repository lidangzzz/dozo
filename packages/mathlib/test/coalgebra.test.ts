/**
 * Tests for Coalgebra, Frobenius Algebras, Hopf Algebras
 */

import { describe, it, expect } from 'vitest'
import {
  createCoAlgebraEnv,
  comultiplyMatrix,
  counitMatrix,
  isCoassociative,
  isFrobenius,
  sweedlerNotation,
  hopfAlgebraCheck,
  antipode,
  runCoAlgebraTheorems,
} from '../src/Algebra/CoAlgebra'

describe('CoAlgebra', () => {
  it('should create environment', () => {
    const env = createCoAlgebraEnv()
    expect(env.has('CoAlgebra')).toBe(true)
    expect(env.has('Comultiplication')).toBe(true)
    expect(env.has('Counit')).toBe(true)
    expect(env.has('FrobeniusAlgebra')).toBe(true)
    expect(env.has('HopfAlgebra')).toBe(true)
  })

  it('should compute counit (trace) of a matrix', () => {
    expect(counitMatrix([[1, 2], [3, 4]])).toBe(5)
    expect(counitMatrix([[0, 0], [0, 0]])).toBe(0)
    expect(counitMatrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]])).toBe(3)
  })

  it('should verify counit linearity', () => {
    const A = [[1, 2], [3, 4]]
    const B = [[5, 6], [7, 8]]
    const AB = [[6, 8], [10, 12]]
    expect(counitMatrix(AB)).toBeCloseTo(counitMatrix(A) + counitMatrix(B), 10)
  })

  it('should compute comultiplication', () => {
    const M = [[1, 0], [0, 1]]
    const terms = comultiplyMatrix(M)
    expect(terms.length).toBeGreaterThan(0)
  })

  it('should check coassociativity for identity', () => {
    expect(isCoassociative([[1, 0], [0, 1]])).toBe(true)
  })

  it('should check coassociativity for general matrix', () => {
    expect(isCoassociative([[1, 2], [3, 4]])).toBe(true)
  })

  it('should check Frobenius condition', () => {
    expect(isFrobenius([[1, 0], [0, 1]])).toBe(true)
  })

  it('should compute Sweedler notation components', () => {
    const M = [[1, 2], [3, 4]]
    const sw = sweedlerNotation(M)
    expect(sw.length).toBe(2)
    expect(sw[0].c1.length).toBe(2)
    expect(sw[0].c2[0].length).toBe(2)
  })

  it('should compute antipode (transpose)', () => {
    const M = [[1, 2], [3, 4]]
    const S = antipode(M)
    expect(S[0][1]).toBe(3)
    expect(S[1][0]).toBe(2)
  })

  it('should verify antipode is involution', () => {
    const M = [[1, 2], [3, 4]]
    const SS = antipode(antipode(M))
    expect(SS[0][0]).toBeCloseTo(M[0][0], 10)
    expect(SS[0][1]).toBeCloseTo(M[0][1], 10)
  })

  it('should check Hopf algebra for identity matrix', () => {
    expect(hopfAlgebraCheck([[1, 0], [0, 1]])).toBe(true)
  })

  it('should pass all coalgebra theorem tests', () => {
    const results = runCoAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
