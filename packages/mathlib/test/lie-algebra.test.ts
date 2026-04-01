/**
 * Tests for Lie Algebras (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLieAlgebraEnv,
  matrixLieAlgebra,
  r3CrossProduct,
  lieAnticommutativity,
  lieAlternating,
  lieJacobi,
  lieBilinearity,
  runLieAlgebraTheorems
} from '../src/Algebra/LieAlgebra'

describe('Lie Algebras', () => {
  it('should create environment', () => {
    const env = createLieAlgebraEnv()
    expect(env.has('LieAlgebra')).toBe(true)
    expect(env.has('LieBracket')).toBe(true)
    expect(env.has('LieGroup')).toBe(true)
  })

  it('should compute matrix commutator', () => {
    const gl2 = matrixLieAlgebra(2)
    const A = [[1, 2], [3, 4]]
    const B = [[0, 1], [1, 0]]
    // [A, B] = AB - BA
    const comm = gl2.bracket(A, B)
    expect(comm.length).toBe(2)
    expect(comm[0].length).toBe(2)
  })

  it('should compute R^3 cross product', () => {
    const r3 = r3CrossProduct
    // i x j = k
    expect(r3.bracket([1, 0, 0], [0, 1, 0])).toEqual([0, 0, 1])
    // j x k = i
    expect(r3.bracket([0, 1, 0], [0, 0, 1])).toEqual([1, 0, 0])
    // k x i = j
    expect(r3.bracket([0, 0, 1], [1, 0, 0])).toEqual([0, 1, 0])
  })

  it('should satisfy anticommutativity', () => {
    const gl2 = matrixLieAlgebra(2)
    const A = [[1, 2], [3, 4]]
    expect(lieAnticommutativity(gl2, A)).toBe(true)

    const r3 = r3CrossProduct
    expect(lieAnticommutativity(r3, [1, 2, 3])).toBe(true)
  })

  it('should satisfy alternating property', () => {
    const gl2 = matrixLieAlgebra(2)
    const A = [[1, 2], [3, 4]]
    const B = [[0, 1], [1, 0]]
    expect(lieAlternating(gl2, A, B)).toBe(true)
  })

  it('should satisfy Jacobi identity', () => {
    const gl2 = matrixLieAlgebra(2)
    const A = [[1, 2], [3, 4]]
    const B = [[0, 1], [1, 0]]
    const C = [[1, 0], [0, -1]]
    expect(lieJacobi(gl2, A, B, C)).toBe(true)

    const r3 = r3CrossProduct
    expect(lieJacobi(r3, [1, 0, 0], [0, 1, 0], [0, 0, 1])).toBe(true)
  })

  it('should satisfy bilinearity', () => {
    const gl2 = matrixLieAlgebra(2)
    const A = [[1, 2], [3, 4]]
    const B = [[0, 1], [1, 0]]
    expect(lieBilinearity(gl2, 2, A, B)).toBe(true)
  })

  it('should pass all Lie algebra theorem tests', () => {
    const results = runLieAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
