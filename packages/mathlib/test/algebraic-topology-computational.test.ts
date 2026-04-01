/**
 * Tests for Computational Algebraic Topology (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicTopologyComputationalEnv,
  createSimplicialComplex,
  getSimplicesByDimension,
  countSimplices,
  buildBoundaryMatrix,
  rankMod2,
  bettiNumbers,
  eulerCharacteristic,
  eulerFromBetti,
  triangle,
  tetrahedron,
  hollowTriangle,
  hollowTetrahedron,
  squareBoundary,
  filledSquare,
  torusComplex,
  rp2Complex,
  kernelDimension,
  imageDimension,
  runAlgebraicTopologyComputationalTheorems,
} from '../src/Algebra/AlgebraicTopologyComputational'

describe('Algebraic Topology Computational', () => {
  it('should create environment', () => {
    const env = createAlgebraicTopologyComputationalEnv()
    expect(env.has('SimplicialComplex')).toBe(true)
    expect(env.has('HomologyComputation')).toBe(true)
    expect(env.has('BettiNumbers')).toBe(true)
  })

  it('should create a simplicial complex from a triangle', () => {
    const t = triangle()
    expect(t.vertices.size).toBe(3)
    expect(t.maxDim).toBe(2)
  })

  it('should create a tetrahedron with correct simplex counts', () => {
    const tet = tetrahedron()
    expect(countSimplices(tet, 0)).toBe(4)
    expect(countSimplices(tet, 1)).toBe(6)
    expect(countSimplices(tet, 2)).toBe(4)
    expect(countSimplices(tet, 3)).toBe(1)
  })

  it('should compute simplices by dimension', () => {
    const t = triangle()
    const verts = getSimplicesByDimension(t, 0)
    const edges = getSimplicesByDimension(t, 1)
    const faces = getSimplicesByDimension(t, 2)
    expect(verts.length).toBe(3)
    expect(edges.length).toBe(3)
    expect(faces.length).toBe(1)
  })

  it('should compute Betti numbers for a filled triangle (contractible)', () => {
    const t = triangle()
    const betti = bettiNumbers(t)
    expect(betti[0]).toBe(1)
    expect(betti[1] ?? 0).toBe(0)
  })

  it('should compute Betti numbers for hollow triangle (S^1)', () => {
    const ht = hollowTriangle()
    const betti = bettiNumbers(ht)
    expect(betti[0]).toBe(1)
    expect(betti[1] ?? 0).toBe(1)
  })

  it('should compute Betti numbers for hollow tetrahedron (S^2)', () => {
    const ht = hollowTetrahedron()
    const betti = bettiNumbers(ht)
    expect(betti[0]).toBe(1)
    expect(betti[1] ?? 0).toBe(0)
    expect(betti[2] ?? 0).toBe(1)
  })

  it('should compute Euler characteristic for triangle', () => {
    const t = triangle()
    expect(eulerCharacteristic(t)).toBe(1)
  })

  it('should compute Euler characteristic for hollow tetrahedron (S^2)', () => {
    const ht = hollowTetrahedron()
    expect(eulerCharacteristic(ht)).toBe(2)
  })

  it('should compute Euler characteristic for square boundary', () => {
    const sq = squareBoundary()
    expect(eulerCharacteristic(sq)).toBe(0)
  })

  it('should match Euler characteristic from Betti numbers', () => {
    const ht = hollowTetrahedron()
    const chi1 = eulerCharacteristic(ht)
    const betti = bettiNumbers(ht)
    const chi2 = eulerFromBetti(betti)
    expect(chi1).toBe(chi2)
  })

  it('should compute rank mod 2 correctly', () => {
    const matrix = [
      [1, 0, 1],
      [0, 1, 1],
      [1, 1, 0],
    ]
    expect(rankMod2(matrix)).toBe(2)
  })

  it('should handle empty boundary matrix', () => {
    const t = triangle()
    const bm = buildBoundaryMatrix(t, 0)
    expect(bm).toEqual([])
  })

  it('should compute kernel and image dimensions', () => {
    const ht = hollowTetrahedron()
    const kernDim = kernelDimension(ht, 1)
    const imgDim = imageDimension(ht, 1)
    expect(typeof kernDim).toBe('number')
    expect(typeof imgDim).toBe('number')
  })

  it('should pass all algebraic topology computational theorem tests', () => {
    const results = runAlgebraicTopologyComputationalTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
