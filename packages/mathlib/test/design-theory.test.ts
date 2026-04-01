/**
 * Tests for Design Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDesignTheoryEnv,
  isBIBD,
  bibdRelationsCheck,
  isSteinerTripleSystem,
  steinerTripleSystem,
  isHadamardMatrix,
  hadamardSylvester,
  isLatinSquare,
  latinSquare,
  areOrthogonalLatinSquares,
  mols,
  fanoPlane,
  isProjectivePlane,
  projectivePlaneSize,
  fisherInequality,
  bruckRyserChowlaCheck,
  isDifferenceSet,
  differenceSet,
  isSymmetricDesign,
  runDesignTheoryTheorems
} from '../src/Combinatorics/DesignTheory'

describe('Design Theory', () => {
  it('should create environment', () => {
    const env = createDesignTheoryEnv()
    expect(env.has('Design')).toBe(true)
    expect(env.has('Block')).toBe(true)
    expect(env.has('Point')).toBe(true)
    expect(env.has('Incidence')).toBe(true)
    expect(env.has('BIBD')).toBe(true)
    expect(env.has('SteinerSystem')).toBe(true)
    expect(env.has('HadamardMatrix')).toBe(true)
    expect(env.has('LatinSquare')).toBe(true)
    expect(env.has('ProjectivePlane')).toBe(true)
    expect(env.has('DifferenceSet')).toBe(true)
  })

  // BIBD tests
  it('should verify Fano plane as a BIBD(7,7,3,3,1)', () => {
    const incidence = [
      [1, 1, 1, 0, 0, 0, 0],
      [1, 0, 0, 1, 1, 0, 0],
      [1, 0, 0, 0, 0, 1, 1],
      [0, 1, 0, 1, 0, 1, 0],
      [0, 1, 0, 0, 1, 0, 1],
      [0, 0, 1, 1, 0, 0, 1],
      [0, 0, 1, 0, 1, 1, 0]
    ]
    expect(isBIBD(incidence, { v: 7, b: 7, k: 3, r: 3, lambda: 1 })).toBe(true)
  })

  it('should verify BIBD parameter relations', () => {
    // bk = vr, r(k-1) = lambda(v-1)
    expect(bibdRelationsCheck({ v: 7, b: 7, k: 3, r: 3, lambda: 1 })).toBe(true)
    expect(bibdRelationsCheck({ v: 6, b: 10, k: 3, r: 5, lambda: 2 })).toBe(true)
    expect(bibdRelationsCheck({ v: 5, b: 10, k: 3, r: 6, lambda: 3 })).toBe(true)
  })

  it('should reject invalid BIBD parameters', () => {
    expect(bibdRelationsCheck({ v: 5, b: 5, k: 3, r: 3, lambda: 1 })).toBe(false)
  })

  // Steiner triple system tests
  it('should verify Steiner triple system STS(7)', () => {
    const triples = steinerTripleSystem(7)
    expect(triples.length).toBe(7)
    expect(isSteinerTripleSystem(7, triples)).toBe(true)
  })

  it('should verify Steiner triple system STS(9)', () => {
    const triples = steinerTripleSystem(9)
    expect(triples.length).toBe(12)
    expect(isSteinerTripleSystem(9, triples)).toBe(true)
  })

  it('should construct STS(13)', () => {
    const triples = steinerTripleSystem(13)
    expect(isSteinerTripleSystem(13, triples)).toBe(true)
  })

  it('should reject invalid Steiner triple system orders', () => {
    expect(steinerTripleSystem(2)).toEqual([])
    expect(steinerTripleSystem(4)).toEqual([])
    expect(steinerTripleSystem(5)).toEqual([])
  })

  // Hadamard matrix tests
  it('should verify Hadamard matrix of order 2', () => {
    const H = [[1, 1], [1, -1]]
    expect(isHadamardMatrix(H)).toBe(true)
  })

  it('should construct Sylvester Hadamard matrices', () => {
    expect(isHadamardMatrix(hadamardSylvester(1))).toBe(true)
    expect(isHadamardMatrix(hadamardSylvester(2))).toBe(true)
    expect(isHadamardMatrix(hadamardSylvester(4))).toBe(true)
    expect(isHadamardMatrix(hadamardSylvester(8))).toBe(true)
    expect(isHadamardMatrix(hadamardSylvester(16))).toBe(true)
  })

  it('should reject non-Hadamard matrices', () => {
    expect(isHadamardMatrix([[1, 1], [1, 1]])).toBe(false)
    expect(isHadamardMatrix([[1, 0], [0, 1]])).toBe(false)
  })

  // Latin square tests
  it('should construct valid Latin squares', () => {
    for (let n = 1; n <= 6; n++) {
      expect(isLatinSquare(latinSquare(n))).toBe(true)
    }
  })

  it('should detect invalid Latin squares', () => {
    expect(isLatinSquare([[1, 1], [1, 1]])).toBe(false)
    expect(isLatinSquare([[0, 0], [0, 0]])).toBe(false)
  })

  it('should verify orthogonal Latin squares', () => {
    const pair = mols(3)
    expect(pair).not.toBeNull()
    if (pair) {
      expect(isLatinSquare(pair[0])).toBe(true)
      expect(isLatinSquare(pair[1])).toBe(true)
      expect(areOrthogonalLatinSquares(pair[0], pair[1])).toBe(true)
    }
  })

  it('should verify orthogonal Latin squares of order 5', () => {
    const pair = mols(5)
    expect(pair).not.toBeNull()
    if (pair) {
      expect(areOrthogonalLatinSquares(pair[0], pair[1])).toBe(true)
    }
  })

  it('should detect non-orthogonal Latin squares', () => {
    const L = latinSquare(3)
    expect(areOrthogonalLatinSquares(L, L)).toBe(false)
  })

  // Projective plane tests
  it('should verify Fano plane as projective plane of order 2', () => {
    const fano = fanoPlane()
    expect(fano.points.length).toBe(7)
    expect(fano.lines.length).toBe(7)
    expect(isProjectivePlane(fano.points.length, fano.lines, 2)).toBe(true)
  })

  it('should compute projective plane sizes', () => {
    expect(projectivePlaneSize(2)).toBe(7)
    expect(projectivePlaneSize(3)).toBe(13)
    expect(projectivePlaneSize(4)).toBe(21)
  })

  // Fisher's inequality tests
  it('should verify Fisher inequality for BIBDs', () => {
    // Symmetric design: b = v (equality)
    expect(fisherInequality({ v: 7, b: 7, k: 3, r: 3, lambda: 1 })).toBe(true)
    // Non-symmetric: b > v
    expect(fisherInequality({ v: 6, b: 10, k: 3, r: 5, lambda: 2 })).toBe(true)
  })

  // Bruck-Ryser-Chowla tests
  it('should verify Bruck-Ryser-Chowla conditions', () => {
    expect(bruckRyserChowlaCheck(7, 3, 1)).toBe(true) // v odd
    expect(bruckRyserChowlaCheck(4, 3, 2)).toBe(true) // v even, k-lambda=1 is perfect square
  })

  // Difference set tests
  it('should verify difference sets', () => {
    expect(isDifferenceSet([0, 1, 3], 7, 3, 1)).toBe(true)
    expect(isDifferenceSet([0, 1, 3, 9], 13, 4, 1)).toBe(true)
  })

  it('should construct known difference sets', () => {
    const ds = differenceSet(7, 3, 1)
    expect(ds).not.toBeNull()
    expect(isDifferenceSet(ds!, 7, 3, 1)).toBe(true)

    const ds2 = differenceSet(13, 4, 1)
    expect(ds2).not.toBeNull()
    expect(isDifferenceSet(ds2!, 13, 4, 1)).toBe(true)
  })

  // Symmetric design tests
  it('should identify symmetric designs', () => {
    expect(isSymmetricDesign({ v: 7, b: 7, k: 3, r: 3, lambda: 1 })).toBe(true)
    expect(isSymmetricDesign({ v: 6, b: 10, k: 3, r: 5, lambda: 2 })).toBe(false)
  })

  it('should pass all theorem tests', () => {
    const results = runDesignTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
