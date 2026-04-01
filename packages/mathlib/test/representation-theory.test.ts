/**
 * Tests for Representation Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createRepresentationTheoryEnv,
  trivialRepresentation,
  signRepresentation,
  regularRepresentation,
  character,
  characterInnerProduct,
  isIrreducible,
  decomposeRepresentation,
  schursLemma,
  characterOrthogonality,
  dimensionTheorem,
  cyclicGroupRepresentation,
  s3Group,
  s3Irreps,
  runRepresentationTheoryTheorems
} from '../src/Algebra/RepresentationTheory'

describe('Representation Theory', () => {
  it('should create environment', () => {
    const env = createRepresentationTheoryEnv()
    expect(env.has('Representation')).toBe(true)
    expect(env.has('Character')).toBe(true)
    expect(env.has('Irreducible')).toBe(true)
  })

  it('should create trivial representation', () => {
    const rep = trivialRepresentation(4)
    expect(rep.dimension).toBe(1)
    expect(rep.groupOrder).toBe(4)
    const chi = character(rep)
    expect(chi.every(c => c === 1)).toBe(true)
  })

  it('should create sign representation', () => {
    const rep = signRepresentation([1, -1, -1, 1])
    expect(rep.dimension).toBe(1)
    const chi = character(rep)
    expect(chi).toEqual([1, -1, -1, 1])
  })

  it('should compute character inner product', () => {
    const chi1 = [1, 1, 1]
    const chi2 = [1, -1, 1]
    expect(characterInnerProduct(chi1, chi1, 3)).toBeCloseTo(1, 5)
    expect(characterInnerProduct(chi1, chi2, 3)).toBeCloseTo(1 / 3, 5)
  })

  it('should check irreducibility', () => {
    const trivial = trivialRepresentation(4)
    expect(isIrreducible(trivial)).toBe(true)
  })

  it('should verify S_3 structure', () => {
    const s3 = s3Group()
    expect(s3.length).toBe(6) // |S_3| = 3! = 6
  })

  it('should verify S_3 irreps', () => {
    const irreps = s3Irreps()
    expect(irreps.length).toBe(3)
    expect(irreps[0].dimension).toBe(1) // trivial
    expect(irreps[1].dimension).toBe(1) // sign
    expect(irreps[2].dimension).toBe(2) // standard
  })

  it('should verify dimension theorem for S_3', () => {
    const irreps = s3Irreps()
    // 1^2 + 1^2 + 2^2 = 6 = |S_3|
    expect(dimensionTheorem(irreps, 6)).toBe(true)
  })

  it('should verify character orthogonality for S_3', () => {
    const irreps = s3Irreps()
    expect(characterOrthogonality(irreps)).toBe(true)
  })

  it('should decompose regular representation of S_3', () => {
    const perms = s3Group()
    const regRep = regularRepresentation(perms)
    const irreps = s3Irreps()
    const decomp = decomposeRepresentation(regRep, irreps)
    expect(decomp[0]).toBe(1) // 1 copy of trivial
    expect(decomp[1]).toBe(1) // 1 copy of sign
    expect(decomp[2]).toBe(2) // 2 copies of standard
  })

  it('should create cyclic group representation', () => {
    const rep = cyclicGroupRepresentation(4, 1)
    expect(rep.dimension).toBe(2)
    expect(rep.groupOrder).toBe(4)
  })

  it('should pass all representation theory theorem tests', () => {
    const results = runRepresentationTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
