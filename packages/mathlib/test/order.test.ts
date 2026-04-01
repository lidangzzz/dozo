/**
 * Tests for Order operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createOrderEnv,
  ord,
  le,
  lt,
  eq,
  ge,
  gt,
  partialOrder,
  leRefl,
  leTrans,
  leAntisymm,
  ltIrrfl,
  ltTrans,
  ltAsymm,
  linearOrder,
  tot,
  trichotomy,
  min,
  max,
  minLeLeft,
  minLeRight,
  maxGeLeft,
  maxGeRight,
  minComm,
  maxComm,
  minIdem,
  maxIdem,
  minAssoc,
  maxAssoc,
  lattice,
  infLeLeft,
  infLeRight,
  leSupLeft,
  leSupRight,
  infComm,
  supComm,
  infAssoc,
  supAssoc,
  infIdem,
  supIdem,
  infAbsorbSup,
  supAbsorbInf,
  numberOrd,
  numberPartialOrder,
  numberLinearOrder,
  numberLattice,
  stringOrd,
  booleanOrd,
  runOrderTheorems
} from '../src/Order/Lattice'

describe('Order operations', () => {
  it('should create environment with Order definitions', () => {
    const env = createOrderEnv()
    expect(env.has('LE')).toBe(true)
    expect(env.has('LT')).toBe(true)
    expect(env.has('min')).toBe(true)
    expect(env.has('max')).toBe(true)
  })

  it('should compare correctly', () => {
    expect(le(numberOrd, 1, 2)).toBe(true)
    expect(le(numberOrd, 2, 2)).toBe(true)
    expect(le(numberOrd, 3, 2)).toBe(false)
    expect(lt(numberOrd, 1, 2)).toBe(true)
    expect(lt(numberOrd, 2, 2)).toBe(false)
    expect(eq(numberOrd, 2, 2)).toBe(true)
    expect(eq(numberOrd, 1, 2)).toBe(false)
    expect(ge(numberOrd, 2, 1)).toBe(true)
    expect(gt(numberOrd, 2, 1)).toBe(true)
  })

  it('should satisfy partial order laws', () => {
    // Reflexivity
    expect(leRefl(numberPartialOrder, 5)).toBe(true)
    expect(leRefl(numberPartialOrder, 0)).toBe(true)
    expect(leRefl(numberPartialOrder, -10)).toBe(true)

    // Transitivity
    expect(leTrans(numberPartialOrder, 1, 2, 3)).toBe(true)
    expect(leTrans(numberPartialOrder, 3, 2, 1)).toBe(true)

    // Antisymmetry
    expect(leAntisymm(numberPartialOrder, 5, 5)).toBe(true)

    // Irreflexivity of lt
    expect(ltIrrfl(numberPartialOrder, 5)).toBe(true)

    // Transitivity of lt
    expect(ltTrans(numberPartialOrder, 1, 2, 3)).toBe(true)

    // Asymmetry of lt
    expect(ltAsymm(numberPartialOrder, 1, 2)).toBe(true)
  })

  it('should satisfy linear order laws', () => {
    // Totality
    expect(tot(numberLinearOrder, 1, 2)).toBe(true)
    expect(tot(numberLinearOrder, 2, 1)).toBe(true)
    expect(tot(numberLinearOrder, 1, 1)).toBe(true)

    // Trichotomy
    expect(trichotomy(numberLinearOrder, 1, 2)).toBe(true)
    expect(trichotomy(numberLinearOrder, 2, 2)).toBe(true)
    expect(trichotomy(numberLinearOrder, 3, 2)).toBe(true)
  })

  it('should compute min and max correctly', () => {
    expect(min(numberOrd, 1, 2)).toBe(1)
    expect(min(numberOrd, 2, 1)).toBe(1)
    expect(min(numberOrd, 2, 2)).toBe(2)
    expect(max(numberOrd, 1, 2)).toBe(2)
    expect(max(numberOrd, 2, 1)).toBe(2)
    expect(max(numberOrd, 2, 2)).toBe(2)
  })

  it('should satisfy min/max laws', () => {
    // Bounds
    expect(minLeLeft(numberOrd, 1, 2)).toBe(true)
    expect(minLeRight(numberOrd, 1, 2)).toBe(true)
    expect(maxGeLeft(numberOrd, 1, 2)).toBe(true)
    expect(maxGeRight(numberOrd, 1, 2)).toBe(true)

    // Commutativity
    expect(minComm(numberOrd, 1, 2)).toBe(true)
    expect(maxComm(numberOrd, 1, 2)).toBe(true)

    // Idempotency
    expect(minIdem(numberOrd, 5)).toBe(true)
    expect(maxIdem(numberOrd, 5)).toBe(true)

    // Associativity
    expect(minAssoc(numberOrd, 1, 2, 3)).toBe(true)
    expect(maxAssoc(numberOrd, 1, 2, 3)).toBe(true)
  })

  it('should satisfy lattice laws', () => {
    // Bounds
    expect(infLeLeft(numberLattice, 1, 2)).toBe(true)
    expect(infLeRight(numberLattice, 1, 2)).toBe(true)
    expect(leSupLeft(numberLattice, 1, 2)).toBe(true)
    expect(leSupRight(numberLattice, 1, 2)).toBe(true)

    // Commutativity
    expect(infComm(numberLattice, 1, 2)).toBe(true)
    expect(supComm(numberLattice, 1, 2)).toBe(true)

    // Associativity
    expect(infAssoc(numberLattice, 1, 2, 3)).toBe(true)
    expect(supAssoc(numberLattice, 1, 2, 3)).toBe(true)

    // Idempotency
    expect(infIdem(numberLattice, 5)).toBe(true)
    expect(supIdem(numberLattice, 5)).toBe(true)

    // Absorption
    expect(infAbsorbSup(numberLattice, 1, 2)).toBe(true)
    expect(supAbsorbInf(numberLattice, 1, 2)).toBe(true)
  })

  it('should work with strings', () => {
    expect(lt(stringOrd, 'a', 'b')).toBe(true)
    expect(lt(stringOrd, 'b', 'a')).toBe(false)
    expect(eq(stringOrd, 'a', 'a')).toBe(true)
    expect(min(stringOrd, 'a', 'b')).toBe('a')
    expect(max(stringOrd, 'a', 'b')).toBe('b')
  })

  it('should work with booleans', () => {
    expect(lt(booleanOrd, false, true)).toBe(true)
    expect(lt(booleanOrd, true, false)).toBe(false)
    expect(eq(booleanOrd, true, true)).toBe(true)
    expect(eq(booleanOrd, false, false)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runOrderTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
