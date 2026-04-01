/**
 * Tests for Algebra structures (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraEnv,
  magma,
  semigroup,
  assoc,
  monoid,
  leftIdentity,
  rightIdentity,
  identity,
  commutativeMonoid,
  comm,
  group,
  leftInverse,
  rightInverse,
  inverse,
  invInv,
  invIdentity,
  abelianGroup,
  ring,
  addAssoc,
  addComm,
  addZero,
  addNeg,
  mulAssoc,
  mulOne,
  leftDistrib,
  rightDistrib,
  distrib,
  mulZero,
  commutativeRing,
  mulComm,
  field,
  mulInv,
  invInv as fieldInvInv,
  invOne,
  natAddMonoid,
  intAddGroup,
  intRing,
  rationalField,
  runAlgebraTheorems
} from '../src/Algebra/Group'

describe('Algebra structures', () => {
  it('should create environment with algebra definitions', () => {
    const env = createAlgebraEnv()
    expect(env.has('Carrier')).toBe(true)
    expect(env.has('op')).toBe(true)
    expect(env.has('e')).toBe(true)
    expect(env.has('inv')).toBe(true)
  })

  it('should work with magma', () => {
    const m = magma((a: number, b: number) => a + b)
    expect(m.op(1, 2)).toBe(3)
  })

  it('should satisfy semigroup laws', () => {
    const sg = semigroup((a: number, b: number) => a + b)
    expect(assoc(sg, 1, 2, 3)).toBe(true)
    expect(assoc(sg, 0, 0, 0)).toBe(true)
    expect(assoc(sg, -1, 2, -3)).toBe(true)
  })

  it('should satisfy monoid laws', () => {
    const m = monoid((a: number, b: number) => a + b, 0)
    expect(leftIdentity(m, 5)).toBe(true)
    expect(rightIdentity(m, 5)).toBe(true)
    expect(identity(m, 0)).toBe(true)
    expect(identity(m, 100)).toBe(true)
  })

  it('should satisfy commutative monoid laws', () => {
    const cm = commutativeMonoid((a: number, b: number) => a + b, 0)
    expect(comm(cm, 2, 3)).toBe(true)
    expect(comm(cm, 0, 0)).toBe(true)
    expect(comm(cm, -5, 10)).toBe(true)
  })

  it('should satisfy group laws', () => {
    const g = group((a: number, b: number) => a + b, 0, (a) => -a)
    expect(leftInverse(g, 5)).toBe(true)
    expect(rightInverse(g, 5)).toBe(true)
    expect(inverse(g, 0)).toBe(true)
    expect(inverse(g, -7)).toBe(true)
    expect(invInv(g, 5)).toBe(true)
    expect(invIdentity(g)).toBe(true)
  })

  it('should satisfy abelian group laws', () => {
    const ag = abelianGroup((a: number, b: number) => a + b, 0, (a) => -a)
    expect(comm(ag, 2, 3)).toBe(true)
    expect(assoc(ag, 1, 2, 3)).toBe(true)
    expect(identity(ag, 5)).toBe(true)
    expect(inverse(ag, 5)).toBe(true)
  })

  it('should satisfy ring laws', () => {
    const r = ring(
      (a: number, b: number) => a + b,
      0,
      (a: number) => -a,
      (a: number, b: number) => a * b,
      1
    )
    expect(addAssoc(r, 1, 2, 3)).toBe(true)
    expect(addComm(r, 2, 3)).toBe(true)
    expect(addZero(r, 5)).toBe(true)
    expect(addNeg(r, 5)).toBe(true)
    expect(mulAssoc(r, 2, 3, 4)).toBe(true)
    expect(mulOne(r, 5)).toBe(true)
    expect(leftDistrib(r, 2, 3, 4)).toBe(true)
    expect(rightDistrib(r, 2, 3, 4)).toBe(true)
    expect(mulZero(r, 5)).toBe(true)
  })

  it('should satisfy commutative ring laws', () => {
    const cr = commutativeRing(
      (a: number, b: number) => a + b,
      0,
      (a: number) => -a,
      (a: number, b: number) => a * b,
      1
    )
    expect(mulComm(cr, 2, 3)).toBe(true)
    expect(mulComm(cr, 0, 1)).toBe(true)
  })

  it('should satisfy field laws', () => {
    const f = field(
      (a: number, b: number) => a + b,
      0,
      (a: number) => -a,
      (a: number, b: number) => a * b,
      1,
      (a: number) => 1 / a
    )
    const isZero = (a: number) => a === 0
    expect(mulInv(f, 2, isZero)).toBe(true)
    expect(mulInv(f, 0.5, isZero)).toBe(true)
    expect(fieldInvInv(f, 2, isZero)).toBe(true)
    expect(invOne(f)).toBe(true)
  })

  it('should work with concrete instances', () => {
    // natAddMonoid
    expect(assoc(natAddMonoid, 1, 2, 3)).toBe(true)
    expect(comm(natAddMonoid, 2, 3)).toBe(true)
    expect(identity(natAddMonoid, 5)).toBe(true)

    // intAddGroup
    expect(assoc(intAddGroup, 1, 2, 3)).toBe(true)
    expect(inverse(intAddGroup, 5)).toBe(true)
    expect(comm(intAddGroup, 2, 3)).toBe(true)

    // intRing
    expect(addAssoc(intRing, 1, 2, 3)).toBe(true)
    expect(mulAssoc(intRing, 2, 3, 4)).toBe(true)
    expect(distrib(intRing, 2, 3, 4)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
