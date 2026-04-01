/**
 * Tests for Logic operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLogicEnv,
  True,
  False,
  Not,
  And,
  Or,
  Implies,
  Iff,
  Exists,
  Forall,
  Eq,
  em,
  dne,
  dni,
  contrapositive,
  demorgan_and_or,
  demorgan_or_and,
  and_comm,
  and_assoc,
  or_comm,
  or_assoc,
  iff_refl,
  iff_symm,
  iff_trans,
  implies_refl,
  implies_trans,
  not_not,
  not_true,
  not_false,
  and_self,
  or_self,
  and_true_left,
  and_true_right,
  and_false_left,
  and_false_right,
  or_true_left,
  or_true_right,
  or_false_left,
  or_false_right,
  implies_true,
  true_implies,
  false_implies,
  implies_false,
  runLogicTheorems
} from '../src/Data/Logic'

describe('Logic operations', () => {
  it('should create environment with Logic definitions', () => {
    const env = createLogicEnv()
    expect(env.has('Prop')).toBe(true)
    expect(env.has('True')).toBe(true)
    expect(env.has('False')).toBe(true)
    expect(env.has('Not')).toBe(true)
    expect(env.has('And')).toBe(true)
    expect(env.has('Or')).toBe(true)
    expect(env.has('Iff')).toBe(true)
    expect(env.has('Exists')).toBe(true)
    expect(env.has('Forall')).toBe(true)
    expect(env.has('Eq')).toBe(true)
  })

  it('should compute basic logical operations', () => {
    expect(True).toBe(true)
    expect(False).toBe(false)
    expect(Not(True)).toBe(false)
    expect(Not(False)).toBe(true)
    expect(And(True, True)).toBe(true)
    expect(And(True, False)).toBe(false)
    expect(Or(True, False)).toBe(true)
    expect(Or(False, False)).toBe(false)
  })

  it('should compute implication and biconditional', () => {
    expect(Implies(True, True)).toBe(true)
    expect(Implies(True, False)).toBe(false)
    expect(Implies(False, True)).toBe(true)
    expect(Implies(False, False)).toBe(true)
    expect(Iff(True, True)).toBe(true)
    expect(Iff(False, False)).toBe(true)
    expect(Iff(True, False)).toBe(false)
  })

  it('should compute quantifiers', () => {
    const isPositive = (x: number) => x > 0
    expect(Exists(isPositive, [-1, 0, 1])).toBe(true)
    expect(Exists(isPositive, [-1, -2, -3])).toBe(false)
    expect(Forall(isPositive, [1, 2, 3])).toBe(true)
    expect(Forall(isPositive, [1, 0, 2])).toBe(false)
  })

  it('should compute equality', () => {
    expect(Eq(1, 1)).toBe(true)
    expect(Eq(1, 2)).toBe(false)
    expect(Eq('a', 'a')).toBe(true)
  })

  it('should satisfy excluded middle', () => {
    expect(em(True)).toBe(true)
    expect(em(False)).toBe(true)
  })

  it('should satisfy double negation', () => {
    expect(dne(True)).toBe(true)
    expect(dne(False)).toBe(true)
    expect(dni(True)).toBe(true)
    expect(dni(False)).toBe(true)
  })

  it('should satisfy contrapositive', () => {
    expect(contrapositive(True, True)).toBe(true)
    expect(contrapositive(True, False)).toBe(true)
    expect(contrapositive(False, True)).toBe(true)
    expect(contrapositive(False, False)).toBe(true)
  })

  it('should satisfy De Morgan laws', () => {
    expect(demorgan_and_or(True, True)).toBe(true)
    expect(demorgan_and_or(True, False)).toBe(true)
    expect(demorgan_and_or(False, True)).toBe(true)
    expect(demorgan_and_or(False, False)).toBe(true)
    expect(demorgan_or_and(True, True)).toBe(true)
    expect(demorgan_or_and(True, False)).toBe(true)
    expect(demorgan_or_and(False, True)).toBe(true)
    expect(demorgan_or_and(False, False)).toBe(true)
  })

  it('should satisfy commutativity', () => {
    expect(and_comm(True, True)).toBe(true)
    expect(or_comm(True, False)).toBe(true)
  })

  it('should satisfy associativity', () => {
    expect(and_assoc(True, True, False)).toBe(true)
    expect(or_assoc(True, False, False)).toBe(true)
  })

  it('should satisfy reflexivity', () => {
    expect(iff_refl(True)).toBe(true)
    expect(iff_refl(False)).toBe(true)
    expect(implies_refl(True)).toBe(true)
    expect(implies_refl(False)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runLogicTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
