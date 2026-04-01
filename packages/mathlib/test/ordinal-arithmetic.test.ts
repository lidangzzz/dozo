/**
 * Tests for Ordinal Arithmetic
 */

import { describe, it, expect } from 'vitest'
import {
  createOrdinalArithmeticEnv,
  type Ordinal,
  type CNFTerm,
  zeroOrdinal,
  oneOrdinal,
  finiteOrdinal,
  isFiniteOrdinal,
  omega,
  omegaPow,
  ordinalCompare,
  ordinalEq,
  ordinalLt,
  ordinalLe,
  ordinalGt,
  ordinalGe,
  ordinalAdd,
  ordinalSubtract,
  ordinalMultiply,
  ordinalPow,
  ordinalLogOmega,
  isOrdinal,
  cantorNormalForm,
  ordinalAddAssociative,
  ordinalMulAssociative,
  ordinalLeftDistributive,
  ordinalAddNotCommutative,
  ordinalMulNotCommutative,
  runOrdinalArithmeticTheorems,
} from '../src/SetTheory/OrdinalArithmetic.js'

describe('Ordinal Arithmetic', () => {
  it('should create environment', () => {
    const env = createOrdinalArithmeticEnv()
    expect(env.has('OrdinalArithmetic')).toBe(true)
    expect(env.has('CantorNormalForm')).toBe(true)
    expect(env.has('OrdinalAddition')).toBe(true)
    expect(env.has('OrdinalMultiplication')).toBe(true)
    expect(env.has('OrdinalExponentiation')).toBe(true)
  })

  it('should construct zero ordinal', () => {
    expect(ordinalEq(zeroOrdinal, zeroOrdinal)).toBe(true)
    expect(isFiniteOrdinal(zeroOrdinal)).toBe(true)
    expect(zeroOrdinal.finitePart).toBe(0)
  })

  it('should construct finite ordinals', () => {
    expect(finiteOrdinal(5).finitePart).toBe(5)
    expect(isFiniteOrdinal(finiteOrdinal(0))).toBe(true)
    expect(ordinalLt(finiteOrdinal(0), finiteOrdinal(1))).toBe(true)
  })

  it('should construct omega', () => {
    expect(isFiniteOrdinal(omega)).toBe(false)
    expect(omega.terms.length).toBe(1)
    expect(ordinalLt(zeroOrdinal, omega)).toBe(true)
  })

  it('should compare ordinals', () => {
    expect(ordinalCompare(finiteOrdinal(3), finiteOrdinal(5))).toBeLessThan(0)
    expect(ordinalCompare(finiteOrdinal(5), finiteOrdinal(3))).toBeGreaterThan(0)
    expect(ordinalCompare(finiteOrdinal(3), finiteOrdinal(3))).toBe(0)
    expect(ordinalLt(omega, omegaPow(2))).toBe(true)
    expect(ordinalGt(omegaPow(3), omega)).toBe(true)
    expect(ordinalLe(omega, omega)).toBe(true)
  })

  it('should add ordinals', () => {
    expect(ordinalEq(ordinalAdd(finiteOrdinal(3), finiteOrdinal(5)), finiteOrdinal(8))).toBe(true)
    expect(ordinalEq(ordinalAdd(finiteOrdinal(0), omega), omega)).toBe(true)
    expect(ordinalEq(ordinalAdd(omega, finiteOrdinal(1)), ordinalAdd(omega, oneOrdinal))).toBe(true)
    expect(ordinalEq(ordinalAdd(finiteOrdinal(1), omega), omega)).toBe(true)
    expect(ordinalEq(ordinalAdd(omega, finiteOrdinal(1)), omega)).toBe(false)
  })

  it('should subtract ordinals', () => {
    const result = ordinalSubtract(finiteOrdinal(5), finiteOrdinal(3))
    expect(result).not.toBeNull()
    expect(ordinalEq(result!, finiteOrdinal(2))).toBe(true)
  })

  it('should multiply ordinals', () => {
    expect(ordinalEq(ordinalMultiply(finiteOrdinal(3), finiteOrdinal(5)), finiteOrdinal(15))).toBe(true)
    expect(ordinalEq(ordinalMultiply(zeroOrdinal, omega), zeroOrdinal)).toBe(true)
    expect(ordinalEq(ordinalMultiply(omega, oneOrdinal), omega)).toBe(true)
    expect(ordinalEq(ordinalMultiply(oneOrdinal, omega), omega)).toBe(true)
    expect(ordinalEq(ordinalMultiply(finiteOrdinal(2), omega), omega)).toBe(true)
    expect(ordinalEq(ordinalMultiply(omega, finiteOrdinal(2)), ordinalAdd(omega, omega))).toBe(true)
  })

  it('should exponentiate ordinals', () => {
    expect(ordinalEq(ordinalPow(finiteOrdinal(2), finiteOrdinal(3)), finiteOrdinal(8))).toBe(true)
    expect(ordinalEq(ordinalPow(omega, zeroOrdinal), oneOrdinal)).toBe(true)
    expect(ordinalEq(ordinalPow(omega, oneOrdinal), omega)).toBe(true)
    expect(ordinalEq(ordinalPow(zeroOrdinal, zeroOrdinal), oneOrdinal)).toBe(true)
    expect(ordinalEq(ordinalPow(zeroOrdinal, oneOrdinal), zeroOrdinal)).toBe(true)
    const omegaSquared = ordinalPow(omega, finiteOrdinal(2))
    expect(ordinalLt(omega, omegaSquared)).toBe(true)
  })

  it('should compute ordinal log base omega', () => {
    expect(ordinalEq(ordinalLogOmega(omega), finiteOrdinal(1))).toBe(true)
    expect(ordinalEq(ordinalLogOmega(finiteOrdinal(5)), zeroOrdinal)).toBe(true)
    const omegaSquared = ordinalPow(omega, finiteOrdinal(2))
    expect(ordinalEq(ordinalLogOmega(omegaSquared), finiteOrdinal(2))).toBe(true)
  })

  it('should validate ordinals', () => {
    expect(isOrdinal(zeroOrdinal)).toBe(true)
    expect(isOrdinal(finiteOrdinal(5))).toBe(true)
    expect(isOrdinal(omega)).toBe(true)
    expect(isOrdinal(omegaPow(2))).toBe(true)
    expect(isOrdinal({ terms: [], finitePart: -1 })).toBe(false)
  })

  it('should format Cantor Normal Form', () => {
    expect(cantorNormalForm(finiteOrdinal(0))).toBe('0')
    expect(cantorNormalForm(finiteOrdinal(5))).toBe('5')
    expect(cantorNormalForm(omega)).toBe('omega')
    expect(cantorNormalForm(omegaPow(2))).toBe('omega^2')
    const w2p3: Ordinal = { terms: [{ exponent: finiteOrdinal(1), coefficient: 2 }], finitePart: 3 }
    expect(cantorNormalForm(w2p3)).toBe('omega*2 + 3')
  })

  it('should verify ordinal addition associativity', () => {
    const a = finiteOrdinal(3)
    const b = finiteOrdinal(5)
    const c = finiteOrdinal(2)
    expect(ordinalEq(ordinalAdd(ordinalAdd(a, b), c), ordinalAdd(a, ordinalAdd(b, c)))).toBe(true)
    expect(ordinalEq(ordinalAdd(ordinalAdd(omega, oneOrdinal), finiteOrdinal(2)),
                          ordinalAdd(omega, ordinalAdd(oneOrdinal, finiteOrdinal(2))))).toBe(true)
  })

  it('should verify ordinal addition not commutative for infinite ordinals', () => {
    expect(ordinalEq(ordinalAdd(omega, oneOrdinal), ordinalAdd(oneOrdinal, omega))).toBe(false)
  })

  it('should verify ordinal multiplication associativity', () => {
    expect(ordinalEq(
      ordinalMultiply(ordinalMultiply(omega, finiteOrdinal(2)), finiteOrdinal(3)),
      ordinalMultiply(omega, ordinalMultiply(finiteOrdinal(2), finiteOrdinal(3)))
    )).toBe(true)
  })

  it('should verify ordinal multiplication not commutative', () => {
    expect(ordinalEq(ordinalMultiply(omega, finiteOrdinal(2)), ordinalMultiply(finiteOrdinal(2), omega))).toBe(false)
  })

  it('should verify left distributivity', () => {
    expect(ordinalEq(
      ordinalMultiply(omega, ordinalAdd(finiteOrdinal(2), finiteOrdinal(3))),
      ordinalAdd(ordinalMultiply(omega, finiteOrdinal(2)), ordinalMultiply(omega, finiteOrdinal(3)))
    )).toBe(true)
  })

  it('should verify ordinal hierarchy', () => {
    const w2 = ordinalPow(omega, finiteOrdinal(2))
    const w3 = ordinalPow(omega, finiteOrdinal(3))
    expect(ordinalLt(omega, w2)).toBe(true)
    expect(ordinalLt(w2, w3)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runOrdinalArithmeticTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
