/**
 * Tests for Ordinals and Cardinals
 */

import { describe, it, expect } from 'vitest'
import {
  createOrdinalEnv,
  // Ordinal types and constructors
  type Ordinal,
  type CNFTerm,
  zeroOrdinal,
  finiteOrdinal,
  isFiniteOrdinal,
  omega,
  omegaPow,
  // Ordinal comparison
  ordinalCompare,
  ordinalEq,
  ordinalLt,
  ordinalLe,
  // Ordinal arithmetic
  ordinalAdd,
  ordinalMultiply,
  ordinalPow,
  // Ordinal validation & CNF
  isOrdinal,
  cantorNormalForm,
  // Cardinal types and constructors
  type Cardinal,
  finiteCardinal,
  aleph,
  aleph0,
  aleph1,
  isFiniteCardinal,
  // Cardinal comparison
  cardinalCompare,
  cardinalEq,
  cardinalLt,
  cardinalLe,
  cardinalMax,
  // Cardinal arithmetic
  cardinalAdd,
  cardinalMultiply,
  cardinalPow,
  // Well-order
  isWellOrder,
  orderType,
  // Cofinality & regularity
  cofinality,
  isRegular,
  isInaccessible,
  // Countable union
  countableUnion,
  verifyCountableUnion,
  // Theorems
  runOrdinalTheorems,
} from '../src/SetTheory/Ordinals'

describe('Ordinals and Cardinals', () => {
  // --------------------------------------------------------------------------
  // Environment
  // --------------------------------------------------------------------------
  describe('Environment', () => {
    it('should create an ordinal environment', () => {
      const env = createOrdinalEnv()
      expect(env.has('Ordinal')).toBe(true)
      expect(env.has('Cardinal')).toBe(true)
      expect(env.has('WellOrder')).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // Ordinal Constructors
  // --------------------------------------------------------------------------
  describe('Ordinal Constructors', () => {
    it('should construct finite ordinals', () => {
      const z = zeroOrdinal
      expect(isFiniteOrdinal(z)).toBe(true)
      expect(isFiniteOrdinal(finiteOrdinal(5))).toBe(true)
      expect(z.finitePart).toBe(0)
      expect(finiteOrdinal(42).finitePart).toBe(42)
    })

    it('should construct omega', () => {
      expect(isFiniteOrdinal(omega)).toBe(false)
      expect(omega.terms.length).toBe(1)
      expect(omega.terms[0].coefficient).toBe(1)
    })

    it('should construct omega^n', () => {
      const w2 = omegaPow(2)
      expect(isFiniteOrdinal(w2)).toBe(false)
      expect(ordinalLt(omega, w2)).toBe(true)
      expect(omegaPow(0)).toEqual(expect.objectContaining({ finitePart: 1 }))
    })
  })

  // --------------------------------------------------------------------------
  // Ordinal Comparison
  // --------------------------------------------------------------------------
  describe('Ordinal Comparison', () => {
    it('should compare finite ordinals', () => {
      expect(ordinalCompare(finiteOrdinal(0), finiteOrdinal(0))).toBe(0)
      expect(ordinalCompare(finiteOrdinal(1), finiteOrdinal(2))).toBe(-1)
      expect(ordinalCompare(finiteOrdinal(3), finiteOrdinal(1))).toBe(1)
    })

    it('should compare finite vs infinite', () => {
      expect(ordinalLt(finiteOrdinal(100), omega)).toBe(true)
      expect(ordinalLe(omega, omega)).toBe(true)
      expect(ordinalEq(omega, omega)).toBe(true)
    })

    it('should compare infinite ordinals', () => {
      const w2 = omegaPow(2)
      expect(ordinalLt(omega, w2)).toBe(true)
      expect(ordinalLt(w2, omegaPow(3))).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // Ordinal Addition
  // --------------------------------------------------------------------------
  describe('Ordinal Addition', () => {
    it('should add finite ordinals', () => {
      expect(ordinalEq(ordinalAdd(finiteOrdinal(3), finiteOrdinal(5)), finiteOrdinal(8))).toBe(true)
      expect(ordinalEq(ordinalAdd(zeroOrdinal, finiteOrdinal(7)), finiteOrdinal(7))).toBe(true)
    })

    it('should compute 1 + omega = omega', () => {
      const result = ordinalAdd(finiteOrdinal(1), omega)
      expect(ordinalEq(result, omega)).toBe(true)
    })

    it('should compute omega + 1 != omega', () => {
      const result = ordinalAdd(omega, finiteOrdinal(1))
      expect(ordinalEq(result, omega)).toBe(false)
      expect(ordinalLt(omega, result)).toBe(true)
      expect(result.finitePart).toBe(1)
    })

    it('should be associative', () => {
      const a = finiteOrdinal(3)
      const b = finiteOrdinal(5)
      const c = finiteOrdinal(2)
      expect(
        ordinalEq(ordinalAdd(ordinalAdd(a, b), c), ordinalAdd(a, ordinalAdd(b, c)))
      ).toBe(true)
    })

    it('should NOT be commutative for infinite ordinals', () => {
      const w = omega
      const one = finiteOrdinal(1)
      expect(ordinalEq(ordinalAdd(w, one), ordinalAdd(one, w))).toBe(false)
    })
  })

  // --------------------------------------------------------------------------
  // Ordinal Multiplication
  // --------------------------------------------------------------------------
  describe('Ordinal Multiplication', () => {
    it('should multiply finite ordinals', () => {
      expect(ordinalEq(ordinalMultiply(finiteOrdinal(3), finiteOrdinal(5)), finiteOrdinal(15))).toBe(true)
      expect(ordinalEq(ordinalMultiply(zeroOrdinal, omega), zeroOrdinal)).toBe(true)
    })

    it('should compute 2 * omega = omega', () => {
      const result = ordinalMultiply(finiteOrdinal(2), omega)
      expect(ordinalEq(result, omega)).toBe(true)
    })

    it('should compute omega * 2 = omega + omega != omega', () => {
      const result = ordinalMultiply(omega, finiteOrdinal(2))
      expect(ordinalEq(result, omega)).toBe(false)
      expect(ordinalLt(omega, result)).toBe(true)
    })

    it('should be associative for finite ordinals', () => {
      const a = finiteOrdinal(3)
      const b = finiteOrdinal(5)
      const c = finiteOrdinal(2)
      expect(
        ordinalEq(
          ordinalMultiply(ordinalMultiply(a, b), c),
          ordinalMultiply(a, ordinalMultiply(b, c)),
        )
      ).toBe(true)
    })

    it('should NOT be commutative for infinite ordinals', () => {
      expect(
        ordinalEq(ordinalMultiply(omega, finiteOrdinal(2)), ordinalMultiply(finiteOrdinal(2), omega))
      ).toBe(false)
    })
  })

  // --------------------------------------------------------------------------
  // Ordinal Exponentiation
  // --------------------------------------------------------------------------
  describe('Ordinal Exponentiation', () => {
    it('should compute finite exponentiation', () => {
      expect(ordinalEq(ordinalPow(finiteOrdinal(2), finiteOrdinal(3)), finiteOrdinal(8))).toBe(true)
      expect(ordinalEq(ordinalPow(finiteOrdinal(5), finiteOrdinal(0)), finiteOrdinal(1))).toBe(true)
      expect(ordinalEq(ordinalPow(finiteOrdinal(0), finiteOrdinal(0)), finiteOrdinal(1))).toBe(true)
    })

    it('should compute omega^1 = omega', () => {
      expect(ordinalEq(ordinalPow(omega, finiteOrdinal(1)), omega)).toBe(true)
    })

    it('should compute omega^0 = 1', () => {
      expect(ordinalEq(ordinalPow(omega, finiteOrdinal(0)), finiteOrdinal(1))).toBe(true)
    })

    it('should compute omega^2 > omega', () => {
      const omega2 = ordinalPow(omega, finiteOrdinal(2))
      expect(ordinalLt(omega, omega2)).toBe(true)
      expect(isOrdinal(omega2)).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // Ordinal Validation
  // --------------------------------------------------------------------------
  describe('Ordinal Validation', () => {
    it('should validate valid ordinals', () => {
      expect(isOrdinal(zeroOrdinal)).toBe(true)
      expect(isOrdinal(finiteOrdinal(5))).toBe(true)
      expect(isOrdinal(omega)).toBe(true)
      expect(isOrdinal(omegaPow(3))).toBe(true)
    })

    it('should reject invalid ordinals', () => {
      expect(isOrdinal({ terms: [], finitePart: -1 })).toBe(false)
      expect(isOrdinal({ terms: [], finitePart: 1.5 })).toBe(false)
      // coefficient must be >= 1
      expect(isOrdinal({ terms: [{ exponent: finiteOrdinal(1), coefficient: 0 }], finitePart: 0 })).toBe(false)
    })
  })

  // --------------------------------------------------------------------------
  // Cantor Normal Form
  // --------------------------------------------------------------------------
  describe('Cantor Normal Form', () => {
    it('should format finite ordinals', () => {
      expect(cantorNormalForm(finiteOrdinal(0))).toBe('0')
      expect(cantorNormalForm(finiteOrdinal(5))).toBe('5')
    })

    it('should format omega', () => {
      expect(cantorNormalForm(omega)).toBe('omega')
    })

    it('should format omega*2 + 3', () => {
      const ord: Ordinal = {
        terms: [{ exponent: finiteOrdinal(1), coefficient: 2 }],
        finitePart: 3,
      }
      expect(cantorNormalForm(ord)).toBe('omega*2 + 3')
    })

    it('should format omega^2', () => {
      expect(cantorNormalForm(omegaPow(2))).toBe('omega^2')
    })
  })

  // --------------------------------------------------------------------------
  // Cardinal Constructors & Comparison
  // --------------------------------------------------------------------------
  describe('Cardinal Basics', () => {
    it('should construct finite cardinals', () => {
      expect(isFiniteCardinal(finiteCardinal(5))).toBe(true)
      expect(finiteCardinal(5).finite).toBe(5)
    })

    it('should construct aleph cardinals', () => {
      expect(isFiniteCardinal(aleph0)).toBe(false)
      expect(aleph0.alephIndex).toBe(0)
      expect(aleph1.alephIndex).toBe(1)
    })

    it('should compare cardinals', () => {
      expect(cardinalLt(finiteCardinal(3), finiteCardinal(5))).toBe(true)
      expect(cardinalLt(finiteCardinal(10), aleph0)).toBe(true)
      expect(cardinalLt(aleph0, aleph1)).toBe(true)
      expect(cardinalEq(aleph0, aleph0)).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // Cardinal Arithmetic
  // --------------------------------------------------------------------------
  describe('Cardinal Arithmetic', () => {
    it('should add finite cardinals', () => {
      expect(cardinalEq(cardinalAdd(finiteCardinal(3), finiteCardinal(4)), finiteCardinal(7))).toBe(true)
    })

    it('should compute max for infinite addition', () => {
      expect(cardinalEq(cardinalAdd(aleph0, aleph0), aleph0)).toBe(true)
      expect(cardinalEq(cardinalAdd(aleph0, aleph1), aleph1)).toBe(true)
      expect(cardinalEq(cardinalAdd(aleph1, finiteCardinal(100)), aleph1)).toBe(true)
    })

    it('should multiply finite cardinals', () => {
      expect(cardinalEq(cardinalMultiply(finiteCardinal(3), finiteCardinal(4)), finiteCardinal(12))).toBe(true)
    })

    it('should compute max for infinite multiplication', () => {
      expect(cardinalEq(cardinalMultiply(aleph0, aleph0), aleph0)).toBe(true)
      expect(cardinalEq(cardinalMultiply(aleph0, aleph1), aleph1)).toBe(true)
    })

    it('should handle cardinal exponentiation', () => {
      expect(cardinalEq(cardinalPow(finiteCardinal(2), finiteCardinal(3)), finiteCardinal(8))).toBe(true)
      expect(cardinalEq(cardinalPow(finiteCardinal(0), finiteCardinal(0)), finiteCardinal(1))).toBe(true)
      // kappa^1 = kappa
      expect(cardinalEq(cardinalPow(aleph0, finiteCardinal(1)), aleph0)).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // Well-Order
  // --------------------------------------------------------------------------
  describe('Well-Order', () => {
    it('should recognize natural order as well-order', () => {
      expect(isWellOrder([1, 2, 3], (a, b) => a < b)).toBe(true)
    })

    it('should reject non-orders', () => {
      // Not irreflexive
      expect(isWellOrder([1, 2, 3], () => true)).toBe(false)
    })

    it('should compute order type', () => {
      const ot = orderType([10, 20, 30], (a, b) => a < b)
      expect(ordinalEq(ot, finiteOrdinal(3))).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // Cofinality, Regularity, Inaccessible
  // --------------------------------------------------------------------------
  describe('Cofinality and Regularity', () => {
    it('should compute cofinality of finite ordinals', () => {
      expect(ordinalEq(cofinality(finiteOrdinal(5)), finiteOrdinal(5))).toBe(true)
      expect(ordinalEq(cofinality(zeroOrdinal), zeroOrdinal)).toBe(true)
    })

    it('should compute cofinality of omega', () => {
      expect(ordinalEq(cofinality(omega), omega)).toBe(true)
    })

    it('should compute cofinality of successor ordinals as 1', () => {
      const wPlus1 = ordinalAdd(omega, finiteOrdinal(1))
      expect(ordinalEq(cofinality(wPlus1), finiteOrdinal(1))).toBe(true)
    })

    it('should recognize regular cardinals', () => {
      expect(isRegular(aleph0)).toBe(true)
      expect(isRegular(finiteCardinal(1))).toBe(true)
      expect(isRegular(finiteCardinal(5))).toBe(true)
      expect(isRegular(finiteCardinal(0))).toBe(false)
    })

    it('should recognize no small inaccessible cardinals', () => {
      expect(isInaccessible(aleph0)).toBe(false)
      expect(isInaccessible(aleph1)).toBe(false)
      expect(isInaccessible(finiteCardinal(100))).toBe(false)
    })
  })

  // --------------------------------------------------------------------------
  // Countable Union
  // --------------------------------------------------------------------------
  describe('Countable Union', () => {
    it('should compute union of sets', () => {
      const sets = [[1, 2, 3], [2, 3, 4], [4, 5, 6]]
      const { union, isCountable } = countableUnion(sets)
      expect(union.length).toBe(6)
      expect(isCountable).toBe(true)
    })

    it('should verify countable union theorem', () => {
      expect(verifyCountableUnion()).toBe(true)
    })
  })

  // --------------------------------------------------------------------------
  // All Theorems
  // --------------------------------------------------------------------------
  describe('All Ordinal/Cardinal Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runOrdinalTheorems()
      expect(results.length).toBeGreaterThanOrEqual(12)
      for (const r of results) {
        expect(r.result).toBe(true)
      }
    })

    it('should have exactly the named theorems', () => {
      const results = runOrdinalTheorems()
      const names = results.map(r => r.name)
      expect(names).toContain('ordinal_add_assoc')
      expect(names).toContain('ordinal_add_not_comm')
      expect(names).toContain('ordinal_mul_assoc')
      expect(names).toContain('ordinal_mul_not_comm')
      expect(names).toContain('omega_plus_1_neq_1_plus_omega')
      expect(names).toContain('omega_times_2_neq_2_times_omega')
      expect(names).toContain('finite_ordinal_is_cardinal')
      expect(names).toContain('cardinal_add_max_infinite')
      expect(names).toContain('cardinal_mul_max_infinite')
      expect(names).toContain('well_order_natural')
      expect(names).toContain('cantor_normal_form')
      expect(names).toContain('countable_union_countable')
      expect(names).toContain('ordinal_exp_omega_1')
      expect(names).toContain('cof_successor_is_1')
    })
  })
})
