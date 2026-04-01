/**
 * Tests for Well-Founded Relations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createWellFoundedEnv,
  isWellFounded,
  isWellOrder,
  wellFoundedInduction,
  ordinalAddition,
  ordinalMultiplication,
  descendingChainCondition,
} from '../src/Order/WellFounded'

describe('Well-Founded Relations', () => {
  it('should create environment with axioms', () => {
    const env = createWellFoundedEnv()
    expect(env.has('WellFoundedRelation')).toBe(true)
    expect(env.has('Ordinal')).toBe(true)
    expect(env.has('WellOrder')).toBe(true)
  })

  describe('isWellFounded', () => {
    it('should confirm < on naturals is well-founded', () => {
      const lessThan = (a: number, b: number) => a < b
      expect(isWellFounded(lessThan, [0, 1, 2, 3, 4])).toBe(true)
    })

    it('should confirm > on naturals is well-founded', () => {
      const greaterThan = (a: number, b: number) => a > b
      expect(isWellFounded(greaterThan, [0, 1, 2, 3, 4])).toBe(true)
    })

    it('should reject cyclic relation', () => {
      const cyclic = (a: number, b: number) => (a + 1) % 3 === b
      expect(isWellFounded(cyclic, [0, 1, 2])).toBe(false)
    })

    it('should confirm empty relation is well-founded', () => {
      const never = (_a: number, _b: number) => false
      expect(isWellFounded(never, [1, 2, 3])).toBe(true)
    })

    it('should confirm single element is well-founded', () => {
      const never = (_a: number, _b: number) => false
      expect(isWellFounded(never, [42])).toBe(true)
    })

    it('should confirm empty domain is well-founded', () => {
      const never = (_a: number, _b: number) => false
      expect(isWellFounded(never, [])).toBe(true)
    })

    it('should reject self-loop', () => {
      const selfLoop = (a: number, _b: number) => a === 0
      expect(isWellFounded(selfLoop, [0])).toBe(false)
    })
  })

  describe('isWellOrder', () => {
    it('should confirm natural number order is well-order', () => {
      expect(isWellOrder([0, 1, 2, 3, 4], (a, b) => a - b)).toBe(true)
    })

    it('should confirm single element is well-order', () => {
      expect(isWellOrder([5], (a, b) => a - b)).toBe(true)
    })

    it('should confirm empty set is well-order', () => {
      expect(isWellOrder([], (a, b) => a - b)).toBe(true)
    })

    it('should confirm reverse order is well-order', () => {
      expect(isWellOrder([4, 3, 2, 1, 0], (a, b) => b - a)).toBe(true)
    })

    it('should confirm two elements with proper order', () => {
      expect(isWellOrder([1, 2], (a, b) => a - b)).toBe(true)
    })
  })

  describe('Well-Founded Induction', () => {
    it('should compute sum 1+2+...+n', () => {
      let sum = 0
      const result = wellFoundedInduction(0, n => {
        sum += n
        return sum
      }, 5)
      expect(result).toBe(15)
    })

    it('should return base for n=0', () => {
      const result = wellFoundedInduction(42, _n => 0, 0)
      expect(result).toBe(42)
    })

    it('should compute powers of 2', () => {
      let power = 1
      wellFoundedInduction(1, _n => {
        power *= 2
        return power
      }, 5)
      expect(power).toBe(32)
    })
  })

  describe('Ordinal Addition', () => {
    it('should add finite ordinals', () => {
      expect(ordinalAddition(3, 5)).toBe(8)
    })

    it('should handle zero', () => {
      expect(ordinalAddition(7, 0)).toBe(7)
      expect(ordinalAddition(0, 7)).toBe(7)
    })

    it('should be commutative for finite ordinals', () => {
      expect(ordinalAddition(3, 7)).toBe(ordinalAddition(7, 3))
    })

    it('should be associative for finite ordinals', () => {
      expect(ordinalAddition(ordinalAddition(2, 3), 4))
        .toBe(ordinalAddition(2, ordinalAddition(3, 4)))
    })
  })

  describe('Ordinal Multiplication', () => {
    it('should multiply finite ordinals', () => {
      expect(ordinalMultiplication(3, 4)).toBe(12)
    })

    it('should handle zero', () => {
      expect(ordinalMultiplication(5, 0)).toBe(0)
      expect(ordinalMultiplication(0, 5)).toBe(0)
    })

    it('should handle identity', () => {
      expect(ordinalMultiplication(7, 1)).toBe(7)
      expect(ordinalMultiplication(1, 7)).toBe(7)
    })

    it('should be commutative for finite ordinals', () => {
      expect(ordinalMultiplication(3, 5)).toBe(ordinalMultiplication(5, 3))
    })

    it('should be associative for finite ordinals', () => {
      expect(ordinalMultiplication(ordinalMultiplication(2, 3), 4))
        .toBe(ordinalMultiplication(2, ordinalMultiplication(3, 4)))
    })
  })

  describe('Descending Chain Condition', () => {
    it('should confirm DCC for natural >', () => {
      const greaterThan = (a: number, b: number) => a > b
      expect(descendingChainCondition(greaterThan, [0, 1, 2, 3, 4])).toBe(true)
    })

    it('should reject DCC for cyclic relation', () => {
      const cyclic = (a: number, b: number) => (a + 1) % 3 === b
      expect(descendingChainCondition(cyclic, [0, 1, 2])).toBe(false)
    })

    it('should confirm DCC for empty relation', () => {
      const never = (_a: number, _b: number) => false
      expect(descendingChainCondition(never, [1, 2, 3])).toBe(true)
    })

    it('should confirm DCC for single element', () => {
      const never = (_a: number, _b: number) => false
      expect(descendingChainCondition(never, [5])).toBe(true)
    })
  })
})
