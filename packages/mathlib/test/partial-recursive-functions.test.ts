/**
 * Tests for Partial Recursive Functions
 */

import { describe, it, expect } from 'vitest'
import {
  createPartialRecursiveEnv,
  total,
  undefined_,
  zero,
  succ,
  proj,
  composePartrec,
  primRecPartrec,
  muOperator,
  boundedMu,
  muPartial,
  partialSub,
  partialDiv,
  partialFloorDiv,
  partialSqrt,
  partialLog,
  inverseMul,
  pairEncode,
  pairDecode,
  listEncode,
  listDecode,
  isRE,
  createKleeneT,
  normalForm,
  smn,
  analyzeProperty,
  universalPhi,
  recursionTheoremExample,
  runPartialRecursiveTheorems,
} from '../src/Computability/PartialRecursiveFunctions.js'

describe('Partial Recursive Functions', () => {
  describe('Environment', () => {
    it('should create environment with axioms', () => {
      const env = createPartialRecursiveEnv()
      expect(env.has('Partrec')).toBe(true)
      expect(env.has('MuRecursive')).toBe(true)
      expect(env.has('GeneralRecursive')).toBe(true)
      expect(env.has('HaltingProblem')).toBe(true)
    })
  })

  describe('Basic Functions', () => {
    it('creates total function wrapper', () => {
      const f = total((args) => args[0] * 2)
      expect(f([5])).toEqual({ hasValue: true, value: 10 })
    })

    it('returns undefined for undefined function', () => {
      expect(undefined_([1, 2, 3])).toEqual({ hasValue: false, value: 0 })
    })

    it('computes zero function', () => {
      expect(zero([])).toEqual({ hasValue: true, value: 0 })
    })

    it('computes successor function', () => {
      expect(succ([5])).toEqual({ hasValue: true, value: 6 })
    })

    it('computes projection', () => {
      expect(proj(1, 3)([10, 20, 30])).toEqual({ hasValue: true, value: 10 })
      expect(proj(2, 3)([10, 20, 30])).toEqual({ hasValue: true, value: 20 })
    })
  })

  describe('Composition', () => {
    it('composes partial functions', () => {
      const f = composePartrec(succ, zero)
      expect(f([])).toEqual({ hasValue: true, value: 1 })
    })

    it('returns undefined if inner function undefined', () => {
      const f = composePartrec(succ, undefined_)
      expect(f([1])).toEqual({ hasValue: false, value: 0 })
    })
  })

  describe('Primitive Recursion', () => {
    it('computes base case', () => {
      const f = primRecPartrec(total(() => 10), total((args) => args[1] + 1))
      expect(f([0])).toEqual({ hasValue: true, value: 10 })
    })
  })

  describe('Mu Operator', () => {
    it('finds first y where f(y) = 0', () => {
      const result = muOperator((y) => y === 5 ? 0 : 1, [], 10)
      expect(result).toEqual({ hasValue: true, value: 5 })
    })

    it('returns undefined if not found', () => {
      const result = muOperator(() => 1, [], 10)
      expect(result.hasValue).toBe(false)
    })

    it('bounded mu finds within bound', () => {
      const result = boundedMu((y) => y === 3 ? 0 : 1, [], 10)
      expect(result).toEqual({ hasValue: true, value: 3 })
    })

    it('bounded mu fails outside bound', () => {
      const result = boundedMu((y) => y === 15 ? 0 : 1, [], 10)
      expect(result.hasValue).toBe(false)
    })

    it('muPartial works with partial predicates', () => {
      const p = (y: number) => y % 2 === 0 ? { hasValue: true, value: y === 4 ? 1 : 0 } : { hasValue: false, value: 0 }
      const result = muPartial(p, [], 10)
      expect(result).toEqual({ hasValue: true, value: 4 })
    })
  })

  describe('Partial Subtraction', () => {
    it('computes 5 - 3 = 2', () => {
      expect(partialSub([5, 3])).toEqual({ hasValue: true, value: 2 })
    })

    it('returns undefined for 3 - 5', () => {
      expect(partialSub([3, 5]).hasValue).toBe(false)
    })

    it('computes 5 - 5 = 0', () => {
      expect(partialSub([5, 5])).toEqual({ hasValue: true, value: 0 })
    })
  })

  describe('Partial Division', () => {
    it('computes 10 / 2 = 5', () => {
      expect(partialDiv([10, 2])).toEqual({ hasValue: true, value: 5 })
    })

    it('returns undefined for division by zero', () => {
      expect(partialDiv([10, 0]).hasValue).toBe(false)
    })

    it('returns undefined for non-divisible', () => {
      expect(partialDiv([10, 3]).hasValue).toBe(false)
    })

    it('floor division works', () => {
      expect(partialFloorDiv([10, 3])).toEqual({ hasValue: true, value: 3 })
    })
  })

  describe('Partial Square Root', () => {
    it('computes sqrt(16) = 4', () => {
      expect(partialSqrt([16])).toEqual({ hasValue: true, value: 4 })
    })

    it('returns undefined for non-perfect squares', () => {
      expect(partialSqrt([15]).hasValue).toBe(false)
    })

    it('returns undefined for negative', () => {
      expect(partialSqrt([-1]).hasValue).toBe(false)
    })

    it('computes sqrt(0) = 0', () => {
      expect(partialSqrt([0])).toEqual({ hasValue: true, value: 0 })
    })
  })

  describe('Partial Logarithm', () => {
    it('computes log_2(8) = 3', () => {
      expect(partialLog([2, 8])).toEqual({ hasValue: true, value: 3 })
    })

    it('computes log_3(27) = 3', () => {
      expect(partialLog([3, 27])).toEqual({ hasValue: true, value: 3 })
    })

    it('returns undefined for non-powers', () => {
      expect(partialLog([2, 9]).hasValue).toBe(false)
    })

    it('returns undefined for base <= 1', () => {
      expect(partialLog([1, 10]).hasValue).toBe(false)
    })
  })

  describe('Inverse Multiplication', () => {
    it('finds y such that 3 * y = 12', () => {
      expect(inverseMul([3, 12])).toEqual({ hasValue: true, value: 4 })
    })

    it('returns undefined if not divisible', () => {
      expect(inverseMul([3, 10]).hasValue).toBe(false)
    })

    it('handles zero multiplier', () => {
      expect(inverseMul([0, 0])).toEqual({ hasValue: true, value: 0 })
      expect(inverseMul([0, 5]).hasValue).toBe(false)
    })
  })

  describe('Pair Encoding', () => {
    it('encodes and decodes pairs', () => {
      expect(pairDecode(pairEncode(0, 0))).toEqual([0, 0])
      expect(pairDecode(pairEncode(3, 5))).toEqual([3, 5])
      expect(pairDecode(pairEncode(100, 200))).toEqual([100, 200])
    })
  })

  describe('List Encoding', () => {
    it('encodes and decodes lists', () => {
      expect(listDecode(listEncode([]))).toEqual([])
      expect(listDecode(listEncode([1, 2, 3]))).toEqual([1, 2, 3])
      expect(listDecode(listEncode([0, 0, 0]))).toEqual([0, 0, 0])
    })
  })

  describe('Recursively Enumerable Sets', () => {
    it('validates RE sets', () => {
      const partialChar = (n: number) => n % 2 === 0 ? { hasValue: true, value: 1 } : { hasValue: false, value: 0 }
      expect(isRE(partialChar, 10)).toBe(true)
    })
  })

  describe('Kleene Normal Form', () => {
    it('creates T predicate', () => {
      const { T, U } = createKleeneT()
      expect(T(1, 2, 1 * 1000 + 2 * 10 + 5)).toBe(true)
      expect(U(5)).toBe(6)
    })

    it('normalForm returns result', () => {
      const result = normalForm(1, 2, 10000)
      expect(result.hasValue).toBe(true)
    })
  })

  describe('s-m-n Theorem', () => {
    it('encodes program with fixed args', () => {
      const code = smn(5, [1, 2, 3])
      expect(code).toBeGreaterThan(0)
    })
  })

  describe('Rice\'s Theorem', () => {
    it('analyzes trivial properties', () => {
      const p = analyzeProperty('always_halts', true, true)
      expect(p.isTrivial).toBe(true)
      expect(p.isDecidable).toBe(true)
    })

    it('analyzes non-trivial properties', () => {
      const p = analyzeProperty('halts_on_zero', true, false)
      expect(p.isTrivial).toBe(false)
      expect(p.isDecidable).toBe(false)
    })
  })

  describe('Universal Function', () => {
    it('runs identity program', () => {
      expect(universalPhi(0, 5)).toEqual({ hasValue: true, value: 5 })
    })

    it('runs successor program', () => {
      expect(universalPhi(1, 5)).toEqual({ hasValue: true, value: 6 })
    })

    it('runs double program', () => {
      expect(universalPhi(2, 5)).toEqual({ hasValue: true, value: 10 })
    })

    it('runs square program', () => {
      expect(universalPhi(3, 5)).toEqual({ hasValue: true, value: 25 })
    })

    it('handles non-halting program', () => {
      expect(universalPhi(4, 5).hasValue).toBe(false)
    })

    it('handles conditional halting', () => {
      expect(universalPhi(5, 6)).toEqual({ hasValue: true, value: 3 })
      expect(universalPhi(5, 5).hasValue).toBe(false)
    })
  })

  describe('Recursion Theorem', () => {
    it('finds fixed point', () => {
      const f = (e: number) => e
      const result = recursionTheoremExample(f)
      expect(result).toBe(0)
    })
  })

  describe('Theorems', () => {
    it('should pass all partial recursive theorem tests', () => {
      const results = runPartialRecursiveTheorems()
      expect(results.length).toBeGreaterThanOrEqual(30)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name} should hold`).toBe(true)
      }
    })
  })
})
