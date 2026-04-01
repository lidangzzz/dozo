/**
 * Tests for Recursion Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createRecursionTheoryEnv,
  primitiveRecursion,
  ackermann,
  kleeneNormalForm,
  muOperator,
  isPrimitiveRecursive,
} from '../src/Logic/RecursionTheory'

describe('Recursion Theory', () => {
  it('should create environment with axioms', () => {
    const env = createRecursionTheoryEnv()
    expect(env.has('TuringMachine')).toBe(true)
    expect(env.has('RecursiveFunction')).toBe(true)
    expect(env.has('ComputableSet')).toBe(true)
  })

  describe('Primitive Recursion', () => {
    it('should compute addition: f(0)=0, f(n+1)=f(n)+1', () => {
      const add = (n: number) => primitiveRecursion(0, (_i, prev) => prev + 1, n)
      expect(add(0)).toBe(0)
      expect(add(5)).toBe(5)
      expect(add(10)).toBe(10)
    })

    it('should compute multiplication by 3: f(0)=0, f(n+1)=f(n)+3', () => {
      const mult = (n: number) => primitiveRecursion(0, (_i, prev) => prev + 3, n)
      expect(mult(0)).toBe(0)
      expect(mult(4)).toBe(12)
    })

    it('should compute factorial: f(0)=1, f(n+1)=(n+1)*f(n)', () => {
      const factorial = (n: number) => primitiveRecursion(1, (i, prev) => (i + 1) * prev, n)
      expect(factorial(0)).toBe(1)
      expect(factorial(1)).toBe(1)
      expect(factorial(5)).toBe(120)
      expect(factorial(10)).toBe(3628800)
    })

    it('should compute 2^n: f(0)=1, f(n+1)=2*f(n)', () => {
      const pow2 = (n: number) => primitiveRecursion(1, (_i, prev) => prev * 2, n)
      expect(pow2(0)).toBe(1)
      expect(pow2(1)).toBe(2)
      expect(pow2(10)).toBe(1024)
    })

    it('should compute predecessor: f(0)=0, f(n+1)=n', () => {
      const pred = (n: number) => primitiveRecursion(0, (i, _prev) => i, n)
      expect(pred(0)).toBe(0)
      expect(pred(1)).toBe(0)
      expect(pred(5)).toBe(4)
    })

    it('should return base for n=0', () => {
      expect(primitiveRecursion(42, (_i, prev) => prev + 1, 0)).toBe(42)
    })
  })

  describe('Ackermann Function', () => {
    it('should compute A(0, n) = n + 1', () => {
      expect(ackermann(0, 0)).toBe(1)
      expect(ackermann(0, 1)).toBe(2)
      expect(ackermann(0, 5)).toBe(6)
      expect(ackermann(0, 10)).toBe(11)
    })

    it('should compute A(1, n) = n + 2', () => {
      expect(ackermann(1, 0)).toBe(2)
      expect(ackermann(1, 3)).toBe(5)
      expect(ackermann(1, 5)).toBe(7)
    })

    it('should compute A(2, n) = 2n + 3', () => {
      expect(ackermann(2, 0)).toBe(3)
      expect(ackermann(2, 1)).toBe(5)
      expect(ackermann(2, 3)).toBe(9)
    })

    it('should compute A(3, 0) = 5', () => {
      expect(ackermann(3, 0)).toBe(5)
    })

    it('should compute A(3, 1) = 13', () => {
      expect(ackermann(3, 1)).toBe(13)
    })

    it('should compute A(3, 2) = 29', () => {
      expect(ackermann(3, 2)).toBe(29)
    })
  })

  describe('Mu Operator', () => {
    it('should find first even number >= 10', () => {
      expect(muOperator(n => n >= 10 && n % 2 === 0, 100)).toBe(10)
    })

    it('should find first n with n*n > 50', () => {
      expect(muOperator(n => n * n > 50, 100)).toBe(8)
    })

    it('should find first number divisible by 7', () => {
      expect(muOperator(n => n > 0 && n % 7 === 0, 100)).toBe(7)
    })

    it('should return -1 when no match', () => {
      expect(muOperator(n => n < 0, 10)).toBe(-1)
    })

    it('should find first match at 0', () => {
      expect(muOperator(n => n === 0, 10)).toBe(0)
    })
  })

  describe('Kleene Normal Form', () => {
    it('should compute f(n) = n^2 + 1 for n=5', () => {
      const knf = kleeneNormalForm(n => n * n + 1, 5)
      expect(knf.value).toBe(26)
    })

    it('should compute constant function', () => {
      const knf = kleeneNormalForm(_n => 42, 10)
      expect(knf.value).toBe(42)
    })

    it('should report steps', () => {
      const knf = kleeneNormalForm(n => n, 5)
      expect(knf.steps).toBeGreaterThanOrEqual(0)
    })
  })

  describe('Is Primitive Recursive', () => {
    it('should classify linear function as PR', () => {
      expect(isPrimitiveRecursive(n => 2 * n + 3, 10)).toBe(true)
    })

    it('should classify polynomial as PR', () => {
      expect(isPrimitiveRecursive(n => n * n + 2 * n + 1, 10)).toBe(true)
    })

    it('should classify constant function as PR', () => {
      expect(isPrimitiveRecursive(_n => 5, 10)).toBe(true)
    })

    it('should classify factorial as PR for small inputs', () => {
      expect(isPrimitiveRecursive(n => {
        let f = 1
        for (let i = 2; i <= n; i++) f *= i
        return f
      }, 5)).toBe(true)
    })
  })
})
