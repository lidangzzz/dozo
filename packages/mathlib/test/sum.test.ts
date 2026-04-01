/**
 * Tests for Sum operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSumEnv,
  inl,
  inr,
  isInl,
  isInr,
  getInl,
  getInr,
  elim,
  type Sum
} from '../src/Data/Sum'

describe('Sum operations', () => {
  it('should create environment with Sum definitions', () => {
    const env = createSumEnv()
    expect(env.has('Sum')).toBe(true)
    expect(env.has('Sum.inl')).toBe(true)
    expect(env.has('Sum.inr')).toBe(true)
  })

  it('should create and inspect Sum values', () => {
    const left: Sum<number, string> = inl(42)
    expect(isInl(left)).toBe(true)
    expect(isInr(left)).toBe(false)
    expect(getInl(left)).toBe(42)
    expect(getInr(left)).toBe(null)

    const right: Sum<number, string> = inr('hello')
    expect(isInl(right)).toBe(false)
    expect(isInr(right)).toBe(true)
    expect(getInl(right)).toBe(null)
    expect(getInr(right)).toBe('hello')
  })

  it('should eliminate Sum values', () => {
    const f = (n: number): string => `left: ${n}`
    const g = (s: string): string => `right: ${s}`

    expect(elim(f, g, inl<number, string>(42))).toBe('left: 42')
    expect(elim(f, g, inr<number, string>('hello'))).toBe('right: hello')
  })

  it('should work with basic operations', () => {
    const left: Sum<number, number> = inl(5)
    const right: Sum<number, number> = inr(10)

    expect(isInl(left)).toBe(true)
    expect(isInr(right)).toBe(true)
    expect(getInl(left)).toBe(5)
    expect(getInr(right)).toBe(10)
  })
})
