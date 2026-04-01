/**
 * Tests for Bool operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createBoolEnv,
  boolNot,
  boolAnd,
  boolOr,
  boolXor,
  demorgan_and_or,
  demorgan_or_and,
  runBoolTheorems
} from '../src/Data/Bool'

describe('Bool operations', () => {
  it('should create environment with Bool definitions', () => {
    const env = createBoolEnv()
    expect(env.has('Bool')).toBe(true)
    expect(env.has('true')).toBe(true)
    expect(env.has('false')).toBe(true)
    expect(env.has('not')).toBe(true)
    expect(env.has('and')).toBe(true)
    expect(env.has('or')).toBe(true)
    expect(env.has('xor')).toBe(true)
  })

  it('should compute not correctly', () => {
    expect(boolNot(true)).toBe(false)
    expect(boolNot(false)).toBe(true)
  })

  it('should compute and correctly', () => {
    expect(boolAnd(true, true)).toBe(true)
    expect(boolAnd(true, false)).toBe(false)
    expect(boolAnd(false, true)).toBe(false)
    expect(boolAnd(false, false)).toBe(false)
  })

  it('should compute or correctly', () => {
    expect(boolOr(true, true)).toBe(true)
    expect(boolOr(true, false)).toBe(true)
    expect(boolOr(false, true)).toBe(true)
    expect(boolOr(false, false)).toBe(false)
  })

  it('should compute xor correctly', () => {
    expect(boolXor(true, true)).toBe(false)
    expect(boolXor(true, false)).toBe(true)
    expect(boolXor(false, true)).toBe(true)
    expect(boolXor(false, false)).toBe(false)
  })

  it('should satisfy De Morgan\'s laws', () => {
    expect(demorgan_and_or(true, true)).toBe(true)
    expect(demorgan_and_or(true, false)).toBe(true)
    expect(demorgan_and_or(false, true)).toBe(true)
    expect(demorgan_and_or(false, false)).toBe(true)
    expect(demorgan_or_and(true, true)).toBe(true)
    expect(demorgan_or_and(true, false)).toBe(true)
    expect(demorgan_or_and(false, false)).toBe(true)
    expect(demorgan_or_and(false, true)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runBoolTheorems()
    expect(results.length).toBe(20) // 4 combinations * 5 theorems each
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
