/**
 * Tests for Prod operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createProdEnv,
  mk,
  fst,
  snd,
  swap,
  map,
  mapFst,
  mapSnd,
  eq,
  curry,
  uncurry,
  zip,
  unzip,
  lex,
  runProdTheorems
} from '../src/Data/Prod'

describe('Prod operations', () => {
  it('should create environment with Prod definitions', () => {
    const env = createProdEnv()
    expect(env.has('Prod')).toBe(true)
    expect(env.has('Prod.mk')).toBe(true)
    expect(env.has('Prod.fst')).toBe(true)
    expect(env.has('Prod.snd')).toBe(true)
  })

  it('should create and inspect pairs', () => {
    const p = mk(1, 'a')
    expect(fst(p)).toBe(1)
    expect(snd(p)).toBe('a')
  })

  it('should swap pairs', () => {
    const p = mk(1, 'a')
    const swapped = swap(p)
    expect(fst(swapped)).toBe('a')
    expect(snd(swapped)).toBe(1)
  })

  it('should map over pairs', () => {
    const p = mk(1, 2)
    const mapped = map(x => x * 2, y => y + 1, p)
    expect(fst(mapped)).toBe(2)
    expect(snd(mapped)).toBe(3)
  })

  it('should map fst and snd separately', () => {
    const p = mk(1, 2)
    expect(fst(mapFst(x => x * 2, p))).toBe(2)
    expect(snd(mapFst(x => x * 2, p))).toBe(2)
    expect(fst(mapSnd(y => y * 2, p))).toBe(1)
    expect(snd(mapSnd(y => y * 2, p))).toBe(4)
  })

  it('should compare pairs for equality', () => {
    const p1 = mk(1, 2)
    const p2 = mk(1, 2)
    const p3 = mk(1, 3)
    expect(eq(p1, p2)).toBe(true)
    expect(eq(p1, p3)).toBe(false)
  })

  it('should curry and uncurry functions', () => {
    // curry: takes a function that accepts a pair and two values, returns the result
    const addPair = (p: [number, number]) => p[0] + p[1]
    const result = curry(addPair, 1, 2)
    expect(result).toBe(3)

    // uncurry: takes a function that accepts two args and a pair, returns the result
    const addTwo = (a: number, b: number) => a + b
    const result2 = uncurry(addTwo, mk(1, 2))
    expect(result2).toBe(3)
  })

  it('should zip and unzip', () => {
    const p = zip(1, 'a')
    expect(fst(p)).toBe(1)
    expect(snd(p)).toBe('a')

    const [a, b] = unzip(p)
    expect(a).toBe(1)
    expect(b).toBe('a')
  })

  it('should lexicographically compare pairs', () => {
    const numCmp = (a: number, b: number): -1 | 0 | 1 =>
      a < b ? -1 : a > b ? 1 : 0

    const p1 = mk(1, 2)
    const p2 = mk(1, 3)
    const p3 = mk(2, 1)

    expect(lex(numCmp, numCmp, p1, p2)).toBe(-1)
    expect(lex(numCmp, numCmp, p1, p3)).toBe(-1)
    expect(lex(numCmp, numCmp, p2, p3)).toBe(-1)
    expect(lex(numCmp, numCmp, p1, p1)).toBe(0)
  })

  it('should pass all theorem tests', () => {
    const results = runProdTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
