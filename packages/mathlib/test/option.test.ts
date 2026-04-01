/**
 * Tests for Option operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createOptionEnv,
  none,
  some,
  isNone,
  isSome,
  get,
  getD,
  map,
  flatMap,
  orElse,
  filter,
  zip,
  unzip,
  toArray,
  forall,
  exists,
  runOptionTheorems
} from '../src/Data/Option'

describe('Option operations', () => {
  it('should create environment with Option definitions', () => {
    const env = createOptionEnv()
    expect(env.has('Option')).toBe(true)
    expect(env.has('Option.none')).toBe(true)
    expect(env.has('Option.some')).toBe(true)
  })

  it('should create and inspect options', () => {
    const n = none<number>()
    expect(isNone(n)).toBe(true)
    expect(isSome(n)).toBe(false)

    const s = some(42)
    expect(isNone(s)).toBe(false)
    expect(isSome(s)).toBe(true)
    expect(get(s)).toBe(42)
  })

  it('should get with default', () => {
    expect(getD(none(), 10)).toBe(10)
    expect(getD(some(5), 10)).toBe(5)
  })

  it('should map over options', () => {
    const double = (x: number) => x * 2
    expect(map(double, none())).toBe(null)
    expect(map(double, some(5))).toBe(10)
  })

  it('should flatMap over options', () => {
    const safeDiv = (a: number) => (b: number): number | null =>
      b === 0 ? null : a / b

    expect(flatMap(x => safeDiv(10)(x), some(2))).toBe(5)
    expect(flatMap(x => safeDiv(10)(x), some(0))).toBe(null)
    expect(flatMap(x => safeDiv(10)(x), none())).toBe(null)
  })

  it('should provide orElse', () => {
    expect(orElse(some(1), () => some(2))).toBe(1)
    expect(orElse(none(), () => some(2))).toBe(2)
  })

  it('should filter options', () => {
    expect(filter(x => x > 0, some(5))).toBe(5)
    expect(filter(x => x > 0, some(-5))).toBe(null)
    expect(filter(x => x > 0, none())).toBe(null)
  })

  it('should zip options', () => {
    const zipped = zip(some(1), some(2))
    expect(zipped).toEqual([1, 2])

    expect(zip(none(), some(2))).toBe(null)
    expect(zip(some(1), none())).toBe(null)
  })

  it('should unzip options', () => {
    const [a, b] = unzip(some([1, 'a'] as [number, string]))
    expect(a).toBe(1)
    expect(b).toBe('a')

    const [n1, n2] = unzip(none<[number, string]>())
    expect(n1).toBe(null)
    expect(n2).toBe(null)
  })

  it('should convert to array', () => {
    expect(toArray(none())).toEqual([])
    expect(toArray(some(1))).toEqual([1])
  })

  it('should check forall and exists', () => {
    expect(forall(x => x > 0, none())).toBe(true)
    expect(forall(x => x > 0, some(5))).toBe(true)
    expect(forall(x => x > 0, some(-5))).toBe(false)

    expect(exists(x => x > 0, none())).toBe(false)
    expect(exists(x => x > 0, some(5))).toBe(true)
    expect(exists(x => x > 0, some(-5))).toBe(false)
  })

  it('should pass all theorem tests', () => {
    const results = runOptionTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
