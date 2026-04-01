/**
 * Tests for Set operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSetEnv,
  empty,
  univ,
  singleton,
  insert,
  mem,
  union,
  inter,
  diff,
  complement,
  eq,
  filter,
  forall,
  exists,
  toList,
  fromList,
  size,
  finiteEmpty,
  finiteSingleton,
  finiteInsert,
  finiteMem,
  finiteSubset,
  finiteUnion,
  finiteInter,
  finiteDiff,
  finiteEq,
  finiteSize,
  runSetTheorems
} from '../src/Data/Set'

describe('Set operations', () => {
  it('should create environment with Set definitions', () => {
    const env = createSetEnv()
    expect(env.has('Set')).toBe(true)
    expect(env.has('Set.mem')).toBe(true)
    expect(env.has('Set.subset')).toBe(true)
    expect(env.has('Set.empty')).toBe(true)
    expect(env.has('Set.univ')).toBe(true)
    expect(env.has('Set.insert')).toBe(true)
    expect(env.has('Set.union')).toBe(true)
    expect(env.has('Set.inter')).toBe(true)
    expect(env.has('Set.diff')).toBe(true)
  })

  it('should work with empty and universal sets', () => {
    const sample = [1, 2, 3]
    const e = empty<number>()
    const u = univ<number>()

    sample.forEach(x => {
      expect(mem(x, e)).toBe(false)
      expect(mem(x, u)).toBe(true)
    })
  })

  it('should work with singleton sets', () => {
    const s = singleton(5)
    expect(mem(5, s)).toBe(true)
    expect(mem(4, s)).toBe(false)
  })

  it('should insert elements', () => {
    const s = empty<number>()
    const s1 = insert(1, s)
    const s2 = insert(2, s1)

    expect(mem(1, s1)).toBe(true)
    expect(mem(2, s1)).toBe(false)
    expect(mem(1, s2)).toBe(true)
    expect(mem(2, s2)).toBe(true)
  })

  it('should compute union and intersection', () => {
    const sample = [1, 2, 3, 4, 5]
    const evens = (x: number) => x % 2 === 0
    const gt2 = (x: number) => x > 2

    const u = union(evens, gt2)
    const i = inter(evens, gt2)

    expect(mem(2, u)).toBe(true)  // even
    expect(mem(3, u)).toBe(true)  // > 2
    expect(mem(1, u)).toBe(false) // neither

    expect(mem(4, i)).toBe(true)  // even and > 2
    expect(mem(2, i)).toBe(false) // even but not > 2
    expect(mem(3, i)).toBe(false) // > 2 but not even
  })

  it('should compute difference and complement', () => {
    const sample = [1, 2, 3, 4, 5]
    const evens = (x: number) => x % 2 === 0

    const d = diff(evens, singleton(2))
    const c = complement(evens)

    expect(mem(2, d)).toBe(false)
    expect(mem(4, d)).toBe(true)

    expect(mem(1, c)).toBe(true)
    expect(mem(2, c)).toBe(false)
  })

  it('should filter sets', () => {
    const sample = [1, 2, 3, 4, 5]
    const u = univ<number>()
    const f = filter((x: number) => x > 2, u)

    expect(mem(1, f)).toBe(false)
    expect(mem(2, f)).toBe(false)
    expect(mem(3, f)).toBe(true)
    expect(mem(4, f)).toBe(true)
  })

  it('should convert to/from lists', () => {
    const list = [1, 2, 3]
    const s = fromList(list)
    const back = toList(s, list)

    expect(mem(1, s)).toBe(true)
    expect(mem(2, s)).toBe(true)
    expect(mem(3, s)).toBe(true)
    expect(mem(4, s)).toBe(false)
    expect(back.length).toBe(3)
  })

  it('should compute size', () => {
    const sample = [1, 2, 3, 4, 5]
    const evens = (x: number) => x % 2 === 0

    expect(size(evens, sample)).toBe(2)
    expect(size(empty(), sample)).toBe(0)
    expect(size(univ(), sample)).toBe(5)
  })

  it('should work with finite sets', () => {
    const e = finiteEmpty<number>()
    const s1 = finiteInsert(1, e)
    const s2 = finiteInsert(2, s1)
    const s3 = finiteInsert(1, s2) // duplicate

    expect(finiteSize(e)).toBe(0)
    expect(finiteSize(s1)).toBe(1)
    expect(finiteSize(s2)).toBe(2)
    expect(finiteSize(s3)).toBe(2) // duplicate not added
  })

  it('should compute finite set operations', () => {
    const s1 = finiteInsert(1, finiteInsert(2, finiteEmpty()))
    const s2 = finiteInsert(2, finiteInsert(3, finiteEmpty()))

    expect(finiteSubset(s1, s2)).toBe(false)
    expect(finiteSubset(finiteInsert(2, finiteEmpty()), s2)).toBe(true)

    const u = finiteUnion(s1, s2)
    expect(finiteSize(u)).toBe(3)
    expect(finiteMem(1, u)).toBe(true)
    expect(finiteMem(2, u)).toBe(true)
    expect(finiteMem(3, u)).toBe(true)

    const i = finiteInter(s1, s2)
    expect(finiteSize(i)).toBe(1)
    expect(finiteMem(2, i)).toBe(true)

    const d = finiteDiff(s1, s2)
    expect(finiteSize(d)).toBe(1)
    expect(finiteMem(1, d)).toBe(true)
    expect(finiteMem(2, d)).toBe(false)
  })

  it('should pass all theorem tests', () => {
    const results = runSetTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
