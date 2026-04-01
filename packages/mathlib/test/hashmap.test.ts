/**
 * Tests for HashMap operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createHashMapEnv,
  hashMapEmpty,
  hashMapSingleton,
  hashMapFromArray,
  hashMapInsert,
  hashMapGet,
  hashMapGetD,
  hashMapContains,
  hashMapRemove,
  hashMapSize,
  hashMapIsEmpty,
  hashMapKeys,
  hashMapValues,
  hashMapEntries,
  hashMapMap,
  hashMapFilter,
  hashMapFoldl,
  hashMapForall,
  hashMapMerge,
  hashMapEq,
  insert_get,
  get_insert_none,
  remove_empty,
  insert_remove,
  size_insert_new,
  empty_size,
  keys_size,
  values_size,
  map_values,
  merge_eq,
  runHashMapTheorems
} from '../src/Data/HashMap'

describe('HashMap operations', () => {
  it('should create environment', () => {
    const env = createHashMapEnv()
    expect(env.has('HashMap')).toBe(true)
  })

  it('should create empty map', () => {
    const m = hashMapEmpty<string, number>()
    expect(hashMapSize(m)).toBe(0)
    expect(hashMapIsEmpty(m)).toBe(true)
  })

  it('should create singleton map', () => {
    const m = hashMapSingleton('a', 1)
    expect(hashMapSize(m)).toBe(1)
    expect(hashMapGet(m, 'a')).toBe(1)
  })

  it('should create from array', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2]] as [string, number][])
    expect(hashMapSize(m)).toBe(2)
    expect(hashMapGet(m, 'a')).toBe(1)
    expect(hashMapGet(m, 'b')).toBe(2)
  })

  it('should insert and get', () => {
    const m = hashMapEmpty<string, number>()
    const m2 = hashMapInsert(m, 'x', 42)
    expect(hashMapGet(m2, 'x')).toBe(42)
    expect(hashMapGet(m, 'x')).toBeNull()

    // Overwrite
    const m3 = hashMapInsert(m2, 'x', 99)
    expect(hashMapGet(m3, 'x')).toBe(99)
  })

  it('should get with default', () => {
    const m = hashMapEmpty<string, number>()
    expect(hashMapGetD(m, 'x', 0)).toBe(0)
  })

  it('should check containment', () => {
    const m = hashMapFromArray([['a', 1]] as [string, number][])
    expect(hashMapContains(m, 'a')).toBe(true)
    expect(hashMapContains(m, 'b')).toBe(false)
  })

  it('should remove entries', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2]] as [string, number][])
    const m2 = hashMapRemove(m, 'a')
    expect(hashMapContains(m2, 'a')).toBe(false)
    expect(hashMapContains(m2, 'b')).toBe(true)
    expect(hashMapSize(m2)).toBe(1)
  })

  it('should get keys and values', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2], ['c', 3]] as [string, number][])
    const keys = hashMapKeys(m)
    const values = hashMapValues(m)
    expect(keys.length).toBe(3)
    expect(values.length).toBe(3)
    expect(keys.sort()).toEqual(['a', 'b', 'c'])
    expect(values.sort()).toEqual([1, 2, 3])
  })

  it('should get entries', () => {
    const m = hashMapFromArray([['a', 1]] as [string, number][])
    const entries = hashMapEntries(m)
    expect(entries).toEqual([['a', 1]])
  })

  it('should map values', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2]] as [string, number][])
    const mapped = hashMapMap((v, _k) => v * 2, m)
    expect(hashMapGet(mapped, 'a')).toBe(2)
    expect(hashMapGet(mapped, 'b')).toBe(4)
  })

  it('should filter entries', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2], ['c', 3]] as [string, number][])
    const filtered = hashMapFilter((v, _k) => v > 1, m)
    expect(hashMapSize(filtered)).toBe(2)
    expect(hashMapContains(filtered, 'a')).toBe(false)
    expect(hashMapContains(filtered, 'b')).toBe(true)
  })

  it('should fold over entries', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2], ['c', 3]] as [string, number][])
    const sum = hashMapFoldl((acc, v, _k) => acc + v, 0, m)
    expect(sum).toBe(6)
  })

  it('should check forall', () => {
    const m = hashMapFromArray([['a', 2], ['b', 4], ['c', 6]] as [string, number][])
    expect(hashMapForall((v, _k) => v % 2 === 0, m)).toBe(true)
    expect(hashMapForall((v, _k) => v > 3, m)).toBe(false)
  })

  it('should merge maps', () => {
    const m1 = hashMapFromArray([['a', 1]] as [string, number][])
    const m2 = hashMapFromArray([['b', 2]] as [string, number][])
    const merged = hashMapMerge(m1, m2)
    expect(hashMapSize(merged)).toBe(2)
    expect(hashMapGet(merged, 'a')).toBe(1)
    expect(hashMapGet(merged, 'b')).toBe(2)
  })

  it('should check equality', () => {
    const m1 = hashMapFromArray([['a', 1], ['b', 2]] as [string, number][])
    const m2 = hashMapFromArray([['a', 1], ['b', 2]] as [string, number][])
    const m3 = hashMapFromArray([['a', 1]] as [string, number][])
    expect(hashMapEq(m1, m2)).toBe(true)
    expect(hashMapEq(m1, m3)).toBe(false)
  })

  it('should satisfy map theorems', () => {
    const m = hashMapFromArray([['a', 1], ['b', 2], ['c', 3]] as [string, number][])

    expect(insert_get(m, 'd', 4)).toBe(true)
    expect(get_insert_none(m, 'd', 4)).toBe(true)
    expect(remove_empty<string, number>('x')).toBe(true)
    expect(insert_remove(m, 'b', 5)).toBe(true)
    expect(size_insert_new(m, 'd', 4)).toBe(true)
    expect(empty_size()).toBe(true)
    expect(keys_size(m)).toBe(true)
    expect(values_size(m)).toBe(true)
    expect(map_values(m, v => v * 2)).toBe(true)
    expect(merge_eq(m)).toBe(true)
  })

  it('should pass all hashmap theorem tests', () => {
    const results = runHashMapTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
