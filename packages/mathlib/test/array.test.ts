/**
 * Tests for Array operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createArrayEnv,
  arrayEmpty,
  arrayMk,
  arrayFromList,
  arrayToList,
  arrayGet,
  arrayGetD,
  arrayGetOrThrow,
  arraySet,
  arrayPush,
  arrayPop,
  arraySize,
  arrayIsEmpty,
  arrayMap,
  arrayMapIdx,
  arrayFilter,
  arrayFilterIdx,
  arrayFoldl,
  arrayFoldr,
  arrayForall,
  arrayExists,
  arrayFind,
  arrayFindIdx,
  arrayContains,
  arrayIndexOf,
  arrayAppend,
  arrayConcat,
  arrayReverse,
  arrayTake,
  arrayDrop,
  arraySlice,
  arrayPartition,
  arrayZip,
  arrayUnzip,
  arrayRange,
  arrayReplicate,
  arraySum,
  arrayProduct,
  arrayMaximum,
  arrayMinimum,
  arrayEq,
  get_push,
  push_size,
  pop_push,
  map_empty,
  map_push,
  filter_empty,
  reverse_empty,
  reverse_reverse,
  append_empty_left,
  append_empty_right,
  append_size,
  replicate_size,
  replicate_get,
  range_size,
  range_get,
  zip_unzip,
  sum_append,
  product_replicate,
  runArrayTheorems
} from '../src/Data/Array'

describe('Array operations', () => {
  it('should create environment with Array definitions', () => {
    const env = createArrayEnv()
    expect(env.has('Array')).toBe(true)
  })

  it('should create empty array', () => {
    const arr = arrayEmpty<number>()
    expect(arraySize(arr)).toBe(0)
    expect(arrayIsEmpty(arr)).toBe(true)
  })

  it('should create array from elements', () => {
    const arr = arrayMk(1, 2, 3)
    expect(arraySize(arr)).toBe(3)
    expect(arr).toEqual([1, 2, 3])
  })

  it('should convert to/from list', () => {
    const list = [1, 2, 3]
    const arr = arrayFromList(list)
    expect(arrayEq(arr, [1, 2, 3])).toBe(true)

    const backToList = arrayToList(arr)
    expect(backToList).toEqual([1, 2, 3])
  })

  it('should get elements', () => {
    const arr = [1, 2, 3]

    expect(arrayGet(arr, 0)).toBe(1)
    expect(arrayGet(arr, 2)).toBe(3)
    expect(arrayGet(arr, -1)).toBeNull()
    expect(arrayGet(arr, 3)).toBeNull()

    expect(arrayGetD(arr, 1, 99)).toBe(2)
    expect(arrayGetD(arr, 10, 99)).toBe(99)

    expect(arrayGetOrThrow(arr, 0)).toBe(1)
    expect(() => arrayGetOrThrow(arr, 10)).toThrow()
  })

  it('should set elements', () => {
    const arr = [1, 2, 3]
    const modified = arraySet(arr, 1, 99)

    expect(modified).not.toBeNull()
    expect(modified).toEqual([1, 99, 3])

    expect(arraySet(arr, -1, 99)).toBeNull()
    expect(arraySet(arr, 10, 99)).toBeNull()

    // Original unchanged
    expect(arr).toEqual([1, 2, 3])
  })

  it('should push and pop elements', () => {
    const arr = [1, 2, 3]

    const pushed = arrayPush(arr, 4)
    expect(pushed).toEqual([1, 2, 3, 4])

    const [popped, last] = arrayPop(pushed)
    expect(popped).toEqual([1, 2, 3])
    expect(last).toBe(4)

    const [emptyPopped, emptyLast] = arrayPop([])
    expect(emptyPopped).toEqual([])
    expect(emptyLast).toBeNull()
  })

  it('should get size', () => {
    expect(arraySize([1, 2, 3])).toBe(3)
    expect(arraySize([])).toBe(0)
  })

  it('should check isEmpty', () => {
    expect(arrayIsEmpty([])).toBe(true)
    expect(arrayIsEmpty([1])).toBe(false)
  })

  it('should map over array', () => {
    const arr = [1, 2, 3]
    const double = (x: number) => x * 2
    const mapped = arrayMap(double, arr)

    expect(mapped).toEqual([2, 4, 6])
    expect(arr).toEqual([1, 2, 3]) // original unchanged
  })

  it('should map with index', () => {
    const arr = [10, 20, 30]
    const add = (i: number, x: number) => x + i
    const mapped = arrayMapIdx(add, arr)

    expect(mapped).toEqual([10, 21, 32])
  })

  it('should filter array', () => {
    const arr = [1, 2, 3, 4, 5, 6]
    const isEven = (x: number) => x % 2 === 0
    const filtered = arrayFilter(isEven, arr)

    expect(filtered).toEqual([2, 4, 6])
  })

  it('should filter with index', () => {
    const arr = [10, 20, 30, 40]
    const evenIdx = (i: number, _: number) => i % 2 === 0
    const filtered = arrayFilterIdx(evenIdx, arr)

    expect(filtered).toEqual([10, 30])
  })

  it('should fold over array', () => {
    const arr = [1, 2, 3, 4]

    const sum = arrayFoldl((a, b) => a + b, 0, arr)
    expect(sum).toBe(10)

    const product = arrayFoldr((a, b) => a * b, 1, arr)
    expect(product).toBe(24)
  })

  it('should check forall and exists', () => {
    const arr = [2, 4, 6, 8]
    const isEven = (x: number) => x % 2 === 0

    expect(arrayForall(isEven, arr)).toBe(true)
    expect(arrayForall(x => x > 5, arr)).toBe(false)
    expect(arrayExists(x => x > 5, arr)).toBe(true)
    expect(arrayExists(x => x > 10, arr)).toBe(false)
  })

  it('should find elements', () => {
    const arr = [1, 2, 3, 4, 5]

    expect(arrayFind(x => x > 3, arr)).toBe(4)
    expect(arrayFind(x => x > 10, arr)).toBeNull()
    expect(arrayFindIdx(x => x > 3, arr)).toBe(3)
    expect(arrayFindIdx(x => x > 10, arr)).toBe(-1)
  })

  it('should check contains and indexOf', () => {
    const arr = [1, 2, 3, 2, 1]

    expect(arrayContains(arr, 2)).toBe(true)
    expect(arrayContains(arr, 5)).toBe(false)
    expect(arrayIndexOf(arr, 2)).toBe(1)
    expect(arrayIndexOf(arr, 5)).toBe(-1)
  })

  it('should append and concat arrays', () => {
    const arr1 = [1, 2]
    const arr2 = [3, 4]

    expect(arrayAppend(arr1, arr2)).toEqual([1, 2, 3, 4])
    expect(arrayConcat([[1, 2], [3, 4], [5]])).toEqual([1, 2, 3, 4, 5])
  })

  it('should reverse array', () => {
    const arr = [1, 2, 3]
    const reversed = arrayReverse(arr)

    expect(reversed).toEqual([3, 2, 1])
    expect(arr).toEqual([1, 2, 3]) // original unchanged
  })

  it('should take, drop, and slice', () => {
    const arr = [1, 2, 3, 4, 5]

    expect(arrayTake(arr, 3)).toEqual([1, 2, 3])
    expect(arrayDrop(arr, 2)).toEqual([3, 4, 5])
    expect(arraySlice(arr, 1, 4)).toEqual([2, 3, 4])
  })

  it('should partition array', () => {
    const arr = [1, 2, 3, 4, 5, 6]
    const isEven = (x: number) => x % 2 === 0
    const [left, right] = arrayPartition(isEven, arr)

    expect(left).toEqual([2, 4, 6])
    expect(right).toEqual([1, 3, 5])
  })

  it('should zip and unzip arrays', () => {
    const arr1 = [1, 2, 3]
    const arr2 = ['a', 'b', 'c']

    const zipped = arrayZip(arr1, arr2)
    expect(zipped).toEqual([[1, 'a'], [2, 'b'], [3, 'c']])

    const [as, bs] = arrayUnzip(zipped)
    expect(as).toEqual([1, 2, 3])
    expect(bs).toEqual(['a', 'b', 'c'])
  })

  it('should create range', () => {
    expect(arrayRange(0, 5)).toEqual([0, 1, 2, 3, 4])
    expect(arrayRange(2, 5)).toEqual([2, 3, 4])
    expect(arrayRange(3, 3)).toEqual([])
  })

  it('should replicate elements', () => {
    expect(arrayReplicate(5, 'x')).toEqual(['x', 'x', 'x', 'x', 'x'])
  })

  it('should compute sum and product', () => {
    expect(arraySum([1, 2, 3, 4])).toBe(10)
    expect(arrayProduct([1, 2, 3, 4])).toBe(24)
  })

  it('should compute maximum and minimum', () => {
    expect(arrayMaximum([1, 5, 3, 2])).toBe(5)
    expect(arrayMinimum([1, 5, 3, 2])).toBe(1)
    expect(arrayMaximum([])).toBeNull()
    expect(arrayMinimum([])).toBeNull()
  })

  it('should check equality', () => {
    expect(arrayEq([1, 2, 3], [1, 2, 3])).toBe(true)
    expect(arrayEq([1, 2, 3], [1, 2])).toBe(false)
    expect(arrayEq([1, 2, 3], [1, 2, 4])).toBe(false)
  })

  it('should satisfy push/pop theorems', () => {
    const arr = [1, 2, 3]

    expect(get_push(arr, 4)).toBe(true)
    expect(push_size(arr, 4)).toBe(true)
    expect(pop_push(arr, 4)).toBe(true)
  })

  it('should satisfy map theorems', () => {
    const double = (x: number) => x * 2
    const arr = [1, 2, 3]

    expect(map_empty(double)).toBe(true)
    expect(map_push(double, arr, 4)).toBe(true)
  })

  it('should satisfy filter theorems', () => {
    const isEven = (x: number) => x % 2 === 0
    expect(filter_empty(isEven)).toBe(true)
  })

  it('should satisfy reverse theorems', () => {
    const arr = [1, 2, 3]

    expect(reverse_empty()).toBe(true)
    expect(reverse_reverse(arr)).toBe(true)
  })

  it('should satisfy append theorems', () => {
    const arr = [1, 2, 3]

    expect(append_empty_left(arr)).toBe(true)
    expect(append_empty_right(arr)).toBe(true)
    expect(append_size(arr, [4, 5])).toBe(true)
  })

  it('should satisfy replicate theorems', () => {
    expect(replicate_size(5, 42)).toBe(true)
    expect(replicate_get(3, 7)).toBe(true)
  })

  it('should satisfy range theorems', () => {
    expect(range_size(0, 5)).toBe(true)
    expect(range_get(0, 5)).toBe(true)
  })

  it('should satisfy zip theorems', () => {
    const arr = [[1, 'a'], [2, 'b'], [3, 'c']] as [number, string][]
    expect(zip_unzip(arr)).toBe(true)
  })

  it('should satisfy arithmetic theorems', () => {
    expect(sum_append([1, 2, 3], [4, 5])).toBe(true)
    expect(product_replicate(3, 2)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runArrayTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
