/**
 * Tests for Vector (fixed-size array) (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createVectorEnv,
  vectorNil,
  vectorCons,
  vectorFromArray,
  vectorToArray,
  vectorGet,
  vectorHead,
  vectorTail,
  vectorLength,
  vectorMap,
  vectorMapIdx,
  vectorMapi,
  vectorZip,
  vectorUnzip,
  vectorFoldl,
  vectorFoldr,
  vectorReplicate,
  vectorAppend,
  vectorTake,
  vectorDrop,
  vectorReverse,
  vectorEq,
  vectorForall,
  vectorExists,
  vectorFind,
  vectorSum,
  vectorProduct,
  map_nil,
  map_cons,
  replicate_length,
  replicate_get,
  zip_length,
  unzip_zip,
  reverse_nil,
  reverse_length,
  reverse_reverse,
  runVectorTheorems
} from '../src/Data/Vector'

describe('Vector operations', () => {
  it('should create environment with Vector definitions', () => {
    const env = createVectorEnv()
    expect(env.has('Vector')).toBe(true)
  })

  it('should create nil vector', () => {
    const nil = vectorNil<number>()
    expect(vectorLength(nil)).toBe(0)
    expect(vectorToArray(nil)).toEqual([])
  })

  it('should cons elements', () => {
    const nil = vectorNil<number>()
    const v1 = vectorCons(1, nil)
    const v2 = vectorCons(2, v1)
    const v3 = vectorCons(3, v2)

    expect(vectorLength(v3)).toBe(3)
    expect(vectorToArray(v3)).toEqual([3, 2, 1])
  })

  it('should create from array', () => {
    const arr = [1, 2, 3]
    const v = vectorFromArray(arr, 3)
    expect(v).not.toBeNull()
    expect(vectorLength(v!)).toBe(3)
    expect(vectorToArray(v!)).toEqual([1, 2, 3])

    const wrongSize = vectorFromArray(arr, 5)
    expect(wrongSize).toBeNull()
  })

  it('should get elements', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))

    expect(vectorGet(v, 0)).toBe(1)
    expect(vectorGet(v, 1)).toBe(2)
    expect(vectorGet(v, 2)).toBe(3)
    expect(vectorGet(v, -1)).toBeNull()
    expect(vectorGet(v, 3)).toBeNull()
  })

  it('should get head and tail', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))

    expect(vectorHead(v)).toBe(1)
    const tail = vectorTail(v)
    expect(tail).not.toBeNull()
    expect(vectorToArray(tail!)).toEqual([2, 3])

    const nil = vectorNil<number>()
    expect(vectorHead(nil)).toBeNull()
    expect(vectorTail(nil)).toBeNull()
  })

  it('should map over vector', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))
    const double = (x: number) => x * 2
    const mapped = vectorMap(double, v)

    expect(vectorLength(mapped)).toBe(3)
    expect(vectorToArray(mapped)).toEqual([2, 4, 6])
  })

  it('should map with index', () => {
    const v = vectorCons(10, vectorCons(20, vectorCons(30, vectorNil())))
    const add = (i: number, x: number) => x + i
    const mapped = vectorMapIdx(add, v)

    expect(vectorToArray(mapped)).toEqual([10, 21, 32])
  })

  it('should zip vectors', () => {
    const v1 = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))
    const v2 = vectorCons('a', vectorCons('b', vectorCons('c', vectorNil())))
    const zipped = vectorZip(v1, v2)

    expect(vectorLength(zipped)).toBe(3)
    expect(vectorToArray(zipped)).toEqual([[1, 'a'], [2, 'b'], [3, 'c']])
  })

  it('should unzip vector', () => {
    const v = vectorCons([1, 'a'] as [number, string], vectorCons([2, 'b'] as [number, string], vectorNil()))
    const [as, bs] = vectorUnzip(v)

    expect(vectorToArray(as)).toEqual([1, 2])
    expect(vectorToArray(bs)).toEqual(['a', 'b'])
  })

  it('should fold over vector', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))

    const sum = vectorFoldl((a, b) => a + b, 0, v)
    expect(sum).toBe(6)

    const product = vectorFoldr((a, b) => a * b, 1, v)
    expect(product).toBe(6)
  })

  it('should replicate elements', () => {
    const v = vectorReplicate(5, 42)
    expect(vectorLength(v)).toBe(5)
    expect(vectorForall(x => x === 42, v)).toBe(true)
  })

  it('should append vectors', () => {
    const v1 = vectorCons(1, vectorCons(2, vectorNil()))
    const v2 = vectorCons(3, vectorCons(4, vectorNil()))
    const appended = vectorAppend(v1, v2)

    expect(vectorLength(appended)).toBe(4)
    expect(vectorToArray(appended)).toEqual([1, 2, 3, 4])
  })

  it('should take and drop elements', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorCons(4, vectorCons(5, vectorNil())))))

    const taken = vectorTake(v, 3)
    expect(vectorToArray(taken)).toEqual([1, 2, 3])

    const dropped = vectorDrop(v, 2)
    expect(vectorToArray(dropped)).toEqual([3, 4, 5])
  })

  it('should reverse vector', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))
    const reversed = vectorReverse(v)

    expect(vectorToArray(reversed)).toEqual([3, 2, 1])
    expect(vectorLength(reversed)).toBe(3)
  })

  it('should check equality', () => {
    const v1 = vectorCons(1, vectorCons(2, vectorNil()))
    const v2 = vectorCons(1, vectorCons(2, vectorNil()))
    const v3 = vectorCons(1, vectorCons(3, vectorNil()))

    expect(vectorEq(v1, v2)).toBe(true)
    expect(vectorEq(v1, v3)).toBe(false)
  })

  it('should check forall and exists', () => {
    const v = vectorCons(2, vectorCons(4, vectorCons(6, vectorNil())))

    expect(vectorForall(x => x % 2 === 0, v)).toBe(true)
    expect(vectorForall(x => x > 5, v)).toBe(false)
    expect(vectorExists(x => x > 5, v)).toBe(true)
    expect(vectorExists(x => x > 10, v)).toBe(false)
  })

  it('should find elements', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))

    expect(vectorFind(x => x === 2, v)).toBe(2)
    expect(vectorFind(x => x === 5, v)).toBeNull()
  })

  it('should compute sum and product', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))

    expect(vectorSum(v)).toBe(6)
    expect(vectorProduct(v)).toBe(6)
  })

  it('should satisfy map theorems', () => {
    const double = (x: number) => x * 2
    const v = vectorCons(2, vectorNil())

    expect(map_nil(double)).toBe(true)
    expect(map_cons(double, 1, v)).toBe(true)
  })

  it('should satisfy replicate theorems', () => {
    expect(replicate_length(5, 42)).toBe(true)
    expect(replicate_get(3, 7)).toBe(true)
  })

  it('should satisfy zip theorems', () => {
    const v1 = vectorCons(1, vectorCons(2, vectorNil()))
    const v2 = vectorCons('a', vectorCons('b', vectorNil()))

    expect(zip_length(v1, v2)).toBe(true)
    expect(unzip_zip(v1, v2)).toBe(true)
  })

  it('should satisfy reverse theorems', () => {
    const v = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))

    expect(reverse_nil()).toBe(true)
    expect(reverse_length(v)).toBe(true)
    expect(reverse_reverse(v)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runVectorTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
