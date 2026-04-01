/**
 * Tests for List operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createListEnv,
  nil,
  cons,
  head,
  tail,
  isEmpty,
  length,
  append,
  reverse,
  map,
  filter,
  foldl,
  foldr,
  flatten,
  take,
  drop,
  nth,
  elem,
  last,
  init,
  replicate,
  range,
  zip,
  unzip,
  partition,
  forall,
  exists,
  sum,
  product,
  intersperse,
  permutations,
  combinations,
  runListTheorems
} from '../src/Data/List'

describe('List operations', () => {
  it('should create environment with List definitions', () => {
    const env = createListEnv()
    expect(env.has('List')).toBe(true)
    expect(env.has('List.nil')).toBe(true)
    expect(env.has('List.cons')).toBe(true)
  })

  it('should create and inspect lists', () => {
    const empty = nil<number>()
    expect(isEmpty(empty)).toBe(true)
    expect(length(empty)).toBe(0)

    const list = cons(1, cons(2, cons(3, nil())))
    expect(isEmpty(list)).toBe(false)
    expect(length(list)).toBe(3)
    expect(head(list)).toBe(1)
    expect(head(tail(list)!)).toBe(2)
  })

  it('should append lists', () => {
    const l1 = cons(1, cons(2, nil()))
    const l2 = cons(3, cons(4, nil()))
    const result = append(l1, l2)
    expect(length(result)).toBe(4)
    expect(nth(result, 0)).toBe(1)
    expect(nth(result, 1)).toBe(2)
    expect(nth(result, 2)).toBe(3)
    expect(nth(result, 3)).toBe(4)
  })

  it('should reverse lists', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    const result = reverse(list)
    expect(nth(result, 0)).toBe(3)
    expect(nth(result, 1)).toBe(2)
    expect(nth(result, 2)).toBe(1)
  })

  it('should map over lists', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    const result = map(x => x * 2, list)
    expect(nth(result, 0)).toBe(2)
    expect(nth(result, 1)).toBe(4)
    expect(nth(result, 2)).toBe(6)
  })

  it('should filter lists', () => {
    const list = cons(1, cons(2, cons(3, cons(4, nil()))))
    const result = filter(x => x % 2 === 0, list)
    expect(length(result)).toBe(2)
    expect(nth(result, 0)).toBe(2)
    expect(nth(result, 1)).toBe(4)
  })

  it('should fold lists', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    expect(foldl((a, b) => a + b, 0, list)).toBe(6)
    expect(foldr((a, b) => a + b, 0, list)).toBe(6)
  })

  it('should take and drop elements', () => {
    const list = cons(1, cons(2, cons(3, cons(4, cons(5, nil())))))
    expect(length(take(list, 3))).toBe(3)
    expect(length(drop(list, 2))).toBe(3)
  })

  it('should check element membership', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    expect(elem(2, list)).toBe(true)
    expect(elem(5, list)).toBe(false)
  })

  it('should get last and init', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    expect(last(list)).toBe(3)
    expect(length(init(list))).toBe(2)
  })

  it('should replicate values', () => {
    const result = replicate(5, 42)
    expect(length(result)).toBe(5)
    expect(forall(x => x === 42, result)).toBe(true)
  })

  it('should create ranges', () => {
    const result = range(0, 5)
    expect(length(result)).toBe(5)
    expect(nth(result, 0)).toBe(0)
    expect(nth(result, 4)).toBe(4)
  })

  it('should zip and unzip lists', () => {
    const l1 = cons(1, cons(2, cons(3, nil())))
    const l2 = cons('a', cons('b', cons('c', nil())))
    const zipped = zip(l1, l2)
    expect(length(zipped)).toBe(3)
    expect(nth(zipped, 0)).toEqual([1, 'a'])

    const [as, bs] = unzip(zipped)
    expect(length(as)).toBe(3)
    expect(length(bs)).toBe(3)
  })

  it('should partition lists', () => {
    const list = cons(1, cons(2, cons(3, cons(4, nil()))))
    const [evens, odds] = partition(x => x % 2 === 0, list)
    expect(length(evens)).toBe(2)
    expect(length(odds)).toBe(2)
  })

  it('should compute sum and product', () => {
    const list = cons(1, cons(2, cons(3, cons(4, nil()))))
    expect(sum(list)).toBe(10)
    expect(product(list)).toBe(24)
  })

  it('should intersperse elements', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    const result = intersperse(0, list)
    expect(result).toEqual([1, 0, 2, 0, 3])
  })

  it('should generate permutations', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    const perms = permutations(list)
    expect(perms.length).toBe(6) // 3!
  })

  it('should generate combinations', () => {
    const list = cons(1, cons(2, cons(3, nil())))
    const combs = combinations(2, list)
    expect(combs.length).toBe(3) // C(3,2) = 3
  })

  it('should pass all theorem tests', () => {
    const results = runListTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
