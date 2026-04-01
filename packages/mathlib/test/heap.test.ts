/**
 * Tests for Heap / Tree module (inspired by mathlib4's Data.Tree.*)
 */

import { describe, it, expect } from 'vitest'
import {
  createTreeEnv,
  leaf,
  node,
  treeIsEmpty,
  treeVal,
  treeLeft,
  treeRight,
  treeDepth,
  treeSize,
  treeMap,
  treeFoldl,
  treeFoldr,
  treeForall,
  treeExists,
  treeFlatten,
  treeReverse,
  treeEq,
  treeFromSortedArray,
  map_empty,
  map_identity,
  map_compose,
  size_map,
  flatten_empty,
  reverse_reverse,
  balanced_from_sorted,
  runTreeTheorems
} from '../src/Data/Heap'

const L = () => leaf<number>()

describe('Heap / Tree', () => {
  it('should create environment', () => {
    const env = createTreeEnv()
    expect(env.has('Tree')).toBe(true)
  })

  describe('Tree Construction', () => {
    it('should create empty leaf', () => {
      const t = L()
      expect(treeIsEmpty(t)).toBe(true)
      expect(treeVal(t)).toBeNull()
    })

    it('should create node with value', () => {
      const t = node(L(), 42, L())
      expect(treeIsEmpty(t)).toBe(false)
      expect(treeVal(t)).toBe(42)
    })

    it('should access left and right children', () => {
      const left = node(L(), 1, L())
      const right = node(L(), 3, L())
      const t = node(left, 2, right)
      expect(treeVal(treeLeft(t)!)).toBe(1)
      expect(treeVal(treeRight(t)!)).toBe(3)
    })
  })

  describe('Tree Properties', () => {
    it('should compute depth', () => {
      expect(treeDepth(L())).toBe(0)
      expect(treeDepth(node(L(), 1, L()))).toBe(1)
      const t = node(node(L(), 1, L()), 2, L())
      expect(treeDepth(t)).toBe(2)
    })

    it('should compute size', () => {
      expect(treeSize(L())).toBe(0)
      expect(treeSize(node(L(), 1, L()))).toBe(1)
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      expect(treeSize(t)).toBe(3)
    })
  })

  describe('Tree Operations', () => {
    it('should map over tree', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      const mapped = treeMap((x: number) => x * 10, t)
      expect(treeVal(mapped)).toBe(20)
      expect(treeVal(treeLeft(mapped)!)).toBe(10)
      expect(treeVal(treeRight(mapped)!)).toBe(30)
    })

    it('should fold left', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      const sum = treeFoldl((acc: number, a: number) => acc + a, 0, t)
      expect(sum).toBe(6)
    })

    it('should fold right', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      const sum = treeFoldr((a: number, acc: number) => a + acc, 0, t)
      expect(sum).toBe(6)
    })

    it('should check forall', () => {
      const t = node(node(L(), 2, L()), 4, node(L(), 6, L()))
      expect(treeForall((x: number) => x > 0, t)).toBe(true)
      expect(treeForall((x: number) => x > 3, t)).toBe(false)
    })

    it('should check exists', () => {
      const t = node(node(L(), 2, L()), 4, node(L(), 6, L()))
      expect(treeExists((x: number) => x > 5, t)).toBe(true)
      expect(treeExists((x: number) => x > 10, t)).toBe(false)
    })

    it('should flatten tree', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      const flat = treeFlatten(t)
      expect(flat).toEqual([1, 2, 3])
    })

    it('should reverse tree', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      const rev = treeReverse(t)
      expect(treeVal(treeLeft(rev)!)).toBe(3)
      expect(treeVal(treeRight(rev)!)).toBe(1)
    })

    it('should compare trees for equality', () => {
      const t1 = node(node(L(), 1, L()), 2, L())
      const t2 = node(node(L(), 1, L()), 2, L())
      const t3 = node(L(), 2, node(L(), 1, L()))
      expect(treeEq(t1, t2)).toBe(true)
      expect(treeEq(t1, t3)).toBe(false)
    })

    it('should build balanced tree from sorted array', () => {
      const t = treeFromSortedArray([1, 2, 3, 4, 5, 6, 7])
      expect(treeSize(t)).toBe(7)
      expect(treeDepth(t)).toBe(3) // Balanced: ceil(log2(8)) = 3
    })
  })

  describe('Theorems', () => {
    it('should verify map_empty', () => {
      expect(map_empty((x: number) => x * 2)).toBe(true)
    })

    it('should verify map_identity', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      expect(map_identity(t)).toBe(true)
    })

    it('should verify map_compose', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      expect(map_compose((x: number) => x + 1, (x: number) => x * 2, t)).toBe(true)
    })

    it('should verify size_map', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      expect(size_map((x: number) => x * 2, t)).toBe(true)
    })

    it('should verify flatten_empty', () => {
      expect(flatten_empty()).toBe(true)
    })

    it('should verify reverse_reverse', () => {
      const t = node(node(L(), 1, L()), 2, node(L(), 3, L()))
      expect(reverse_reverse(t)).toBe(true)
    })

    it('should verify balanced_from_sorted', () => {
      expect(balanced_from_sorted([1, 2, 3, 4, 5, 6, 7])).toBe(true)
    })

    it('should pass all tree theorem tests', () => {
      const results = runTreeTheorems()
      expect(results.length).toBeGreaterThan(0)
      results.forEach(r => {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      })
    })
  })
})
