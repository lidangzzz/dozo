/**
 * Tests for Tree operations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createTreeEnv,
  treeNode,
  treeHeight,
  treeSize,
  treeLeaves,
  treeInorder,
  treePreorder,
  treePostorder,
  treeLevelOrder,
  treeMap,
  treeFold,
  treeContains,
  treeInsertBST,
  treeSearchBST,
  treeDeleteBST,
  isBST,
  treeBalanced,
  treeMirror,
  treeEquals,
  runTreeTheorems
} from '../src/Data/Tree'

describe('Tree operations', () => {
  // -- Environment -----------------------------------------------------------

  it('should create environment with Tree definitions', () => {
    const env = createTreeEnv()
    expect(env.has('Tree')).toBe(true)
    expect(env.has('Forest')).toBe(true)
    expect(env.has('BST')).toBe(true)
  })

  // -- Constructors ----------------------------------------------------------

  it('should create tree nodes', () => {
    const empty: Tree<number> = null
    expect(empty).toBeNull()

    const leaf = treeNode(1)
    expect(leaf).toEqual({ val: 1, left: null, right: null })

    const full = treeNode(2, treeNode(1), treeNode(3))
    expect(full!.val).toBe(2)
    expect(full!.left!.val).toBe(1)
    expect(full!.right!.val).toBe(3)
  })

  // -- Basic queries ---------------------------------------------------------

  it('should compute height', () => {
    expect(treeHeight(null)).toBe(0)
    expect(treeHeight(treeNode(1))).toBe(1)
    expect(treeHeight(treeNode(1, treeNode(2)))).toBe(2)
    expect(treeHeight(treeNode(1, treeNode(2, treeNode(3)), treeNode(4)))).toBe(3)
  })

  it('should compute size', () => {
    expect(treeSize(null)).toBe(0)
    expect(treeSize(treeNode(1))).toBe(1)
    expect(treeSize(treeNode(1, treeNode(2), treeNode(3)))).toBe(3)
    expect(treeSize(treeNode(1, treeNode(2, treeNode(4)), treeNode(3)))).toBe(4)
  })

  it('should collect leaves', () => {
    expect(treeLeaves(null)).toEqual([])
    expect(treeLeaves(treeNode(1))).toEqual([1])
    expect(treeLeaves(treeNode(1, treeNode(2), treeNode(3)))).toEqual([2, 3])
    expect(treeLeaves(treeNode(1, treeNode(2, treeNode(4)), treeNode(3)))).toEqual([4, 3])
  })

  // -- Traversals ------------------------------------------------------------

  it('should do inorder traversal', () => {
    expect(treeInorder(null)).toEqual([])
    expect(treeInorder(treeNode(1))).toEqual([1])
    const t = treeNode(2, treeNode(1), treeNode(3))
    expect(treeInorder(t)).toEqual([1, 2, 3])
    const deeper = treeNode(2, treeNode(1, treeNode(0)), treeNode(4, null, treeNode(5)))
    expect(treeInorder(deeper)).toEqual([0, 1, 2, 4, 5])
  })

  it('should do preorder traversal', () => {
    expect(treePreorder(null)).toEqual([])
    expect(treePreorder(treeNode(1))).toEqual([1])
    const t = treeNode(2, treeNode(1), treeNode(3))
    expect(treePreorder(t)).toEqual([2, 1, 3])
  })

  it('should do postorder traversal', () => {
    expect(treePostorder(null)).toEqual([])
    expect(treePostorder(treeNode(1))).toEqual([1])
    const t = treeNode(2, treeNode(1), treeNode(3))
    expect(treePostorder(t)).toEqual([1, 3, 2])
  })

  it('should do level-order traversal', () => {
    expect(treeLevelOrder(null)).toEqual([])
    expect(treeLevelOrder(treeNode(1))).toEqual([1])
    const t = treeNode(1, treeNode(2, treeNode(4), treeNode(5)), treeNode(3, treeNode(6), treeNode(7)))
    expect(treeLevelOrder(t)).toEqual([1, 2, 3, 4, 5, 6, 7])
  })

  // -- Transformations -------------------------------------------------------

  it('should map over tree', () => {
    expect(treeMap<number, number>(null, x => x * 2)).toBeNull()
    const t = treeNode(1, treeNode(2), treeNode(3))
    const mapped = treeMap(t, x => x * 10)
    expect(treeInorder(mapped)).toEqual([20, 10, 30])
  })

  it('should fold over tree', () => {
    const t = treeNode(2, treeNode(1), treeNode(3))
    // Sum using fold: leaf value gets node's own value, f adds them up
    const sum = treeFold(t, (val, left, right) => val + left + right, v => v)
    expect(sum).toBe(6)
  })

  // -- Search ----------------------------------------------------------------

  it('should check containment', () => {
    const t = treeNode(2, treeNode(1), treeNode(3))
    expect(treeContains(t, 1)).toBe(true)
    expect(treeContains(t, 2)).toBe(true)
    expect(treeContains(t, 3)).toBe(true)
    expect(treeContains(t, 99)).toBe(false)
    expect(treeContains(null, 1)).toBe(false)
  })

  // -- BST operations --------------------------------------------------------

  it('should insert into BST', () => {
    let t = treeNode(5)
    t = treeInsertBST(t, 3)
    t = treeInsertBST(t, 7)
    t = treeInsertBST(t, 1)
    expect(isBST(t)).toBe(true)
    expect(treeSize(t)).toBe(4)
    expect(treeInorder(t)).toEqual([1, 3, 5, 7])
  })

  it('should search BST', () => {
    let t: Tree<number> = null
    for (const v of [5, 3, 7, 1, 4, 6, 8]) {
      t = treeInsertBST(t, v)
    }
    expect(treeSearchBST(t, 5)).toBe(true)
    expect(treeSearchBST(t, 1)).toBe(true)
    expect(treeSearchBST(t, 8)).toBe(true)
    expect(treeSearchBST(t, 0)).toBe(false)
    expect(treeSearchBST(t, 9)).toBe(false)
  })

  it('should delete from BST', () => {
    let t: Tree<number> = null
    for (const v of [5, 3, 7, 1, 4, 6, 8]) {
      t = treeInsertBST(t, v)
    }
    // Delete leaf
    t = treeDeleteBST(t, 1)
    expect(treeSearchBST(t, 1)).toBe(false)
    expect(isBST(t)).toBe(true)

    // Delete node with one child
    let t2: Tree<number> = null
    for (const v of [5, 3, 7, 4]) {
      t2 = treeInsertBST(t2, v)
    }
    t2 = treeDeleteBST(t2, 3)
    expect(treeSearchBST(t2, 3)).toBe(false)
    expect(treeSearchBST(t2, 4)).toBe(true)
    expect(isBST(t2)).toBe(true)

    // Delete root (two children)
    let t3: Tree<number> = null
    for (const v of [5, 3, 7, 1, 4, 6, 8]) {
      t3 = treeInsertBST(t3, v)
    }
    t3 = treeDeleteBST(t3, 5)
    expect(treeSearchBST(t3, 5)).toBe(false)
    expect(isBST(t3)).toBe(true)
    expect(treeSize(t3)).toBe(6)
  })

  it('should verify BST property', () => {
    expect(isBST(null)).toBe(true)
    expect(isBST(treeNode(5))).toBe(true)
    // Valid BST
    const valid = treeNode(5, treeNode(3, treeNode(1), treeNode(4)), treeNode(7, treeNode(6), treeNode(8)))
    expect(isBST(valid)).toBe(true)
    // Invalid BST: left child > root
    const invalid = treeNode(5, treeNode(6), treeNode(7))
    expect(isBST(invalid)).toBe(false)
  })

  // -- Tree properties -------------------------------------------------------

  it('should check if balanced', () => {
    expect(treeBalanced(null)).toBe(true)
    expect(treeBalanced(treeNode(1))).toBe(true)
    expect(treeBalanced(treeNode(1, treeNode(2), treeNode(3)))).toBe(true)
    // Unbalanced: left height 3, right height 1
    const unbalanced = treeNode(1, treeNode(2, treeNode(3, treeNode(4))), treeNode(5))
    expect(treeBalanced(unbalanced)).toBe(false)
  })

  it('should mirror trees', () => {
    expect(treeMirror(null)).toBeNull()
    const t = treeNode(1, treeNode(2), treeNode(3))
    const mirrored = treeMirror(t)
    expect(mirrored!.val).toBe(1)
    expect(mirrored!.left!.val).toBe(3)
    expect(mirrored!.right!.val).toBe(2)
    // Mirror twice returns original
    expect(treeEquals(treeMirror(mirrored), t)).toBe(true)
  })

  it('should check structural equality', () => {
    expect(treeEquals(null, null)).toBe(true)
    expect(treeEquals(treeNode(1), null)).toBe(false)
    expect(treeEquals(null, treeNode(1))).toBe(false)

    const t1 = treeNode(1, treeNode(2), treeNode(3))
    const t2 = treeNode(1, treeNode(2), treeNode(3))
    const t3 = treeNode(1, treeNode(2), treeNode(4))
    expect(treeEquals(t1, t2)).toBe(true)
    expect(treeEquals(t1, t3)).toBe(false)

    // Custom equality
    const a = treeNode('hello', treeNode('world'))
    const b = treeNode('HELLO', treeNode('WORLD'))
    expect(treeEquals(a, b, (x, y) => x.toUpperCase() === y.toUpperCase())).toBe(true)
  })

  // -- Theorems --------------------------------------------------------------

  it('should pass all tree theorem tests', () => {
    const results = runTreeTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})

type Tree<T> = null | { val: T; left: Tree<T>; right: Tree<T> }
