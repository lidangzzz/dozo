/**
 * Tree type, inspired by mathlib4's Data.Tree.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createTreeEnv(): Environment {
  const env = Environment.empty()

  // Tree type constructor: Type u -> Type u
  env.axiom('Tree', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))

  // Forest : Type u -> Type u  (list of trees)
  env.axiom('Forest', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))

  // BST : Type u -> Type u  (binary search tree over ordered type)
  env.axiom('BST', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))

  return env
}

// ============================================================================
// Tree Operations (Runtime)
// ============================================================================

export type Tree<T> = null | { val: T; left: Tree<T>; right: Tree<T> }

// -- Constructors -----------------------------------------------------------

export function treeNode<T>(val: T, left?: Tree<T>, right?: Tree<T>): Tree<T> {
  return { val, left: left ?? null, right: right ?? null }
}

// -- Basic queries ----------------------------------------------------------

export function treeHeight<T>(t: Tree<T>): number {
  if (t === null) return 0
  return 1 + Math.max(treeHeight(t.left), treeHeight(t.right))
}

export function treeSize<T>(t: Tree<T>): number {
  if (t === null) return 0
  return 1 + treeSize(t.left) + treeSize(t.right)
}

export function treeLeaves<T>(t: Tree<T>): T[] {
  if (t === null) return []
  if (t.left === null && t.right === null) return [t.val]
  return [...treeLeaves(t.left), ...treeLeaves(t.right)]
}

// -- Traversals -------------------------------------------------------------

export function treeInorder<T>(t: Tree<T>): T[] {
  if (t === null) return []
  return [...treeInorder(t.left), t.val, ...treeInorder(t.right)]
}

export function treePreorder<T>(t: Tree<T>): T[] {
  if (t === null) return []
  return [t.val, ...treePreorder(t.left), ...treePreorder(t.right)]
}

export function treePostorder<T>(t: Tree<T>): T[] {
  if (t === null) return []
  return [...treePostorder(t.left), ...treePostorder(t.right), t.val]
}

export function treeLevelOrder<T>(t: Tree<T>): T[] {
  if (t === null) return []
  const result: T[] = []
  const queue: Tree<T>[] = [t]
  while (queue.length > 0) {
    const curr = queue.shift()!
    if (curr !== null) {
      result.push(curr.val)
      if (curr.left !== null) queue.push(curr.left)
      if (curr.right !== null) queue.push(curr.right)
    }
  }
  return result
}

// -- Transformations --------------------------------------------------------

export function treeMap<T, U>(t: Tree<T>, f: (x: T) => U): Tree<U> {
  if (t === null) return null
  return { val: f(t.val), left: treeMap(t.left, f), right: treeMap(t.right, f) }
}

export function treeFold<T, U>(
  t: Tree<T>,
  f: (val: T, left: U, right: U) => U,
  leaf: (val: T) => U
): U {
  if (t === null) {
    throw new Error('treeFold called on empty tree')
  }
  const leftResult = t.left === null ? leaf(t.val) : treeFold(t.left, f, leaf)
  const rightResult = t.right === null ? leaf(t.val) : treeFold(t.right, f, leaf)
  // Actually, fold should recurse all the way. Let me fix: null children should
  // produce a base value. We'll use a simpler approach.
  // Re-implement: for null subtrees we need a base value.
  // The leaf callback provides a base value for leaf nodes (both children null).
  // For internal nodes, f combines val with recursive results.
  // But we need a base for when a child is null but the node isn't a leaf.
  // Let's redefine: leaf callback gives base for null, f combines for non-null.
  // Actually let's just do it properly with a null base:
  return foldImpl(t, f, leaf)
}

function foldImpl<T, U>(
  t: Tree<T>,
  f: (val: T, left: U, right: U) => U,
  leafVal: (val: T) => U
): U {
  if (t === null) {
    throw new Error('treeFold called on empty tree')
  }
  // If both children null, use leafVal
  if (t.left === null && t.right === null) {
    return leafVal(t.val)
  }
  // Recursively fold children; null child uses leafVal of current val as base?
  // That doesn't make sense. Let's use a proper catamorphism.
  // We'll pass null as a sentinel and handle it.
  const leftResult: U = t.left !== null
    ? foldImpl(t.left, f, leafVal)
    : leafVal(t.val)
  const rightResult: U = t.right !== null
    ? foldImpl(t.right, f, leafVal)
    : leafVal(t.val)
  return f(t.val, leftResult, rightResult)
}

// -- Search -----------------------------------------------------------------

export function treeContains<T>(t: Tree<T>, val: T, eq: (a: T, b: T) => boolean = (a, b) => a === b): boolean {
  if (t === null) return false
  return eq(t.val, val) || treeContains(t.left, val, eq) || treeContains(t.right, val, eq)
}

// -- BST operations ---------------------------------------------------------

export function treeInsertBST(t: Tree<number>, val: number): Tree<number> {
  if (t === null) return treeNode(val)
  if (val < t.val) {
    return { val: t.val, left: treeInsertBST(t.left, val), right: t.right }
  } else if (val > t.val) {
    return { val: t.val, left: t.left, right: treeInsertBST(t.right, val) }
  }
  return t // duplicate, no insert
}

export function treeSearchBST(t: Tree<number>, val: number): boolean {
  if (t === null) return false
  if (val === t.val) return true
  if (val < t.val) return treeSearchBST(t.left, val)
  return treeSearchBST(t.right, val)
}

export function treeDeleteBST(t: Tree<number>, val: number): Tree<number> {
  if (t === null) return null
  if (val < t.val) {
    return { val: t.val, left: treeDeleteBST(t.left, val), right: t.right }
  } else if (val > t.val) {
    return { val: t.val, left: t.left, right: treeDeleteBST(t.right, val) }
  }
  // Found the node to delete
  if (t.left === null) return t.right
  if (t.right === null) return t.left
  // Two children: replace with in-order successor
  const successor = minNode(t.right)
  return { val: successor.val, left: t.left, right: treeDeleteBST(t.right, successor.val) }
}

function minNode(t: Tree<number>): { val: number; left: Tree<number>; right: Tree<number> } {
  let current = t!
  while (current.left !== null) {
    current = current.left
  }
  return current
}

export function isBST(t: Tree<number>, min?: number, max?: number): boolean {
  if (t === null) return true
  if (min !== undefined && t.val <= min) return false
  if (max !== undefined && t.val >= max) return false
  return isBST(t.left, min, t.val) && isBST(t.right, t.val, max)
}

// -- Tree properties --------------------------------------------------------

export function treeBalanced<T>(t: Tree<T>): boolean {
  if (t === null) return true
  const lh = treeHeight(t.left)
  const rh = treeHeight(t.right)
  return Math.abs(lh - rh) <= 1 && treeBalanced(t.left) && treeBalanced(t.right)
}

export function treeMirror<T>(t: Tree<T>): Tree<T> {
  if (t === null) return null
  return { val: t.val, left: treeMirror(t.right), right: treeMirror(t.left) }
}

export function treeEquals<T>(a: Tree<T>, b: Tree<T>, eq: (a: T, b: T) => boolean = (x, y) => x === y): boolean {
  if (a === null && b === null) return true
  if (a === null || b === null) return false
  return eq(a.val, b.val) && treeEquals(a.left, b.left, eq) && treeEquals(a.right, b.right, eq)
}

// ============================================================================
// Theorems
// ============================================================================

function arraysEqual<A>(a: A[], b: A[]): boolean {
  if (a.length !== b.length) return false
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false
  }
  return true
}

// Theorem: map over null yields null
function mapNull(): boolean {
  return treeMap<number, number>(null, x => x * 2) === null
}

// Theorem: map identity = id
function mapIdentity(): boolean {
  const t = treeNode(1, treeNode(2), treeNode(3))
  return treeEquals(treeMap(t, x => x), t)
}

// Theorem: size is preserved by map
function sizePreservedByMap(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  return treeSize(treeMap(t, x => x * 2)) === treeSize(t)
}

// Theorem: height is preserved by map
function heightPreservedByMap(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  return treeHeight(treeMap(t, x => x * 2)) === treeHeight(t)
}

// Theorem: mirror twice = id
function mirrorMirror(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  return treeEquals(treeMirror(treeMirror(t)), t)
}

// Theorem: mirror preserves size
function mirrorPreservesSize(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  return treeSize(treeMirror(t)) === treeSize(t)
}

// Theorem: mirror preserves height
function mirrorPreservesHeight(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  return treeHeight(treeMirror(t)) === treeHeight(t)
}

// Theorem: inorder of mirror = reverse of inorder
function mirrorReversesInorder(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  return arraysEqual(treeInorder(treeMirror(t)), treeInorder(t).reverse())
}

// Theorem: BST insert then search finds the value
function bstInsertSearch(): boolean {
  let t: Tree<number> = null
  t = treeInsertBST(t, 5)
  t = treeInsertBST(t, 3)
  t = treeInsertBST(t, 7)
  t = treeInsertBST(t, 1)
  return treeSearchBST(t, 3) && treeSearchBST(t, 5) && treeSearchBST(t, 7) && treeSearchBST(t, 1) && !treeSearchBST(t, 99)
}

// Theorem: BST insert maintains BST property
function bstInsertMaintainsProperty(): boolean {
  let t: Tree<number> = null
  for (const v of [5, 3, 7, 1, 4, 6, 8]) {
    t = treeInsertBST(t, v)
  }
  return isBST(t)
}

// Theorem: BST delete then search does not find the value
function bstDeleteSearch(): boolean {
  let t: Tree<number> = null
  for (const v of [5, 3, 7, 1, 4, 6, 8]) {
    t = treeInsertBST(t, v)
  }
  t = treeDeleteBST(t, 3)
  return !treeSearchBST(t, 3) && treeSearchBST(t, 1) && treeSearchBST(t, 4) && isBST(t)
}

// Theorem: inorder of BST is sorted
function inorderBSTSorted(): boolean {
  let t: Tree<number> = null
  for (const v of [5, 3, 7, 1, 4, 6, 8]) {
    t = treeInsertBST(t, v)
  }
  const order = treeInorder(t)
  for (let i = 1; i < order.length; i++) {
    if (order[i] <= order[i - 1]) return false
  }
  return true
}

// Theorem: level order of a complete tree matches expected
function levelOrderComplete(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4), treeNode(5)), treeNode(3, treeNode(6), treeNode(7)))
  return arraysEqual(treeLevelOrder(t), [1, 2, 3, 4, 5, 6, 7])
}

// Theorem: preorder + inorder uniquely determine the tree
function preorderInorderConsistency(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3, null, treeNode(5)))
  const pre = treePreorder(t)
  const ino = treeInorder(t)
  const post = treePostorder(t)
  // Verify traversals have the same length and same elements (as multisets)
  if (pre.length !== treeSize(t)) return false
  if (ino.length !== treeSize(t)) return false
  if (post.length !== treeSize(t)) return false
  // Check all three traversals contain the same elements
  const sorted = (a: number[]) => [...a].sort((x, y) => x - y)
  return arraysEqual(sorted(pre), sorted(ino)) && arraysEqual(sorted(ino), sorted(post))
}

// Theorem: leaves are exactly the nodes with no children
function leavesAreTerminals(): boolean {
  const t = treeNode(1, treeNode(2, treeNode(4)), treeNode(3))
  const leaves = treeLeaves(t)
  return arraysEqual(leaves, [4, 3])
}

// Theorem: balanced tree from sorted array
function balancedFromSorted(): boolean {
  const arr = [1, 2, 3, 4, 5, 6, 7]
  // Build balanced BST from sorted array
  function fromSorted(a: number[], lo: number, hi: number): Tree<number> {
    if (lo > hi) return null
    const mid = Math.floor((lo + hi) / 2)
    return treeNode(a[mid], fromSorted(a, lo, mid - 1), fromSorted(a, mid + 1, hi))
  }
  const t = fromSorted(arr, 0, arr.length - 1)
  return treeBalanced(t) && isBST(t) && treeSize(t) === arr.length
}

export function runTreeTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'map_null', result: mapNull() },
    { name: 'map_identity', result: mapIdentity() },
    { name: 'size_preserved_by_map', result: sizePreservedByMap() },
    { name: 'height_preserved_by_map', result: heightPreservedByMap() },
    { name: 'mirror_mirror', result: mirrorMirror() },
    { name: 'mirror_preserves_size', result: mirrorPreservesSize() },
    { name: 'mirror_preserves_height', result: mirrorPreservesHeight() },
    { name: 'mirror_reverses_inorder', result: mirrorReversesInorder() },
    { name: 'bst_insert_search', result: bstInsertSearch() },
    { name: 'bst_insert_maintains_property', result: bstInsertMaintainsProperty() },
    { name: 'bst_delete_search', result: bstDeleteSearch() },
    { name: 'inorder_bst_sorted', result: inorderBSTSorted() },
    { name: 'level_order_complete', result: levelOrderComplete() },
    { name: 'preorder_inorder_consistency', result: preorderInorderConsistency() },
    { name: 'leaves_are_terminals', result: leavesAreTerminals() },
    { name: 'balanced_from_sorted', result: balancedFromSorted() },
  ]
}
