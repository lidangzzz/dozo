/**
 * Heap / Priority Queue, inspired by mathlib4's Data.Tree.*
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
  env.axiom('Tree', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))
  return env
}

// Binary tree
export type Tree<A> = { tag: 'leaf' } | { tag: 'node'; left: Tree<A>; val: A; right: Tree<A> }

export function leaf<A>(): Tree<A> {
  return { tag: 'leaf' }
}

export function node<A>(left: Tree<A>, val: A, right: Tree<A>): Tree<A> {
  return { tag: 'node', left, val, right }
}

export function treeIsEmpty<A>(t: Tree<A>): boolean {
  return t.tag === 'leaf'
}

export function treeVal<A>(t: Tree<A>): A | null {
  return t.tag === 'node' ? t.val : null
}

export function treeLeft<A>(t: Tree<A>): Tree<A> | null {
  return t.tag === 'node' ? t.left : null
}

export function treeRight<A>(t: Tree<A>): Tree<A> | null {
  return t.tag === 'node' ? t.right : null
}

export function treeDepth<A>(t: Tree<A>): number {
  if (t.tag === 'leaf') return 0
  return 1 + Math.max(treeDepth(t.left), treeDepth(t.right))
}

export function treeSize<A>(t: Tree<A>): number {
  if (t.tag === 'leaf') return 0
  return 1 + treeSize(t.left) + treeSize(t.right)
}

export function treeMap<A, B>(f: (a: A) => B, t: Tree<A>): Tree<B> {
  if (t.tag === 'leaf') return { tag: 'leaf' }
  return { tag: 'node', left: treeMap(f, t.left), val: f(t.val), right: treeMap(f, t.right) }
}

export function treeFoldl<A, B>(f: (acc: B, a: A) => B, init: B, t: Tree<A>): B {
  if (t.tag === 'leaf') return init
  const leftAcc = treeFoldl(f, init, t.left)
  const midAcc = f(leftAcc, t.val)
  return treeFoldl(f, midAcc, t.right)
}

export function treeFoldr<A, B>(f: (a: A, acc: B) => B, init: B, t: Tree<A>): B {
  if (t.tag === 'leaf') return init
  const rightAcc = treeFoldr(f, init, t.right)
  const midAcc = f(t.val, rightAcc)
  return treeFoldr(f, midAcc, t.left)
}

export function treeForall<A>(p: (a: A) => boolean, t: Tree<A>): boolean {
  if (t.tag === 'leaf') return true
  return p(t.val) && treeForall(p, t.left) && treeForall(p, t.right)
}

export function treeExists<A>(p: (a: A) => boolean, t: Tree<A>): boolean {
  if (t.tag === 'leaf') return false
  return p(t.val) || treeExists(p, t.left) || treeExists(p, t.right)
}

export function treeFlatten<A>(t: Tree<A>): A[] {
  if (t.tag === 'leaf') return []
  return [...treeFlatten(t.left), t.val, ...treeFlatten(t.right)]
}

export function treeReverse<A>(t: Tree<A>): Tree<A> {
  if (t.tag === 'leaf') return { tag: 'leaf' }
  return { tag: 'node', left: treeReverse(t.right), val: t.val, right: treeReverse(t.left) }
}

export function treeEq<A>(t1: Tree<A>, t2: Tree<A>): boolean {
  if (t1.tag === 'leaf' && t2.tag === 'leaf') return true
  if (t1.tag === 'leaf' || t2.tag === 'leaf') return false
  const n1 = t1 as { tag: 'node'; left: Tree<A>; val: A; right: Tree<A> }
  const n2 = t2 as { tag: 'node'; left: Tree<A>; val: A; right: Tree<A> }
  return n1.val === n2.val && treeEq(n1.left, n2.left) && treeEq(n1.right, n2.right)
}

// Build balanced tree from sorted array
export function treeFromSortedArray<A>(arr: A[]): Tree<A> {
  if (arr.length === 0) return leaf()
  const mid = Math.floor(arr.length / 2)
  return node(
    treeFromSortedArray(arr.slice(0, mid)),
    arr[mid],
    treeFromSortedArray(arr.slice(mid + 1))
  )
}

// Theorems
export function map_empty<A, B>(f: (a: A) => B): boolean {
  return treeIsEmpty(treeMap(f, leaf()))
}

export function map_identity<A>(t: Tree<A>): boolean {
  return treeEq(treeMap(a => a, t), t)
}

export function map_compose<A, B, C>(f: (a: A) => B, g: (b: B) => C, t: Tree<A>): boolean {
  return treeEq(treeMap(g, treeMap(f, t)), treeMap(a => g(f(a)), t))
}

export function size_map<A, B>(f: (a: A) => B, t: Tree<A>): boolean {
  return treeSize(treeMap(f, t)) === treeSize(t)
}

export function depth_map<A, B>(f: (a: A) => B, t: Tree<A>): boolean {
  return treeDepth(treeMap(f, t)) === treeDepth(t)
}

export function flatten_empty(): boolean {
  return treeFlatten(leaf()).length === 0
}

export function flatten_size<A>(t: Tree<A>): boolean {
  return treeFlatten(t).length === treeSize(t)
}

export function reverse_empty(): boolean {
  return treeIsEmpty(treeReverse(leaf()))
}

export function reverse_reverse<A>(t: Tree<A>): boolean {
  return treeEq(treeReverse(treeReverse(t)), t)
}

export function depth_reverse<A>(t: Tree<A>): boolean {
  return treeDepth(treeReverse(t)) === treeDepth(t)
}

export function size_reverse<A>(t: Tree<A>): boolean {
  return treeSize(treeReverse(t)) === treeSize(t)
}

export function foldl_flatten<A>(t: Tree<A>): boolean {
  const flat = treeFlatten(t)
  const foldResult = treeFoldl((acc, a) => [...acc, a], [] as A[], t)
  if (flat.length !== foldResult.length) return false
  for (let i = 0; i < flat.length; i++) {
    if (flat[i] !== foldResult[i]) return false
  }
  return true
}

export function forall_true(t: Tree<number>): boolean {
  return treeForall(_ => true, t)
}

export function forall_exists_neg<A>(p: (a: A) => boolean, t: Tree<A>): boolean {
  return treeForall(a => !p(a), t) === !treeExists(p, t)
}

export function balanced_from_sorted(arr: number[]): boolean {
  const t = treeFromSortedArray(arr)
  // Balanced tree should have depth ~ log2(n+1)
  const n = treeSize(t)
  if (n === 0) return true
  const d = treeDepth(t)
  return d <= Math.ceil(Math.log2(n + 1)) + 1
}

export function runTreeTheorems(): { name: string; result: boolean }[] {
  const t: Tree<number> = node<number>(node(leaf<number>(), 1, node(leaf<number>(), 2, leaf<number>())), 3, node(node(leaf<number>(), 4, leaf<number>()), 5, leaf<number>()))
  const double = (x: number) => x * 2
  const inc = (x: number) => x + 1

  return [
    { name: 'map_empty', result: map_empty(double) },
    { name: 'map_identity', result: map_identity(t) },
    { name: 'map_compose', result: map_compose(double, inc, t) },
    { name: 'size_map', result: size_map(double, t) },
    { name: 'depth_map', result: depth_map(double, t) },
    { name: 'flatten_empty', result: flatten_empty() },
    { name: 'flatten_size', result: flatten_size(t) },
    { name: 'reverse_empty', result: reverse_empty() },
    { name: 'reverse_reverse', result: reverse_reverse(t) },
    { name: 'depth_reverse', result: depth_reverse(t) },
    { name: 'size_reverse', result: size_reverse(t) },
    { name: 'foldl_flatten', result: foldl_flatten(t) },
    { name: 'forall_true', result: forall_true(t) },
    { name: 'forall_exists_neg', result: forall_exists_neg((x: number) => x > 3, t) },
    { name: 'balanced_from_sorted', result: balanced_from_sorted([1, 2, 3, 4, 5, 6, 7]) },
  ]
}
