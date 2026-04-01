/**
 * Array operations, inspired by mathlib4's Data.Array.Basic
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

export function createArrayEnv(): Environment {
  const env = Environment.empty()
  // Array : Type u -> Type u
  env.axiom('Array', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))
  return env
}

// Runtime operations
export function arrayEmpty<A>(): A[] {
  return []
}

export function arrayMk<A>(...elements: A[]): A[] {
  return elements
}

export function arrayFromList<A>(list: A[]): A[] {
  return [...list]
}

export function arrayToList<A>(arr: A[]): A[] {
  return [...arr]
}

export function arrayGet<A>(arr: A[], i: number): A | null {
  if (i < 0 || i >= arr.length) return null
  return arr[i]
}

export function arrayGetD<A>(arr: A[], i: number, defaultValue: A): A {
  const val = arrayGet(arr, i)
  return val === null ? defaultValue : val
}

export function arrayGetOrThrow<A>(arr: A[], i: number): A {
  const val = arrayGet(arr, i)
  if (val === null) throw new Error(`Index ${i} out of bounds`)
  return val
}

export function arraySet<A>(arr: A[], i: number, a: A): A[] | null {
  if (i < 0 || i >= arr.length) return null
  const result = [...arr]
  result[i] = a
  return result
}

export function arrayPush<A>(arr: A[], a: A): A[] {
  return [...arr, a]
}

export function arrayPop<A>(arr: A[]): [A[], A | null] {
  if (arr.length === 0) return [arr, null]
  return [arr.slice(0, -1), arr[arr.length - 1]]
}

export function arraySize<A>(arr: A[]): number {
  return arr.length
}

export function arrayIsEmpty<A>(arr: A[]): boolean {
  return arr.length === 0
}

export function arrayMap<A, B>(f: (a: A) => B, arr: A[]): B[] {
  return arr.map(f)
}

export function arrayMapIdx<A, B>(f: (i: number, a: A) => B, arr: A[]): B[] {
  return arr.map((a, i) => f(i, a))
}

export function arrayFilter<A>(p: (a: A) => boolean, arr: A[]): A[] {
  return arr.filter(p)
}

export function arrayFilterIdx<A>(p: (i: number, a: A) => boolean, arr: A[]): A[] {
  return arr.filter((a, i) => p(i, a))
}

export function arrayFoldl<A, B>(f: (b: B, a: A) => B, init: B, arr: A[]): B {
  return arr.reduce(f, init)
}

export function arrayFoldr<A, B>(f: (a: A, b: B) => B, init: B, arr: A[]): B {
  return arr.reduceRight((b, a) => f(a, b), init)
}

export function arrayForall<A>(p: (a: A) => boolean, arr: A[]): boolean {
  return arr.every(p)
}

export function arrayExists<A>(p: (a: A) => boolean, arr: A[]): boolean {
  return arr.some(p)
}

export function arrayFind<A>(p: (a: A) => boolean, arr: A[]): A | null {
  return arr.find(p) ?? null
}

export function arrayFindIdx<A>(p: (a: A) => boolean, arr: A[]): number {
  return arr.findIndex(p)
}

export function arrayContains<A>(arr: A[], a: A): boolean {
  return arr.includes(a)
}

export function arrayIndexOf<A>(arr: A[], a: A): number {
  return arr.indexOf(a)
}

export function arrayAppend<A>(arr1: A[], arr2: A[]): A[] {
  return [...arr1, ...arr2]
}

export function arrayConcat<A>(arrs: A[][]): A[] {
  return arrs.flat()
}

export function arrayReverse<A>(arr: A[]): A[] {
  return [...arr].reverse()
}

export function arrayTake<A>(arr: A[], n: number): A[] {
  return arr.slice(0, n)
}

export function arrayDrop<A>(arr: A[], n: number): A[] {
  return arr.slice(n)
}

export function arraySlice<A>(arr: A[], start: number, end: number): A[] {
  return arr.slice(start, end)
}

export function arrayPartition<A>(p: (a: A) => boolean, arr: A[]): [A[], A[]] {
  const left: A[] = []
  const right: A[] = []
  for (const a of arr) {
    if (p(a)) {
      left.push(a)
    } else {
      right.push(a)
    }
  }
  return [left, right]
}

export function arrayZip<A, B>(arr1: A[], arr2: B[]): [A, B][] {
  const len = Math.min(arr1.length, arr2.length)
  const result: [A, B][] = []
  for (let i = 0; i < len; i++) {
    result.push([arr1[i], arr2[i]])
  }
  return result
}

export function arrayUnzip<A, B>(arr: [A, B][]): [A[], B[]] {
  const as: A[] = []
  const bs: B[] = []
  for (const [a, b] of arr) {
    as.push(a)
    bs.push(b)
  }
  return [as, bs]
}

export function arrayRange(start: number, end: number): number[] {
  const result: number[] = []
  for (let i = start; i < end; i++) {
    result.push(i)
  }
  return result
}

export function arrayReplicate<A>(n: number, a: A): A[] {
  return Array(n).fill(a)
}

export function arraySum(arr: number[]): number {
  return arr.reduce((a, b) => a + b, 0)
}

export function arrayProduct(arr: number[]): number {
  return arr.reduce((a, b) => a * b, 1)
}

export function arrayMaximum(arr: number[]): number | null {
  if (arr.length === 0) return null
  return Math.max(...arr)
}

export function arrayMinimum(arr: number[]): number | null {
  if (arr.length === 0) return null
  return Math.min(...arr)
}

export function arrayEq<A>(arr1: A[], arr2: A[]): boolean {
  if (arr1.length !== arr2.length) return false
  for (let i = 0; i < arr1.length; i++) {
    const a = arr1[i], b = arr2[i]
    if (Array.isArray(a) && Array.isArray(b)) {
      if (!arrayEq(a as unknown[], b as unknown[])) return false
    } else if (a !== b) {
      return false
    }
  }
  return true
}

// Theorems
export function get_push<A>(arr: A[], a: A): boolean {
  const pushed = arrayPush(arr, a)
  return arrayGet(pushed, arr.length) === a
}

export function push_size<A>(arr: A[], a: A): boolean {
  return arraySize(arrayPush(arr, a)) === arraySize(arr) + 1
}

export function pop_push<A>(arr: A[], a: A): boolean {
  const pushed = arrayPush(arr, a)
  const [popped, _] = arrayPop(pushed)
  return arrayEq(popped, arr)
}

export function map_empty<A, B>(f: (a: A) => B): boolean {
  return arraySize(arrayMap(f, arrayEmpty())) === 0
}

export function map_push<A, B>(f: (a: A) => B, arr: A[], a: A): boolean {
  const pushed = arrayPush(arr, a)
  const mapped = arrayMap(f, pushed)
  return arrayGet(mapped, arr.length) === f(a)
}

export function filter_empty<A>(p: (a: A) => boolean): boolean {
  return arraySize(arrayFilter(p, arrayEmpty())) === 0
}

export function reverse_empty<A>(): boolean {
  return arraySize(arrayReverse(arrayEmpty<A>())) === 0
}

export function reverse_reverse<A>(arr: A[]): boolean {
  return arrayEq(arrayReverse(arrayReverse(arr)), arr)
}

export function append_empty_left<A>(arr: A[]): boolean {
  return arrayEq(arrayAppend(arrayEmpty(), arr), arr)
}

export function append_empty_right<A>(arr: A[]): boolean {
  return arrayEq(arrayAppend(arr, arrayEmpty()), arr)
}

export function append_size<A>(arr1: A[], arr2: A[]): boolean {
  return arraySize(arrayAppend(arr1, arr2)) === arraySize(arr1) + arraySize(arr2)
}

export function replicate_size<A>(n: number, a: A): boolean {
  return arraySize(arrayReplicate(n, a)) === n
}

export function replicate_get<A>(n: number, a: A): boolean {
  const arr = arrayReplicate(n, a)
  return arrayForall(x => x === a, arr)
}

export function range_size(start: number, end: number): boolean {
  return arraySize(arrayRange(start, end)) === end - start
}

export function range_get(start: number, end: number): boolean {
  const arr = arrayRange(start, end)
  for (let i = 0; i < arr.length; i++) {
    if (arr[i] !== start + i) return false
  }
  return true
}

export function zip_unzip<A, B>(arr: [A, B][]): boolean {
  const [as, bs] = arrayUnzip(arr)
  const zipped = arrayZip(as, bs)
  return arrayEq(zipped, arr)
}

export function sum_append(arr1: number[], arr2: number[]): boolean {
  return arraySum(arrayAppend(arr1, arr2)) === arraySum(arr1) + arraySum(arr2)
}

export function product_replicate(n: number, a: number): boolean {
  return arrayProduct(arrayReplicate(n, a)) === Math.pow(a, n)
}

export function runArrayTheorems(): { name: string; result: boolean }[] {
  const arr1 = [1, 2, 3]
  const arr2 = [4, 5]
  const double = (x: number) => x * 2
  const isEven = (x: number) => x % 2 === 0

  return [
    { name: 'get_push', result: get_push(arr1, 4) },
    { name: 'push_size', result: push_size(arr1, 4) },
    { name: 'pop_push', result: pop_push(arr1, 4) },
    { name: 'map_empty', result: map_empty(double) },
    { name: 'map_push', result: map_push(double, arr1, 4) },
    { name: 'filter_empty', result: filter_empty(isEven) },
    { name: 'reverse_empty', result: reverse_empty() },
    { name: 'reverse_reverse', result: reverse_reverse(arr1) },
    { name: 'append_empty_left', result: append_empty_left(arr1) },
    { name: 'append_empty_right', result: append_empty_right(arr1) },
    { name: 'append_size', result: append_size(arr1, arr2) },
    { name: 'replicate_size', result: replicate_size(5, 42) },
    { name: 'replicate_get', result: replicate_get(3, 7) },
    { name: 'range_size', result: range_size(0, 5) },
    { name: 'range_get', result: range_get(0, 5) },
    { name: 'zip_unzip', result: zip_unzip([[1, 'a'], [2, 'b']]) },
    { name: 'sum_append', result: sum_append(arr1, arr2) },
    { name: 'product_replicate', result: product_replicate(3, 2) },
  ]
}
