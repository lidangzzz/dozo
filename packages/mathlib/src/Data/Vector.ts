/**
 * Vector (fixed-size array), inspired by mathlib4's Data.Vector.Basic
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

export function createVectorEnv(): Environment {
  const env = Environment.empty()
  // Vector : Nat -> Type u -> Type u
  env.axiom('Vector', ePi(eConst('Nat'), ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))))
  return env
}

// Runtime representation: array with guaranteed length
export type Vector<A, N extends number> = A[] & { length: N }

export function vectorNil<A>(): Vector<A, 0> {
  return [] as unknown as Vector<A, 0>
}

export function vectorCons<A, N extends number>(a: A, v: Vector<A, N>): Vector<A, number> {
  return [a, ...v] as unknown as Vector<A, number>
}

export function vectorFromArray<A, N extends number>(arr: A[], n: N): Vector<A, N> | null {
  if (arr.length !== n) return null
  return arr as unknown as Vector<A, N>
}

export function vectorToArray<A, N extends number>(v: Vector<A, N>): A[] {
  return [...v]
}

export function vectorGet<A, N extends number>(v: Vector<A, N>, i: number): A | null {
  if (i < 0 || i >= v.length) return null
  return v[i]
}

export function vectorHead<A, N extends number>(v: Vector<A, N>): A | null {
  return v.length > 0 ? v[0] : null
}

export function vectorTail<A, N extends number>(v: Vector<A, N>): Vector<A, number> | null {
  return v.length > 0 ? v.slice(1) as unknown as Vector<A, number> : null
}

export function vectorLength<A, N extends number>(v: Vector<A, N>): number {
  return v.length
}

export function vectorMap<A, B, N extends number>(f: (a: A) => B, v: Vector<A, N>): Vector<B, N> {
  return v.map(f) as unknown as Vector<B, N>
}

export function vectorMapIdx<A, B, N extends number>(f: (i: number, a: A) => B, v: Vector<A, N>): Vector<B, N> {
  return v.map((a, i) => f(i, a)) as unknown as Vector<B, N>
}

export function vectorMapi<A, B, N extends number>(f: (i: number, a: A) => B, v: Vector<A, N>): Vector<B, N> {
  return vectorMapIdx(f, v)
}

export function vectorZip<A, B, N extends number>(v1: Vector<A, N>, v2: Vector<B, N>): Vector<[A, B], N> {
  const result: [A, B][] = []
  for (let i = 0; i < v1.length; i++) {
    result.push([v1[i], v2[i]])
  }
  return result as unknown as Vector<[A, B], N>
}

export function vectorUnzip<A, B, N extends number>(v: Vector<[A, B], N>): [Vector<A, N>, Vector<B, N>] {
  const as: A[] = []
  const bs: B[] = []
  for (const [a, b] of v) {
    as.push(a)
    bs.push(b)
  }
  return [as as unknown as Vector<A, N>, bs as unknown as Vector<B, N>]
}

export function vectorFoldl<A, B, N extends number>(f: (b: B, a: A) => B, init: B, v: Vector<A, N>): B {
  return v.reduce(f, init)
}

export function vectorFoldr<A, B, N extends number>(f: (a: A, b: B) => B, init: B, v: Vector<A, N>): B {
  return v.reduceRight((b, a) => f(a, b), init)
}

export function vectorReplicate<A, N extends number>(n: N, a: A): Vector<A, N> {
  return Array(n).fill(a) as unknown as Vector<A, N>
}

export function vectorAppend<A, M extends number, N extends number>(v1: Vector<A, M>, v2: Vector<A, N>): Vector<A, number> {
  return [...v1, ...v2] as unknown as Vector<A, number>
}

export function vectorTake<A, N extends number, K extends number>(v: Vector<A, N>, k: K): Vector<A, K> {
  return v.slice(0, k) as unknown as Vector<A, K>
}

export function vectorDrop<A, N extends number, K extends number>(v: Vector<A, N>, k: K): Vector<A, number> {
  return v.slice(k) as unknown as Vector<A, number>
}

export function vectorReverse<A, N extends number>(v: Vector<A, N>): Vector<A, N> {
  return [...v].reverse() as unknown as Vector<A, N>
}

export function vectorEq<A, N extends number>(v1: Vector<A, N>, v2: Vector<A, N>): boolean {
  if (v1.length !== v2.length) return false
  for (let i = 0; i < v1.length; i++) {
    if (v1[i] !== v2[i]) return false
  }
  return true
}

export function vectorForall<A, N extends number>(p: (a: A) => boolean, v: Vector<A, N>): boolean {
  return v.every(p)
}

export function vectorExists<A, N extends number>(p: (a: A) => boolean, v: Vector<A, N>): boolean {
  return v.some(p)
}

export function vectorFind<A, N extends number>(p: (a: A) => boolean, v: Vector<A, N>): A | null {
  return v.find(p) ?? null
}

export function vectorSum<N extends number>(v: Vector<number, N>): number {
  return v.reduce((a, b) => a + b, 0)
}

export function vectorProduct<N extends number>(v: Vector<number, N>): number {
  return v.reduce((a, b) => a * b, 1)
}

// Theorems
export function map_nil<A, B>(f: (a: A) => B): boolean {
  const nil = vectorNil<A>()
  const mapped = vectorMap(f, nil)
  return vectorLength(mapped) === 0
}

export function map_cons<A, B, N extends number>(f: (a: A) => B, a: A, v: Vector<A, N>): boolean {
  const cons = vectorCons(a, v)
  const mapped = vectorMap(f, cons)
  return vectorEq(mapped, vectorCons(f(a), vectorMap(f, v)))
}

export function replicate_length<A, N extends number>(n: N, a: A): boolean {
  const v = vectorReplicate(n, a)
  return vectorLength(v) === n
}

export function replicate_get<A, N extends number>(n: N, a: A): boolean {
  const v = vectorReplicate(n, a)
  for (let i = 0; i < Number(n); i++) {
    if (vectorGet(v, i) !== a) return false
  }
  return true
}

export function zip_length<A, B, N extends number>(v1: Vector<A, N>, v2: Vector<B, N>): boolean {
  return vectorLength(vectorZip(v1, v2)) === vectorLength(v1)
}

export function unzip_zip<A, B, N extends number>(v1: Vector<A, N>, v2: Vector<B, N>): boolean {
  const zipped = vectorZip(v1, v2)
  const [a1, b1] = vectorUnzip(zipped)
  return vectorEq(a1, v1) && vectorEq(b1, v2)
}

export function reverse_nil<A>(): boolean {
  return vectorLength(vectorReverse(vectorNil<A>())) === 0
}

export function reverse_length<A, N extends number>(v: Vector<A, N>): boolean {
  return vectorLength(vectorReverse(v)) === vectorLength(v)
}

export function reverse_reverse<A, N extends number>(v: Vector<A, N>): boolean {
  return vectorEq(vectorReverse(vectorReverse(v)), v)
}

export function runVectorTheorems(): { name: string; result: boolean }[] {
  const v1 = vectorCons(1, vectorCons(2, vectorCons(3, vectorNil())))
  const v2 = vectorCons(4, vectorCons(5, vectorCons(6, vectorNil())))
  const double = (x: number) => x * 2

  return [
    { name: 'map_nil', result: map_nil(double) },
    { name: 'map_cons', result: map_cons(double, 1, vectorCons(2, vectorNil())) },
    { name: 'replicate_length', result: replicate_length(5, 42) },
    { name: 'replicate_get', result: replicate_get(3, 7) },
    { name: 'zip_length', result: zip_length(v1, v2) },
    { name: 'unzip_zip', result: unzip_zip(v1, v2) },
    { name: 'reverse_nil', result: reverse_nil() },
    { name: 'reverse_length', result: reverse_length(v1) },
    { name: 'reverse_reverse', result: reverse_reverse(v1) },
  ]
}
