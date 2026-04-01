/**
 * HashMap / Dictionary operations, inspired by mathlib4's Data.HashMap.*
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

export function createHashMapEnv(): Environment {
  const env = Environment.empty()
  env.axiom('HashMap', ePi(eSort(lvlSucc(lvlZero)), ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))))
  return env
}

// Runtime: simple hash map using Map
export type HashMap<K, V> = Map<K, V>

export function hashMapEmpty<K, V>(): HashMap<K, V> {
  return new Map()
}

export function hashMapSingleton<K, V>(k: K, v: V): HashMap<K, V> {
  const m = new Map<K, V>()
  m.set(k, v)
  return m
}

export function hashMapFromArray<K, V>(entries: [K, V][]): HashMap<K, V> {
  return new Map(entries)
}

export function hashMapInsert<K, V>(m: HashMap<K, V>, k: K, v: V): HashMap<K, V> {
  const result = new Map(m)
  result.set(k, v)
  return result
}

export function hashMapGet<K, V>(m: HashMap<K, V>, k: K): V | null {
  return m.has(k) ? m.get(k)! : null
}

export function hashMapGetD<K, V>(m: HashMap<K, V>, k: K, defaultValue: V): V {
  return m.has(k) ? m.get(k)! : defaultValue
}

export function hashMapContains<K, V>(m: HashMap<K, V>, k: K): boolean {
  return m.has(k)
}

export function hashMapRemove<K, V>(m: HashMap<K, V>, k: K): HashMap<K, V> {
  const result = new Map(m)
  result.delete(k)
  return result
}

export function hashMapSize<K, V>(m: HashMap<K, V>): number {
  return m.size
}

export function hashMapIsEmpty<K, V>(m: HashMap<K, V>): boolean {
  return m.size === 0
}

export function hashMapKeys<K, V>(m: HashMap<K, V>): K[] {
  return Array.from(m.keys())
}

export function hashMapValues<K, V>(m: HashMap<K, V>): V[] {
  return Array.from(m.values())
}

export function hashMapEntries<K, V>(m: HashMap<K, V>): [K, V][] {
  return Array.from(m.entries())
}

export function hashMapMap<K, V, W>(f: (v: V, k: K) => W, m: HashMap<K, V>): HashMap<K, W> {
  const result = new Map<K, W>()
  for (const [k, v] of m) {
    result.set(k, f(v, k))
  }
  return result
}

export function hashMapFilter<K, V>(p: (v: V, k: K) => boolean, m: HashMap<K, V>): HashMap<K, V> {
  const result = new Map<K, V>()
  for (const [k, v] of m) {
    if (p(v, k)) result.set(k, v)
  }
  return result
}

export function hashMapFoldl<K, V, R>(f: (acc: R, v: V, k: K) => R, init: R, m: HashMap<K, V>): R {
  let acc = init
  for (const [k, v] of m) {
    acc = f(acc, v, k)
  }
  return acc
}

export function hashMapForall<K, V>(p: (v: V, k: K) => boolean, m: HashMap<K, V>): boolean {
  for (const [k, v] of m) {
    if (!p(v, k)) return false
  }
  return true
}

export function hashMapMerge<K, V>(m1: HashMap<K, V>, m2: HashMap<K, V>): HashMap<K, V> {
  const result = new Map<K, V>(m1)
  for (const [k, v] of m2) {
    result.set(k, v)
  }
  return result
}

export function hashMapUnion<K, V>(m1: HashMap<K, V>, m2: HashMap<K, V>): HashMap<K, V> {
  return hashMapMerge(m1, m2)
}

export function hashMapEq<K, V>(m1: HashMap<K, V>, m2: HashMap<K, V>): boolean {
  if (m1.size !== m2.size) return false
  for (const [k, v] of m1) {
    if (!m2.has(k) || m2.get(k) !== v) return false
  }
  return true
}

// Theorems
export function insert_get<K, V>(m: HashMap<K, V>, k: K, v: V): boolean {
  return hashMapGet(hashMapInsert(m, k, v), k) === v
}

export function get_insert_none<K, V>(m: HashMap<K, V>, k: K, v: V): boolean {
  const m2 = hashMapInsert(m, k, v)
  return hashMapGet(m2, k) === v
}

export function remove_empty<K, V>(k: K): boolean {
  return hashMapSize(hashMapRemove<K, V>(hashMapEmpty(), k)) === 0
}

export function insert_remove<K, V>(m: HashMap<K, V>, k: K, v: V): boolean {
  const m2 = hashMapInsert(hashMapRemove(m, k), k, v)
  return hashMapGet(m2, k) === v
}

export function size_insert_new<K, V>(m: HashMap<K, V>, k: K, v: V): boolean {
  const before = hashMapContains(m, k)
  const after = hashMapInsert(m, k, v)
  if (before) return hashMapSize(after) === hashMapSize(m)
  return hashMapSize(after) === hashMapSize(m) + 1
}

export function empty_size(): boolean {
  return hashMapSize(hashMapEmpty()) === 0
}

export function keys_size<K, V>(m: HashMap<K, V>): boolean {
  return hashMapKeys(m).length === hashMapSize(m)
}

export function values_size<K, V>(m: HashMap<K, V>): boolean {
  return hashMapValues(m).length === hashMapSize(m)
}

export function map_values<K, V>(m: HashMap<K, V>, f: (v: V, k: K) => V): boolean {
  const mapped = hashMapMap(f, m)
  return hashMapForall((v, k) => v === f(m.get(k)!, k), mapped)
}

export function merge_eq<K, V>(m: HashMap<K, V>): boolean {
  return hashMapEq(hashMapMerge(m, hashMapEmpty()), m)
}

export function runHashMapTheorems(): { name: string; result: boolean }[] {
  const m = hashMapFromArray([['a', 1], ['b', 2], ['c', 3]] as [string, number][])

  return [
    { name: 'insert_get', result: insert_get(m, 'd', 4) },
    { name: 'get_insert_none', result: get_insert_none(m, 'd', 4) },
    { name: 'remove_empty', result: remove_empty<string, number>('x') },
    { name: 'insert_remove', result: insert_remove(m, 'b', 5) },
    { name: 'size_insert_new', result: size_insert_new(m, 'd', 4) },
    { name: 'empty_size', result: empty_size() },
    { name: 'keys_size', result: keys_size(m) },
    { name: 'values_size', result: values_size(m) },
    { name: 'map_values', result: map_values(m, v => v * 2) },
    { name: 'merge_eq', result: merge_eq(m) },
  ]
}
