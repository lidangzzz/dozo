/**
 * Option type, inspired by mathlib4's Data.Option.Basic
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

export function createOptionEnv(): Environment {
  const env = Environment.empty()

  // Option : Type u -> Type u
  env.axiom('Option', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))

  // none : Option α
  env.define('Option.none', ePi(eSort(lvlSucc(lvlZero)), eApp(eConst('Option'), eVar(0))),
    eLam(eSort(lvlSucc(lvlZero)), eVar(0))
  )

  // some : α -> Option α
  env.define('Option.some',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eVar(0), eApp(eConst('Option'), eVar(1)))),
    eLam(eSort(lvlSucc(lvlZero)), eLam(eVar(0), eVar(0)))
  )

  return env
}

// ============================================================================
// Option Operations (Runtime)
// ============================================================================

export type Option<A> = A | null

export function none<A>(): Option<A> {
  return null
}

export function some<A>(a: A): Option<A> {
  return a
}

export function isNone<A>(o: Option<A>): boolean {
  return o === null
}

export function isSome<A>(o: Option<A>): boolean {
  return o !== null
}

export function get<A>(o: Option<A>): A {
  if (o === null) throw new Error('Option.get on none')
  return o
}

export function getD<A>(o: Option<A>, defaultValue: A): A {
  return o === null ? defaultValue : o
}

export function getOrThrow<A>(o: Option<A>, msg: string): A {
  if (o === null) throw new Error(msg)
  return o
}

export function map<A, B>(f: (a: A) => B, o: Option<A>): Option<B> {
  return o === null ? null : f(o)
}

export function mapOr<A, B>(f: (a: A) => B, defaultValue: B, o: Option<A>): B {
  return o === null ? defaultValue : f(o)
}

export function flatMap<A, B>(f: (a: A) => Option<B>, o: Option<A>): Option<B> {
  return o === null ? null : f(o)
}

export function orElse<A>(o1: Option<A>, o2: () => Option<A>): Option<A> {
  return o1 !== null ? o1 : o2()
}

export function filter<A>(p: (a: A) => boolean, o: Option<A>): Option<A> {
  if (o === null) return null
  return p(o) ? o : null
}

export function zip<A, B>(o1: Option<A>, o2: Option<B>): Option<[A, B]> {
  if (o1 === null || o2 === null) return null
  return [o1, o2]
}

export function unzip<A, B>(o: Option<[A, B]>): [Option<A>, Option<B>] {
  if (o === null) return [null, null]
  return [o[0], o[1]]
}

export function toArray<A>(o: Option<A>): A[] {
  return o === null ? [] : [o]
}

export function toList<A>(o: Option<A>): A[] {
  return toArray(o)
}

export function fromNullable<A>(a: A | null | undefined): Option<A> {
  return a ?? null
}

export function isEq<A>(o1: Option<A>, o2: Option<A>): boolean {
  return o1 === o2
}

export function contains<A>(a: A, o: Option<A>): boolean {
  return o !== null && o === a
}

export function forall<A>(p: (a: A) => boolean, o: Option<A>): boolean {
  return o === null || p(o)
}

export function exists<A>(p: (a: A) => boolean, o: Option<A>): boolean {
  return o !== null && p(o)
}

// ============================================================================
// Theorems
// ============================================================================

export function some_get<A>(a: A): boolean {
  return get(some(a)) === a
}

export function isNone_none(): boolean {
  return isNone(none())
}

export function isSome_some<A>(a: A): boolean {
  return isSome(some(a))
}

export function map_none<A, B>(f: (a: A) => B): boolean {
  return isNone(map(f, none()))
}

export function map_some<A, B>(f: (a: A) => B, a: A): boolean {
  return map(f, some(a)) === f(a)
}

export function flatMap_none<A, B>(f: (a: A) => Option<B>): boolean {
  return isNone(flatMap(f, none()))
}

export function flatMap_some<A, B>(f: (a: A) => Option<B>, a: A): boolean {
  return flatMap(f, some(a)) === f(a)
}

export function getD_none<A>(defaultVal: A): boolean {
  return getD(none(), defaultVal) === defaultVal
}

export function getD_some<A>(a: A, defaultVal: A): boolean {
  return getD(some(a), defaultVal) === a
}

export function filter_none<A>(p: (a: A) => boolean): boolean {
  return isNone(filter(p, none()))
}

export function filter_some_true<A>(p: (a: A) => boolean, a: A): boolean {
  return p(a) ? filter(p, some(a)) === a : true
}

export function filter_some_false<A>(p: (a: A) => boolean, a: A): boolean {
  return !p(a) ? isNone(filter(p, some(a))) : true
}

export function map_map<A, B, C>(f: (b: B) => C, g: (a: A) => B, o: Option<A>): boolean {
  const left = map(f, map(g, o))
  const right = map(a => f(g(a)), o)
  return left === right
}

export function orElse_left<A>(a: A): boolean {
  return orElse(some(a), () => none()) === a
}

export function orElse_right<A>(a: A): boolean {
  return orElse(none(), () => some(a)) === a
}

export function zip_some_some<A, B>(a: A, b: B): boolean {
  const z = zip(some(a), some(b))
  return z !== null && z[0] === a && z[1] === b
}

export function zip_none_left<A, B>(b: B): boolean {
  return isNone(zip(none(), some(b)))
}

export function zip_none_right<A, B>(a: A): boolean {
  return isNone(zip(some(a), none()))
}

export function unzip_some<A, B>(a: A, b: B): boolean {
  const [o1, o2] = unzip(some([a, b]))
  return o1 === a && o2 === b
}

export function unzip_none(): boolean {
  const [o1, o2] = unzip(none())
  return isNone(o1) && isNone(o2)
}

export function runOptionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  results.push({ name: 'isNone_none', result: isNone_none() })
  results.push({ name: 'isSome_some(1)', result: isSome_some(1) })
  results.push({ name: 'some_get(1)', result: some_get(1) })
  results.push({ name: 'map_none', result: map_none((x: number) => x * 2) })
  results.push({ name: 'map_some(1)', result: map_some((x: number) => x * 2, 1) })
  results.push({ name: 'flatMap_none', result: flatMap_none((x: number) => some(x * 2)) })
  results.push({ name: 'flatMap_some(1)', result: flatMap_some((x: number) => some(x * 2), 1) })
  results.push({ name: 'getD_none(0)', result: getD_none(0) })
  results.push({ name: 'getD_some(1, 0)', result: getD_some(1, 0) })
  results.push({ name: 'filter_none', result: filter_none((x: number) => x > 0) })
  results.push({ name: 'filter_some_true', result: filter_some_true((x: number) => x > 0, 1) })
  results.push({ name: 'filter_some_false', result: filter_some_false((x: number) => x > 0, -1) })
  results.push({ name: 'map_map', result: map_map((x: number) => x + 1, (x: number) => x * 2, some(3)) })
  results.push({ name: 'orElse_left(1)', result: orElse_left(1) })
  results.push({ name: 'orElse_right(1)', result: orElse_right(1) })
  results.push({ name: 'zip_some_some', result: zip_some_some(1, 2) })
  results.push({ name: 'zip_none_left', result: zip_none_left(2) })
  results.push({ name: 'zip_none_right', result: zip_none_right(1) })
  results.push({ name: 'unzip_some', result: unzip_some(1, 2) })
  results.push({ name: 'unzip_none', result: unzip_none() })

  return results
}
