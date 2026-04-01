/**
 * Sum type (disjoint union), inspired by mathlib4's Data.Sum.Basic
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

export function createSumEnv(): Environment {
  const env = Environment.empty()

  // Sum : Type u -> Type v -> Type (max u v)
  env.axiom('Sum',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))
  )

  // inl : α -> Sum α β
  env.define('Sum.inl',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)),
        ePi(eVar(1), eApp(eApp(eConst('Sum'), eVar(2)), eVar(1))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eSort(lvlSucc(lvlZero)),
        eLam(eVar(1), eVar(0))))
  )

  // inr : β -> Sum α β
  env.define('Sum.inr',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)),
        ePi(eVar(0), eApp(eApp(eConst('Sum'), eVar(2)), eVar(1))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eSort(lvlSucc(lvlZero)),
        eLam(eVar(0), eVar(0))))
  )

  return env
}

// ============================================================================
// Sum Operations (Runtime)
// ============================================================================

export type Sum<A, B> = { tag: 'inl'; value: A } | { tag: 'inr'; value: B }

// Re-export Sum type for convenience
export type { Sum as SumType }

export function inl<A, B>(a: A): Sum<A, B> {
  return { tag: 'inl', value: a }
}

export function inr<A, B>(b: B): Sum<A, B> {
  return { tag: 'inr', value: b }
}

export function isInl<A, B>(s: Sum<A, B>): boolean {
  return s.tag === 'inl'
}

export function isInr<A, B>(s: Sum<A, B>): boolean {
  return s.tag === 'inr'
}

export function getInl<A, B>(s: Sum<A, B>): A | null {
  return s.tag === 'inl' ? s.value : null
}

export function getInr<A, B>(s: Sum<A, B>): B | null {
  return s.tag === 'inr' ? s.value : null
}

export function elim<A, B, C>(f: (a: A) => C, g: (b: B) => C, s: Sum<A, B>): C {
  return s.tag === 'inl' ? f(s.value) : g(s.value)
}

export function map<A, B, C, D>(f: (a: A) => C, g: (b: B) => D, s: Sum<A, B>): Sum<C, D> {
  return s.tag === 'inl' ? inl(f(s.value)) : inr(g(s.value))
}

export function mapLeft<A, B, C>(f: (a: A) => C, s: Sum<A, B>): Sum<C, B> {
  return s.tag === 'inl' ? inl(f(s.value)) : inr(s.value)
}

export function mapRight<A, B, D>(g: (b: B) => D, s: Sum<A, B>): Sum<A, D> {
  return s.tag === 'inl' ? inl(s.value) : inr(g(s.value))
}

export function swap<A, B>(s: Sum<A, B>): Sum<B, A> {
  return s.tag === 'inl' ? inr(s.value) : inl(s.value)
}

export function isEq<A, B>(s1: Sum<A, B>, s2: Sum<A, B>): boolean {
  if (s1.tag !== s2.tag) return false
  return s1.value === s2.value
}

export function fold<A, B, C>(f: (a: A) => C, g: (b: B) => C, s: Sum<A, B>): C {
  return elim(f, g, s)
}

export function getOrElse<A, B>(s: Sum<A, B>, defaultA: (b: B) => A): A {
  return s.tag === 'inl' ? s.value : defaultA(s.value)
}

// ============================================================================
// Theorems
// ============================================================================

export function isInl_inl<A, B>(a: A): boolean {
  return isInl(inl(a))
}

export function isInr_inr<A, B>(b: B): boolean {
  return isInr(inr(b))
}

export function not_isInl_inr<A, B>(b: B): boolean {
  return !isInl(inr(b))
}

export function not_isInr_inl<A, B>(a: A): boolean {
  return !isInr(inl(a))
}

export function getInl_inl<A, B>(a: A): boolean {
  return getInl(inl<A, B>(a)) === a
}

export function getInr_inr<A, B>(b: B): boolean {
  return getInr(inr<A, B>(b)) === b
}

export function elim_inl<A, B, C>(f: (a: A) => C, g: (b: B) => C, a: A): boolean {
  return elim(f, g, inl(a)) === f(a)
}

export function elim_inr<A, B, C>(f: (a: A) => C, g: (b: B) => C, b: B): boolean {
  return elim(f, g, inr(b)) === g(b)
}

export function map_inl<A, B, C, D>(f: (a: A) => C, g: (b: B) => D, a: A): boolean {
  const result = map(f, g, inl<A, B>(a))
  return isInl(result) && getInl(result) === f(a)
}

export function map_inr<A, B, C, D>(f: (a: A) => C, g: (b: B) => D, b: B): boolean {
  const result = map(f, g, inr<A, B>(b))
  return isInr(result) && getInr(result) === g(b)
}

export function swap_inl<A, B>(a: A): boolean {
  const result = swap<A, B>(inl(a))
  return isInr(result) && getInr(result) === a
}

export function swap_inr<A, B>(b: B): boolean {
  const result = swap<A, B>(inr(b))
  return isInl(result) && getInl(result) === b
}

export function swap_swap<A, B>(s: Sum<A, B>): boolean {
  return isEq(swap(swap(s)), s)
}

export function mapLeft_inl<A, B, C>(f: (a: A) => C, a: A): boolean {
  const result = mapLeft(f, inl<A, B>(a))
  return isInl(result) && getInl(result) === f(a)
}

export function mapLeft_inr<A, B, C>(f: (a: A) => C, b: B): boolean {
  const result = mapLeft<A, B, C>(f, inr(b))
  return isInr(result) && getInr(result) === b
}

export function mapRight_inl<A, B, D>(g: (b: B) => D, a: A): boolean {
  const result = mapRight<A, B, D>(g, inl(a))
  return isInl(result) && getInl(result) === a
}

export function mapRight_inr<A, B, D>(g: (b: B) => D, b: B): boolean {
  const result = mapRight(g, inr<A, B>(b))
  return isInr(result) && getInr(result) === g(b)
}

export function runSumTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  const double = (x: number) => x * 2
  const addOne = (x: number) => x + 1

  results.push({ name: 'isInl_inl(1)', result: isInl_inl<number, string>(1) })
  results.push({ name: 'isInr_inr("a")', result: isInr_inr<number, string>('a') })
  results.push({ name: 'not_isInl_inr("a")', result: not_isInl_inr<number, string>('a') })
  results.push({ name: 'not_isInr_inl(1)', result: not_isInr_inl<number, string>(1) })
  results.push({ name: 'getInl_inl(1)', result: getInl_inl<number, string>(1) })
  results.push({ name: 'getInr_inr("a")', result: getInr_inr<number, string>('a') })
  results.push({ name: 'elim_inl', result: elim_inl(double, addOne, 5) })
  results.push({ name: 'elim_inr', result: elim_inr(double, addOne, 5) })
  results.push({ name: 'map_inl', result: map_inl(double, addOne, 5) })
  results.push({ name: 'map_inr', result: map_inr(double, addOne, 5) })
  results.push({ name: 'swap_inl', result: swap_inl<number, string>(1) })
  results.push({ name: 'swap_inr', result: swap_inr<number, string>('a') })
  results.push({ name: 'swap_swap(inl)', result: swap_swap(inl<number, string>(1)) })
  results.push({ name: 'swap_swap(inr)', result: swap_swap(inr<number, string>('a')) })
  results.push({ name: 'mapLeft_inl', result: mapLeft_inl(double, 5) })
  results.push({ name: 'mapLeft_inr', result: mapLeft_inr(double, 'a') })
  results.push({ name: 'mapRight_inl', result: mapRight_inl(addOne, 5) })
  results.push({ name: 'mapRight_inr', result: mapRight_inr(addOne, 5) })

  return results
}
