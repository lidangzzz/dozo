/**
 * Product type (pairs), inspired by mathlib4's Data.Prod.Basic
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

export function createProdEnv(): Environment {
  const env = Environment.empty()

  // Prod : Type u -> Type v -> Type (max u v)
  env.axiom('Prod',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))
  )

  // mk : α -> β -> Prod α β
  env.define('Prod.mk',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)),
        ePi(eVar(1),
          ePi(eVar(1), eApp(eApp(eConst('Prod'), eVar(3)), eVar(2)))))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eSort(lvlSucc(lvlZero)),
        eLam(eVar(1), eLam(eVar(1), eVar(0)))))
  )

  // fst : Prod α β -> α
  env.define('Prod.fst',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)),
        ePi(eApp(eApp(eConst('Prod'), eVar(1)), eVar(0)), eVar(1)))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eSort(lvlSucc(lvlZero)),
        eLam(eApp(eApp(eConst('Prod'), eVar(1)), eVar(0)), eVar(0))))
  )

  // snd : Prod α β -> β
  env.define('Prod.snd',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eSort(lvlSucc(lvlZero)),
        ePi(eApp(eApp(eConst('Prod'), eVar(1)), eVar(0)), eVar(0)))),
    eLam(eSort(lvlSucc(lvlZero)),
      eLam(eSort(lvlSucc(lvlZero)),
        eLam(eApp(eApp(eConst('Prod'), eVar(1)), eVar(0)), eVar(0))))
  )

  return env
}

// ============================================================================
// Prod Operations (Runtime)
// ============================================================================

export type Prod<A, B> = [A, B]

export function mk<A, B>(fst: A, snd: B): Prod<A, B> {
  return [fst, snd]
}

export function fst<A, B>(p: Prod<A, B>): A {
  return p[0]
}

export function snd<A, B>(p: Prod<A, B>): B {
  return p[1]
}

export function swap<A, B>(p: Prod<A, B>): Prod<B, A> {
  return [p[1], p[0]]
}

export function map<A, B, C, D>(f: (a: A) => C, g: (b: B) => D, p: Prod<A, B>): Prod<C, D> {
  return [f(p[0]), g(p[1])]
}

export function mapFst<A, B, C>(f: (a: A) => C, p: Prod<A, B>): Prod<C, B> {
  return [f(p[0]), p[1]]
}

export function mapSnd<A, B, D>(g: (b: B) => D, p: Prod<A, B>): Prod<A, D> {
  return [p[0], g(p[1])]
}

export function eq<A, B>(p1: Prod<A, B>, p2: Prod<A, B>): boolean {
  return p1[0] === p2[0] && p1[1] === p2[1]
}

export function isEq<A, B>(p1: Prod<A, B>, p2: Prod<A, B>): boolean {
  return eq(p1, p2)
}

export function curry<A, B, C>(f: (p: Prod<A, B>) => C, a: A, b: B): C {
  return f([a, b])
}

export function uncurry<A, B, C>(f: (a: A, b: B) => C, p: Prod<A, B>): C {
  return f(p[0], p[1])
}

export function zip<A, B>(a: A, b: B): Prod<A, B> {
  return [a, b]
}

export function unzip<A, B>(p: Prod<A, B>): [A, B] {
  return p
}

export function lex<A, B>(cmpA: (a1: A, a2: A) => number, cmpB: (b1: B, b2: B) => number, p1: Prod<A, B>, p2: Prod<A, B>): number {
  const c = cmpA(p1[0], p2[0])
  if (c !== 0) return c
  return cmpB(p1[1], p2[1])
}

// ============================================================================
// Theorems
// ============================================================================

export function fst_mk<A, B>(a: A, b: B): boolean {
  return fst(mk(a, b)) === a
}

export function snd_mk<A, B>(a: A, b: B): boolean {
  return snd(mk(a, b)) === b
}

export function mk_fst_snd<A, B>(p: Prod<A, B>): boolean {
  return eq(mk(fst(p), snd(p)), p)
}

export function swap_swap<A, B>(p: Prod<A, B>): boolean {
  return eq(swap(swap(p)), p)
}

export function swap_mk<A, B>(a: A, b: B): boolean {
  return eq(swap(mk(a, b)), mk(b, a))
}

export function map_mk<A, B, C, D>(f: (a: A) => C, g: (b: B) => D, a: A, b: B): boolean {
  return eq(map(f, g, mk(a, b)), mk(f(a), g(b)))
}

export function mapFst_mk<A, B, C>(f: (a: A) => C, a: A, b: B): boolean {
  return eq(mapFst(f, mk(a, b)), mk(f(a), b))
}

export function mapSnd_mk<A, B, D>(g: (b: B) => D, a: A, b: B): boolean {
  return eq(mapSnd(g, mk(a, b)), mk(a, g(b)))
}

export function curry_uncurry<A, B, C>(f: (a: A, b: B) => C, a: A, b: B): boolean {
  // uncurry turns (a, b) => c into p => c
  // curry turns p => c into (a, b) => c
  // So curry(uncurry(f)) should equal f
  const uncurriedF = (p: Prod<A, B>) => f(fst(p), snd(p))
  const res = curry(uncurriedF, a, b)
  return res === f(a, b)
}

export function uncurry_curry<A, B, C>(f: (p: Prod<A, B>) => C, p: Prod<A, B>): boolean {
  // curry(f, a, b) = f([a, b])
  // uncurry((a, b) => f([a, b]), p) = f([fst(p), snd(p)]) = f(p)
  const g = (a: A, b: B) => f([a, b])
  return uncurry(g, p) === f(p)
}

export function lex_refl<A, B>(cmpA: (a1: A, a2: A) => number, cmpB: (b1: B, b2: B) => number, p: Prod<A, B>): boolean {
  return lex(cmpA, cmpB, p, p) === 0
}

export function lex_trans<A, B>(cmpA: (a1: A, a2: A) => number, cmpB: (b1: B, b2: B) => number, p1: Prod<A, B>, p2: Prod<A, B>, p3: Prod<A, B>): boolean {
  const c12 = lex(cmpA, cmpB, p1, p2)
  const c23 = lex(cmpA, cmpB, p2, p3)
  if (c12 <= 0 && c23 <= 0) {
    return lex(cmpA, cmpB, p1, p3) <= 0
  }
  return true
}

export function runProdTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  const double = (x: number) => x * 2
  const addOne = (x: number) => x + 1
  const numCmp = (a: number, b: number) => a < b ? -1 : a > b ? 1 : 0

  results.push({ name: 'fst_mk(1,2)', result: fst_mk(1, 2) })
  results.push({ name: 'snd_mk(1,2)', result: snd_mk(1, 2) })
  results.push({ name: 'mk_fst_snd([1,2])', result: mk_fst_snd([1, 2]) })
  results.push({ name: 'swap_swap([1,2])', result: swap_swap([1, 2]) })
  results.push({ name: 'swap_mk(1,2)', result: swap_mk(1, 2) })
  results.push({ name: 'map_mk', result: map_mk(double, addOne, 1, 2) })
  results.push({ name: 'mapFst_mk', result: mapFst_mk(double, 1, 2) })
  results.push({ name: 'mapSnd_mk', result: mapSnd_mk(addOne, 1, 2) })
  results.push({ name: 'curry_uncurry', result: curry_uncurry((a, b) => a + b, 1, 2) })
  results.push({ name: 'uncurry_curry', result: uncurry_curry(p => p[0] + p[1], [1, 2]) })
  results.push({ name: 'lex_refl', result: lex_refl(numCmp, numCmp, [1, 2]) })
  results.push({ name: 'lex_trans', result: lex_trans(numCmp, numCmp, [1, 2], [1, 3], [2, 1]) })

  return results
}
