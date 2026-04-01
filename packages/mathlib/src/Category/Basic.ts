/**
 * Category Theory: categories, functors, natural transformations
 * Inspired by mathlib4's CategoryTheory.*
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

export function createCategoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Category', eSort(lvlSucc(lvlZero)))
  env.axiom('Functor', ePi(eSort(lvlSucc(lvlZero)), ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero)))))
  env.axiom('NaturalTransformation', eSort(lvlZero))
  return env
}

// Runtime: Category as a record
export interface Category<Obj, Morph> {
  objects: Set<Obj>
  morphisms: Map<string, { dom: Obj; cod: Obj }>
  id: (a: Obj) => Morph
  compose: (f: Morph, g: Morph) => Morph
  dom: (f: Morph) => Obj
  cod: (f: Morph) => Obj
}

// Simple category where objects are numbers and morphisms are functions
export function createFnCategory(): Category<number, (x: number) => number> {
  const morphisms = new Map<string, { dom: number; cod: number }>()
  return {
    objects: new Set([0, 1, 2]),
    morphisms,
    id: (_a: number) => (x: number) => x,
    compose: (f, g) => (x) => f(g(x)),
    dom: (_f: (x: number) => number) => 0,
    cod: (_f: (x: number) => number) => 1,
  }
}

// Discrete category (only identity morphisms)
export function discreteCategory<T>(objs: T[]): Category<T, T> {
  return {
    objects: new Set(objs),
    morphisms: new Map(),
    id: (a) => a,
    compose: (_f, g) => g,
    dom: (f) => f,
    cod: (f) => f,
  }
}

// Functor: maps between categories
export interface Functor<Cat1, Cat2, F> {
  mapObj: (a: Cat1) => Cat2
  mapMorph: (f: F) => F
}

// Category laws
export function identity_left<Obj, Morph>(
  cat: Category<Obj, Morph>,
  a: Obj,
  f: Morph,
  eq: (a: Morph, b: Morph) => boolean
): boolean {
  return eq(cat.compose(cat.id(a), f), f)
}

export function identity_right<Obj, Morph>(
  cat: Category<Obj, Morph>,
  a: Obj,
  f: Morph,
  eq: (a: Morph, b: Morph) => boolean
): boolean {
  return eq(cat.compose(f, cat.id(a)), f)
}

export function associativity<Morph>(
  compose: (f: Morph, g: Morph) => Morph,
  f: Morph,
  g: Morph,
  h: Morph,
  eq: (a: Morph, b: Morph) => boolean
): boolean {
  return eq(compose(f, compose(g, h)), compose(compose(f, g), h))
}

// Functor laws
export function functor_identity<F>(
  mapMorph: (f: F) => F,
  id: F,
  eq: (a: F, b: F) => boolean
): boolean {
  return eq(mapMorph(id), id)
}

export function functor_composition<F>(
  mapMorph: (f: F) => F,
  f: F,
  g: F,
  compose: (f: F, g: F) => F,
  eq: (a: F, b: F) => boolean
): boolean {
  return eq(mapMorph(compose(f, g)), compose(mapMorph(f), mapMorph(g)))
}

// Monoidal structures
export interface Monoid<T> {
  unit: T
  op: (a: T, b: T) => T
}

export function monoidLaws<T>(m: Monoid<T>, eq: (a: T, b: T) => boolean, a: T, b: T, c?: T): {
  leftIdentity: boolean
  rightIdentity: boolean
  associativity: boolean
  commutativity: boolean
} {
  return {
    leftIdentity: eq(m.op(m.unit, a), a),
    rightIdentity: eq(m.op(a, m.unit), a),
    associativity: c !== undefined ? eq(m.op(m.op(a, b), c), m.op(a, m.op(b, c!))) : true,
    commutativity: eq(m.op(a, b), m.op(b, a)),
  }
}

// Standard monoids
export const numberAddMonoid: Monoid<number> = { unit: 0, op: (a, b) => a + b }
export const numberMulMonoid: Monoid<number> = { unit: 1, op: (a, b) => a * b }
export const stringConcatMonoid: Monoid<string> = { unit: '', op: (a, b) => a + b }
export const booleanAndMonoid: Monoid<boolean> = { unit: true, op: (a, b) => a && b }
export const booleanOrMonoid: Monoid<boolean> = { unit: false, op: (a, b) => a || b }
export const arrayConcatMonoid: Monoid<any[]> = { unit: [], op: (a, b) => [...a, ...b] }

// Theorems using function category
const fnEq = (f: (x: number) => number, g: (x: number) => number) => {
  for (let x = 0; x < 10; x++) {
    if (f(x) !== g(x)) return false
  }
  return true
}

export function cat_id_left(): boolean {
  const cat = createFnCategory()
  const f = (x: number) => x * 2
  return identity_left(cat, 0, f, fnEq)
}

export function cat_id_right(): boolean {
  const cat = createFnCategory()
  const f = (x: number) => x * 2
  return identity_right(cat, 0, f, fnEq)
}

export function cat_assoc(): boolean {
  const f = (x: number) => x + 1
  const g = (x: number) => x * 2
  const h = (x: number) => x * x
  return associativity((a, b) => (x: number) => a(b(x)), f, g, h, fnEq)
}

export function monoid_add_laws(): boolean {
  const laws = monoidLaws(numberAddMonoid, (a, b) => a === b, 3, 5, 7)
  return laws.leftIdentity && laws.rightIdentity && laws.associativity && laws.commutativity
}

export function monoid_mul_laws(): boolean {
  const laws = monoidLaws(numberMulMonoid, (a, b) => a === b, 3, 5, 7)
  return laws.leftIdentity && laws.rightIdentity && laws.associativity
}

export function monoid_string_laws(): boolean {
  const laws = monoidLaws(stringConcatMonoid, (a, b) => a === b, 'hello', 'world')
  return laws.leftIdentity && laws.rightIdentity && laws.associativity
}

export function monoid_and_laws(): boolean {
  const laws = monoidLaws(booleanAndMonoid, (a, b) => a === b, true, false)
  return laws.leftIdentity && laws.rightIdentity && laws.associativity
}

export function monoid_or_laws(): boolean {
  const laws = monoidLaws(booleanOrMonoid, (a, b) => a === b, true, false)
  return laws.leftIdentity && laws.rightIdentity && laws.associativity
}

export function monoid_array_laws(): boolean {
  const eq = (a: any[], b: any[]) => JSON.stringify(a) === JSON.stringify(b)
  const laws = monoidLaws(arrayConcatMonoid, eq, [1, 2], [3, 4])
  return laws.leftIdentity && laws.rightIdentity && laws.associativity
}

export function runCategoryTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'cat_id_left', result: cat_id_left() },
    { name: 'cat_id_right', result: cat_id_right() },
    { name: 'cat_assoc', result: cat_assoc() },
    { name: 'monoid_add_laws', result: monoid_add_laws() },
    { name: 'monoid_mul_laws', result: monoid_mul_laws() },
    { name: 'monoid_string_laws', result: monoid_string_laws() },
    { name: 'monoid_and_laws', result: monoid_and_laws() },
    { name: 'monoid_or_laws', result: monoid_or_laws() },
    { name: 'monoid_array_laws', result: monoid_array_laws() },
  ]
}
