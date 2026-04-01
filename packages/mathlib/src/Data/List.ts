/**
 * List type, inspired by mathlib4's Data.List.Basic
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

export function createListEnv(): Environment {
  const env = Environment.empty()

  // List type constructor: Type u -> Type u
  env.axiom('List', ePi(eSort(lvlSucc(lvlZero)), eSort(lvlSucc(lvlZero))))

  // nil : List α
  env.define('List.nil', ePi(eSort(lvlSucc(lvlZero)), eApp(eConst('List'), eVar(0))),
    eLam(eSort(lvlSucc(lvlZero)), eVar(0))
  )

  // cons : α -> List α -> List α
  env.define('List.cons',
    ePi(eSort(lvlSucc(lvlZero)),
      ePi(eVar(0),
        ePi(eApp(eConst('List'), eVar(1)), eApp(eConst('List'), eVar(2))))),
    eLam(eSort(lvlSucc(lvlZero)), eLam(eVar(0), eLam(eVar(1), eVar(1))))
  )

  return env
}

// ============================================================================
// List Operations (Runtime)
// ============================================================================

export type List<A> = A[]

export function nil<A>(): A[] {
  return []
}

export function cons<A>(head: A, tail: A[]): A[] {
  return [head, ...tail]
}

export function head<A>(l: A[]): A | undefined {
  return l[0]
}

export function tail<A>(l: A[]): A[] {
  return l.slice(1)
}

export function isEmpty<A>(l: A[]): boolean {
  return l.length === 0
}

export function length<A>(l: A[]): number {
  return l.length
}

export function append<A>(l1: A[], l2: A[]): A[] {
  return [...l1, ...l2]
}

export function reverse<A>(l: A[]): A[] {
  return [...l].reverse()
}

export function map<A, B>(f: (a: A) => B, l: A[]): B[] {
  return l.map(f)
}

export function filter<A>(p: (a: A) => boolean, l: A[]): A[] {
  return l.filter(p)
}

export function foldl<A, B>(f: (b: B, a: A) => B, init: B, l: A[]): B {
  return l.reduce(f, init)
}

export function foldr<A, B>(f: (a: A, b: B) => B, init: B, l: A[]): B {
  return l.reduceRight(f, init)
}

export function flatten<A>(ll: A[][]): A[] {
  return ll.flat()
}

export function concat<A>(l: A[], a: A): A[] {
  return [...l, a]
}

export function get<A>(l: A[], i: number): A | undefined {
  return l[i]
}

export function set<A>(l: A[], i: number, a: A): A[] {
  const result = [...l]
  if (i >= 0 && i < l.length) {
    result[i] = a
  }
  return result
}

export function take<A>(l: A[], n: number): A[] {
  return l.slice(0, n)
}

export function drop<A>(l: A[], n: number): A[] {
  return l.slice(n)
}

export function nth<A>(l: A[], n: number): A | undefined {
  return n >= 0 && n < l.length ? l[n] : undefined
}

export function elem<A>(a: A, l: A[]): boolean {
  return l.includes(a)
}

export function indexOf<A>(a: A, l: A[]): number {
  return l.indexOf(a)
}

export function last<A>(l: A[]): A | undefined {
  return l[l.length - 1]
}

export function init<A>(l: A[]): A[] {
  return l.slice(0, -1)
}

export function replicate<A>(n: number, a: A): A[] {
  return Array(n).fill(a)
}

export function range(start: number, end: number): number[] {
  const result: number[] = []
  for (let i = start; i < end; i++) {
    result.push(i)
  }
  return result
}

export function zip<A, B>(l1: A[], l2: B[]): [A, B][] {
  const len = Math.min(l1.length, l2.length)
  const result: [A, B][] = []
  for (let i = 0; i < len; i++) {
    result.push([l1[i], l2[i]])
  }
  return result
}

export function unzip<A, B>(l: [A, B][]): [A[], B[]] {
  const as: A[] = []
  const bs: B[] = []
  for (const [a, b] of l) {
    as.push(a)
    bs.push(b)
  }
  return [as, bs]
}

export function partition<A>(p: (a: A) => boolean, l: A[]): [A[], A[]] {
  const left: A[] = []
  const right: A[] = []
  for (const a of l) {
    if (p(a)) {
      left.push(a)
    } else {
      right.push(a)
    }
  }
  return [left, right]
}

export function forall<A>(p: (a: A) => boolean, l: A[]): boolean {
  return l.every(p)
}

export function exists<A>(p: (a: A) => boolean, l: A[]): boolean {
  return l.some(p)
}

export function find<A>(p: (a: A) => boolean, l: A[]): A | undefined {
  return l.find(p)
}

export function findIndex<A>(p: (a: A) => boolean, l: A[]): number {
  return l.findIndex(p)
}

export function sum(l: number[]): number {
  return l.reduce((a, b) => a + b, 0)
}

export function product(l: number[]): number {
  return l.reduce((a, b) => a * b, 1)
}

export function maximum<A>(l: A[]): A | undefined {
  if (l.length === 0) return undefined
  return l.reduce((a, b) => a > b ? a : b)
}

export function minimum<A>(l: A[]): A | undefined {
  if (l.length === 0) return undefined
  return l.reduce((a, b) => a < b ? a : b)
}

export function sorted<A>(l: A[]): A[] {
  return [...l].sort()
}

export function sortWith<A>(l: A[], cmp: (a: A, b: A) => number): A[] {
  return [...l].sort(cmp)
}

export function intersperse<A>(sep: A, l: A[]): A[] {
  if (l.length === 0) return []
  const result: A[] = [l[0]]
  for (let i = 1; i < l.length; i++) {
    result.push(sep)
    result.push(l[i])
  }
  return result
}

export function intercalate<A>(sep: A[], l: A[][]): A[] {
  return flatten(intersperse(sep, l))
}

export function permutations<A>(l: A[]): A[][] {
  if (l.length <= 1) return [l]
  const result: A[][] = []
  for (let i = 0; i < l.length; i++) {
    const rest = [...l.slice(0, i), ...l.slice(i + 1)]
    for (const perm of permutations(rest)) {
      result.push([l[i], ...perm])
    }
  }
  return result
}

export function combinations<A>(n: number, l: A[]): A[][] {
  if (n === 0) return [[]]
  if (l.length === 0) return []
  const [head, ...tail] = l
  const withHead = combinations(n - 1, tail).map(c => [head, ...c])
  const withoutHead = combinations(n, tail)
  return [...withHead, ...withoutHead]
}

// ============================================================================
// Theorems
// ============================================================================

export function append_nil<A>(l: A[]): boolean {
  return arraysEqual(append(l, nil()), l)
}

export function nil_append<A>(l: A[]): boolean {
  return arraysEqual(append(nil(), l), l)
}

export function append_assoc<A>(l1: A[], l2: A[], l3: A[]): boolean {
  return arraysEqual(append(append(l1, l2), l3), append(l1, append(l2, l3)))
}

export function length_append<A>(l1: A[], l2: A[]): boolean {
  return length(append(l1, l2)) === length(l1) + length(l2)
}

export function reverse_nil<A>(): boolean {
  return reverse(nil<any>()).length === 0
}

export function reverse_cons<A>(a: A, l: A[]): boolean {
  const expected = append(reverse(l), cons(a, nil()))
  return arraysEqual(reverse(cons(a, l)), expected)
}

export function reverse_reverse<A>(l: A[]): boolean {
  return arraysEqual(reverse(reverse(l)), l)
}

export function map_nil<A, B>(f: (a: A) => B): boolean {
  return map(f, nil()).length === 0
}

export function map_cons<A, B>(f: (a: A) => B, a: A, l: A[]): boolean {
  return arraysEqual(map(f, cons(a, l)), cons(f(a), map(f, l)))
}

export function map_map<A, B, C>(f: (b: B) => C, g: (a: A) => B, l: A[]): boolean {
  return arraysEqual(map(f, map(g, l)), map(a => f(g(a)), l))
}

export function map_append<A, B>(f: (a: A) => B, l1: A[], l2: A[]): boolean {
  return arraysEqual(map(f, append(l1, l2)), append(map(f, l1), map(f, l2)))
}

export function filter_nil<A>(p: (a: A) => boolean): boolean {
  return filter(p, nil()).length === 0
}

export function foldl_nil<A, B>(f: (b: B, a: A) => B, init: B): boolean {
  return foldl(f, init, nil()) === init
}

export function foldr_nil<A, B>(f: (a: A, b: B) => B, init: B): boolean {
  return foldr(f, init, nil()) === init
}

export function length_cons<A>(a: A, l: A[]): boolean {
  return length(cons(a, l)) === length(l) + 1
}

export function length_map<A, B>(f: (a: A) => B, l: A[]): boolean {
  return length(map(f, l)) === length(l)
}

export function length_reverse<A>(l: A[]): boolean {
  return length(reverse(l)) === length(l)
}

// Helper function to compare arrays
function arraysEqual<A>(a1: A[], a2: A[]): boolean {
  if (a1.length !== a2.length) return false
  for (let i = 0; i < a1.length; i++) {
    if (a1[i] !== a2[i]) return false
  }
  return true
}

export function runListTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  const testList1: number[] = []
  const testList2: number[] = [1]
  const testList3: number[] = [1, 2, 3]
  const testList4: number[] = [4, 5]

  const double = (x: number) => x * 2
  const isEven = (x: number) => x % 2 === 0

  results.push({ name: 'append_nil([])', result: append_nil(testList1) })
  results.push({ name: 'append_nil([1,2,3])', result: append_nil(testList3) })
  results.push({ name: 'nil_append([])', result: nil_append(testList1) })
  results.push({ name: 'nil_append([1,2,3])', result: nil_append(testList3) })
  results.push({ name: 'append_assoc', result: append_assoc(testList2, testList3, testList4) })
  results.push({ name: 'length_append', result: length_append(testList3, testList4) })
  results.push({ name: 'reverse_nil', result: reverse_nil() })
  results.push({ name: 'reverse_cons', result: reverse_cons(1, [2, 3]) })
  results.push({ name: 'reverse_reverse', result: reverse_reverse(testList3) })
  results.push({ name: 'map_nil', result: map_nil(double) })
  results.push({ name: 'map_cons', result: map_cons(double, 1, [2, 3]) })
  results.push({ name: 'map_map', result: map_map(double, double, testList3) })
  results.push({ name: 'map_append', result: map_append(double, testList3, testList4) })
  results.push({ name: 'filter_nil', result: filter_nil(isEven) })
  results.push({ name: 'foldl_nil', result: foldl_nil((a, b) => a + b, 0) })
  results.push({ name: 'foldr_nil', result: foldr_nil((a, b) => a + b, 0) })
  results.push({ name: 'length_cons', result: length_cons(0, testList3) })
  results.push({ name: 'length_map', result: length_map(double, testList3) })
  results.push({ name: 'length_reverse', result: length_reverse(testList3) })

  return results
}
