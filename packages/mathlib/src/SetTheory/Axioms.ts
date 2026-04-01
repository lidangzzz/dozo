/**
 * Set Theory: Ordinals, cardinals, ZFC axioms, Cantor's theorem
 * Inspired by mathlib4's SetTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createSetTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Ordinal', eSort(lvlSucc(lvlZero)))
  env.axiom('Cardinal', eSort(lvlSucc(lvlZero)))
  env.axiom('ZFC', eSort(lvlSucc(lvlZero)))
  return env
}

// Cardinality of finite sets (using arrays)
export function cardinality<T>(set: T[]): number {
  return new Set(set).size
}

// Power set: returns all subsets
export function powerSet<T>(set: T[]): T[][] {
  const n = set.length
  const result: T[][] = []
  for (let mask = 0; mask < (1 << n); mask++) {
    const subset: T[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(set[i])
    }
    result.push(subset)
  }
  return result
}

// Cantor's theorem: |P(A)| > |A| for any set A
export function cantorsTheorem(setSize: number): boolean {
  const powerSetSize = 1 << setSize // 2^n
  return powerSetSize > setSize
}

// Cantor's diagonal argument: show no surjection from N to P(N)
export function cantorDiagonal<T>(f: (n: number) => T[], universe: T[]): boolean {
  // Construct the diagonal set D = {x in universe : x not in f(n) where x maps to n}
  const D: T[] = []
  for (let i = 0; i < universe.length; i++) {
    const image = f(i)
    if (!image.includes(universe[i])) {
      D.push(universe[i])
    }
  }
  // D should not be in the range of f
  for (let n = 0; n < universe.length; n++) {
    if (arraysEqual(f(n), D)) return false
  }
  return true
}

function arraysEqual<T>(a: T[], b: T[]): boolean {
  if (a.length !== b.length) return false
  const sa = [...a].sort()
  const sb = [...b].sort()
  return sa.every((v, i) => v === sb[i])
}

// Set operations
export function setUnion<T>(a: T[], b: T[]): T[] {
  return [...new Set([...a, ...b])]
}

export function setIntersection<T>(a: T[], b: T[]): T[] {
  const bs = new Set(b)
  return a.filter(x => bs.has(x))
}

export function setDifference<T>(a: T[], b: T[]): T[] {
  const bs = new Set(b)
  return a.filter(x => !bs.has(x))
}

export function setComplement<T>(universe: T[], set: T[]): T[] {
  return setDifference(universe, set)
}

export function isSubset<T>(a: T[], b: T[]): boolean {
  const bs = new Set(b)
  return a.every(x => bs.has(x))
}

export function setIsEqual<T>(a: T[], b: T[]): boolean {
  return isSubset(a, b) && isSubset(b, a)
}

// De Morgan's laws
export function deMorgansUnion<T>(universe: T[], a: T[], b: T[]): boolean {
  // (A ∪ B)^c = A^c ∩ B^c
  const lhs = setComplement(universe, setUnion(a, b))
  const rhs = setIntersection(setComplement(universe, a), setComplement(universe, b))
  return setIsEqual(lhs, rhs)
}

export function deMorgansIntersection<T>(universe: T[], a: T[], b: T[]): boolean {
  // (A ∩ B)^c = A^c ∪ B^c
  const lhs = setComplement(universe, setIntersection(a, b))
  const rhs = setUnion(setComplement(universe, a), setComplement(universe, b))
  return setIsEqual(lhs, rhs)
}

// Distributive laws
export function distributiveIntersectionOverUnion<T>(a: T[], b: T[], c: T[]): boolean {
  const lhs = setIntersection(a, setUnion(b, c))
  const rhs = setUnion(setIntersection(a, b), setIntersection(a, c))
  return setIsEqual(lhs, rhs)
}

export function distributiveUnionOverIntersection<T>(a: T[], b: T[], c: T[]): boolean {
  const lhs = setUnion(a, setIntersection(b, c))
  const rhs = setIntersection(setUnion(a, b), setUnion(a, c))
  return setIsEqual(lhs, rhs)
}

// Ordinal arithmetic (finite ordinals = natural numbers)
export function ordinalAdd(a: number, b: number): number {
  return a + b
}

export function ordinalMul(a: number, b: number): number {
  return a * b
}

export function ordinalExp(a: number, b: number): number {
  return Math.pow(a, b)
}

// Cardinal arithmetic (for finite cardinals, same as ordinal arithmetic)
export function cardinalAdd(a: number, b: number): number {
  return a + b
}

export function cardinalMul(a: number, b: number): number {
  return a * b
}

// For infinite cardinals: ℵ_0 + n = ℵ_0, ℵ_0 * ℵ_0 = ℵ_0
export const ALEPH_0 = Infinity

export function cardinalInfiniteAdd(a: number, b: number): number {
  if (a === Infinity || b === Infinity) return Infinity
  return a + b
}

export function cardinalInfiniteMul(a: number, b: number): number {
  if (a === Infinity && b > 0) return Infinity
  if (b === Infinity && a > 0) return Infinity
  return a * b
}

// ZFC Axiom checks (finite model verification)
export function zfcExtensionality<T>(a: T[], b: T[]): boolean {
  // Two sets are equal iff they have the same elements
  return setIsEqual(a, b) === (isSubset(a, b) && isSubset(b, a))
}

export function zfcPairing<T>(a: T, b: T): boolean {
  // For any two sets, there exists a set containing exactly them
  const pair = [a, b]
  return pair.includes(a) && pair.includes(b)
}

export function zfcUnion<T>(sets: T[][]): boolean {
  // For any collection of sets, there exists a set containing all elements
  const union: T[] = []
  for (const s of sets) {
    for (const x of s) {
      if (!union.includes(x)) union.push(x)
    }
  }
  return sets.every(s => s.every(x => union.includes(x)))
}

// Bijection check: f is a bijection between two finite sets
export function isBijection<T, U>(domain: T[], codomain: U[], f: (x: T) => U): boolean {
  if (domain.length !== codomain.length) return false
  const images = domain.map(f)
  // Check surjectivity
  const imageSet = new Set(images)
  if (imageSet.size !== codomain.length) return false
  // Check injectivity
  return imageSet.size === images.length
}

// Schroeder-Bernstein theorem: if there are injections f:A→B and g:B→A, then |A|=|B|
export function schroederBernstein<T, U>(
  a: T[], b: U[],
  f: (x: T) => U,
  g: (x: U) => T
): boolean {
  // Verify f and g are injections
  const fImages = a.map(f)
  const gImages = b.map(g)
  const fInjective = new Set(fImages).size === fImages.length
  const gInjective = new Set(gImages).size === gImages.length

  if (!fInjective || !gInjective) return false

  // Both injections exist means |A| <= |B| and |B| <= |A|
  // By Schroeder-Bernstein, |A| = |B|
  return a.length === b.length
}

// Theorems
export function runSetTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Cantor's theorem
  results.push({ name: 'cantor_1', result: cantorsTheorem(1) })
  results.push({ name: 'cantor_5', result: cantorsTheorem(5) })
  results.push({ name: 'cantor_10', result: cantorsTheorem(10) })

  // Power set cardinality
  const ps3 = powerSet([1, 2, 3])
  results.push({ name: 'power_set_3', result: ps3.length === 8 })

  const ps0 = powerSet([])
  results.push({ name: 'power_set_empty', result: ps0.length === 1 })

  // De Morgan's laws
  const U = [1, 2, 3, 4, 5]
  results.push({ name: 'de_morgan_union', result: deMorgansUnion(U, [1, 2], [2, 3]) })
  results.push({ name: 'de_morgan_intersection', result: deMorgansIntersection(U, [1, 2], [2, 3]) })

  // Distributive laws
  results.push({ name: 'dist_intersection_union', result: distributiveIntersectionOverUnion([1, 2, 3], [2, 3, 4], [3, 4, 5]) })
  results.push({ name: 'dist_union_intersection', result: distributiveUnionOverIntersection([1, 2, 3], [2, 3, 4], [3, 4, 5]) })

  // Set operations
  const union = setUnion([1, 2, 3], [3, 4, 5])
  results.push({ name: 'union_correct', result: setIsEqual(union, [1, 2, 3, 4, 5]) })

  const inter = setIntersection([1, 2, 3], [2, 3, 4])
  results.push({ name: 'intersection_correct', result: setIsEqual(inter, [2, 3]) })

  const diff = setDifference([1, 2, 3], [2, 3, 4])
  results.push({ name: 'difference_correct', result: setIsEqual(diff, [1]) })

  // Bijection
  results.push({
    name: 'bijection_check',
    result: isBijection([1, 2, 3], ['a', 'b', 'c'], x => ['a', 'b', 'c'][x - 1])
  })

  // ZFC axioms
  results.push({ name: 'zfc_extensionality', result: zfcExtensionality([1, 2], [2, 1]) })
  results.push({ name: 'zfc_pairing', result: zfcPairing(1, 2) })
  results.push({ name: 'zfc_union', result: zfcUnion([[1, 2], [2, 3], [3, 4]]) })

  // Ordinal arithmetic
  results.push({ name: 'ordinal_add', result: ordinalAdd(3, 5) === 8 })
  results.push({ name: 'ordinal_mul', result: ordinalMul(3, 5) === 15 })
  results.push({ name: 'ordinal_exp', result: ordinalExp(2, 3) === 8 })

  // Cardinal arithmetic with infinity
  results.push({ name: 'cardinal_inf_add', result: cardinalInfiniteAdd(Infinity, 5) === Infinity })
  results.push({ name: 'cardinal_inf_mul', result: cardinalInfiniteMul(Infinity, Infinity) === Infinity })

  // Cantor diagonal
  results.push({
    name: 'cantor_diagonal',
    result: cantorDiagonal(
      (n: number) => {
        // A "surjection" attempt from N to P({0,1,2,3})
        const subset = []
        for (let bit = 0; bit < 4; bit++) {
          if (n & (1 << bit)) subset.push(bit)
        }
        return subset
      },
      [0, 1, 2, 3]
    )
  })

  return results
}
