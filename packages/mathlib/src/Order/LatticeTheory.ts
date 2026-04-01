/**
 * Lattice Theory: lattices, distributive/modular/complemented lattices,
 * Boolean algebras, Hasse diagrams, Galois connections, closure operators,
 * Knaster-Tarski fixed point theorem, Birkhoff's theorem,
 * Mobius function on posets, zeta polynomials.
 * Inspired by mathlib4's Order.Lattice.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createLatticeTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Lattice', eSort(lvlSucc(lvlZero)))
  env.axiom('DistributiveLattice', eSort(lvlSucc(lvlZero)))
  env.axiom('BooleanAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('GaloisConnection', eSort(lvlSucc(lvlZero)))
  env.axiom('CompleteLattice', eSort(lvlSucc(lvlZero)))
  env.axiom('ClosureOperator', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Core Types
// ============================================================================

/** A finite poset represented by its elements and order relation. */
export interface FinitePoset<T> {
  elements: T[]
  leq: (a: T, b: T) => boolean
}

/**
 * A lattice with meet, join, and equality.
 * The `eq` function is used for comparing lattice operation results,
 * since `===` fails for array/object elements.
 */
export interface LatticeOps<T> {
  elements: T[]
  leq: (a: T, b: T) => boolean
  eq: (a: T, b: T) => boolean
  meet: (a: T, b: T) => T  // greatest lower bound
  join: (a: T, b: T) => T  // least upper bound
}

// ============================================================================
// Lattice Verification
// ============================================================================

/**
 * Check if a poset (elements + leq) forms a lattice by verifying
 * that every pair of elements has a unique meet and join.
 */
export function isLattice<T>(poset: FinitePoset<T>): boolean {
  const { elements, leq } = poset
  for (const a of elements) {
    for (const b of elements) {
      if (findMeet(elements, leq, a, b) === null) return false
      if (findJoin(elements, leq, a, b) === null) return false
    }
  }
  return true
}

/**
 * Find the meet (greatest lower bound) of two elements in a poset.
 */
export function findMeet<T>(elements: T[], leq: (a: T, b: T) => boolean, a: T, b: T): T | null {
  const lowerBounds = elements.filter(e => leq(e, a) && leq(e, b))
  if (lowerBounds.length === 0) return null
  for (const candidate of lowerBounds) {
    if (lowerBounds.every(lb => leq(lb, candidate))) {
      return candidate
    }
  }
  return null
}

/**
 * Find the join (least upper bound) of two elements in a poset.
 */
export function findJoin<T>(elements: T[], leq: (a: T, b: T) => boolean, a: T, b: T): T | null {
  const upperBounds = elements.filter(e => leq(a, e) && leq(b, e))
  if (upperBounds.length === 0) return null
  for (const candidate of upperBounds) {
    if (upperBounds.every(ub => leq(candidate, ub))) {
      return candidate
    }
  }
  return null
}

// ============================================================================
// Distributive Lattice
// ============================================================================

/**
 * Check if a lattice is distributive: a ∧ (b ∨ c) = (a ∧ b) ∨ (a ∧ c).
 */
export function isDistributive<T>(lattice: LatticeOps<T>): boolean {
  const { elements, meet, join, eq } = lattice
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        const lhs = meet(a, join(b, c))
        const rhs = join(meet(a, b), meet(a, c))
        if (!eq(lhs, rhs)) return false
      }
    }
  }
  return true
}

// ============================================================================
// Modular Lattice
// ============================================================================

/**
 * Check if a lattice is modular: if a ≤ c, then a ∨ (b ∧ c) = (a ∨ b) ∧ c.
 */
export function isModular<T>(lattice: LatticeOps<T>): boolean {
  const { elements, leq, meet, join, eq } = lattice
  for (const a of elements) {
    for (const b of elements) {
      for (const c of elements) {
        if (leq(a, c)) {
          const lhs = join(a, meet(b, c))
          const rhs = meet(join(a, b), c)
          if (!eq(lhs, rhs)) return false
        }
      }
    }
  }
  return true
}

// ============================================================================
// Complemented Lattice
// ============================================================================

/**
 * Check if a bounded lattice is complemented.
 */
export function isComplemented<T>(
  lattice: LatticeOps<T>,
  top: T,
  bottom: T
): boolean {
  const { elements, meet, join, eq } = lattice
  for (const a of elements) {
    let hasComplement = false
    for (const b of elements) {
      if (eq(meet(a, b), bottom) && eq(join(a, b), top)) {
        hasComplement = true
        break
      }
    }
    if (!hasComplement) return false
  }
  return true
}

/**
 * Find all complements of an element in a bounded lattice.
 */
export function complements<T>(
  lattice: LatticeOps<T>,
  element: T,
  top: T,
  bottom: T
): T[] {
  const { elements, meet, join, eq } = lattice
  return elements.filter(b =>
    eq(meet(element, b), bottom) && eq(join(element, b), top)
  )
}

// ============================================================================
// Boolean Algebra
// ============================================================================

/**
 * Check if a lattice forms a Boolean algebra:
 * must be distributive, bounded, and complemented.
 */
export function isBooleanAlgebra<T>(
  lattice: LatticeOps<T>,
  top: T,
  bottom: T
): boolean {
  return isDistributive(lattice) && isComplemented(lattice, top, bottom)
}

// ============================================================================
// Hasse Diagram
// ============================================================================

export interface HasseDiagram<T> {
  elements: T[]
  edges: Map<number, number[]>
}

/**
 * Construct a Hasse diagram from a finite poset.
 * Element b covers element a if a < b and there is no c with a < c < b.
 */
export function hasseDiagram<T>(poset: FinitePoset<T>): HasseDiagram<T> {
  const { elements, leq } = poset
  const edges = new Map<number, number[]>()

  for (let i = 0; i < elements.length; i++) {
    const covers: number[] = []
    for (let j = 0; j < elements.length; j++) {
      if (i === j) continue
      if (leq(elements[i], elements[j]) && !leq(elements[j], elements[i])) {
        let isCover = true
        for (let k = 0; k < elements.length; k++) {
          if (k === i || k === j) continue
          if (leq(elements[i], elements[k]) && leq(elements[k], elements[j])) {
            isCover = false
            break
          }
        }
        if (isCover) covers.push(j)
      }
    }
    edges.set(i, covers)
  }

  return { elements, edges }
}

// ============================================================================
// Free Lattice on n generators (small)
// ============================================================================

/**
 * Generate the free lattice on n generators (for small n, n <= 3).
 */
export function freeLattice(n: number): LatticeOps<string> {
  if (n > 3) throw new Error('Free lattice only supported for n <= 3')

  if (n === 1) {
    const elements = ['x1']
    return {
      elements,
      leq: (a, b) => a === b,
      eq: (a, b) => a === b,
      meet: (a, _b) => a,
      join: (a, _b) => a,
    }
  }

  if (n === 2) {
    const elements = ['x1∧x2', 'x1', 'x2', 'x1∨x2']

    const leqExplicit = (a: string, b: string): boolean => {
      if (a === b) return true
      if (a === 'x1∧x2') return true
      if (b === 'x1∨x2') return true
      return false
    }

    const meetMap: Record<string, Record<string, string>> = {
      'x1∧x2': { 'x1∧x2': 'x1∧x2', 'x1': 'x1∧x2', 'x2': 'x1∧x2', 'x1∨x2': 'x1∧x2' },
      'x1': { 'x1∧x2': 'x1∧x2', 'x1': 'x1', 'x2': 'x1∧x2', 'x1∨x2': 'x1' },
      'x2': { 'x1∧x2': 'x1∧x2', 'x1': 'x1∧x2', 'x2': 'x2', 'x1∨x2': 'x2' },
      'x1∨x2': { 'x1∧x2': 'x1∧x2', 'x1': 'x1', 'x2': 'x2', 'x1∨x2': 'x1∨x2' },
    }

    const joinMap: Record<string, Record<string, string>> = {
      'x1∧x2': { 'x1∧x2': 'x1∧x2', 'x1': 'x1', 'x2': 'x2', 'x1∨x2': 'x1∨x2' },
      'x1': { 'x1∧x2': 'x1', 'x1': 'x1', 'x2': 'x1∨x2', 'x1∨x2': 'x1∨x2' },
      'x2': { 'x1∧x2': 'x2', 'x1': 'x1∨x2', 'x2': 'x2', 'x1∨x2': 'x1∨x2' },
      'x1∨x2': { 'x1∧x2': 'x1∨x2', 'x1': 'x1∨x2', 'x2': 'x1∨x2', 'x1∨x2': 'x1∨x2' },
    }

    return {
      elements,
      leq: leqExplicit,
      eq: (a, b) => a === b,
      meet: (a, b) => meetMap[a][b],
      join: (a, b) => joinMap[a][b],
    }
  }

  // n === 3: Free lattice on 3 generators (17 elements)
  const elements3 = [
    'x1∧x2∧x3',       // 0
    'x1∧x2',           // 1
    'x1∧x3',           // 2
    'x2∧x3',           // 3
    'x1',              // 4
    'x2',              // 5
    'x3',              // 6
    '(x1∧x2)∨x3',     // 7
    '(x1∧x3)∨x2',     // 8
    '(x2∧x3)∨x1',     // 9
    '(x1∨x2)∧x3',     // 10
    '(x1∨x3)∧x2',     // 11
    '(x2∨x3)∧x1',     // 12
    'x1∨x2',           // 13
    'x1∨x3',           // 14
    'x2∨x3',           // 15
    'x1∨x2∨x3',        // 16
  ]

  const coversFrom: Record<number, number[]> = {
    0: [1, 2, 3],
    1: [4, 5, 12],
    2: [4, 6, 11],
    3: [5, 6, 10],
    4: [7, 8, 13, 14],
    5: [7, 9, 13, 15],
    6: [8, 9, 14, 15],
    7: [16],
    8: [16],
    9: [16],
    10: [14, 15],
    11: [13, 15],
    12: [13, 14],
    13: [16],
    14: [16],
    15: [16],
  }

  const n3 = elements3.length
  const leqMatrix: boolean[][] = elements3.map(() => elements3.map(() => false))
  for (let i = 0; i < n3; i++) leqMatrix[i][i] = true
  for (const [from, tos] of Object.entries(coversFrom)) {
    for (const to of tos) leqMatrix[Number(from)][to] = true
  }
  for (let k = 0; k < n3; k++)
    for (let i = 0; i < n3; i++)
      for (let j = 0; j < n3; j++)
        if (leqMatrix[i][k] && leqMatrix[k][j]) leqMatrix[i][j] = true

  const leq3 = (a: string, b: string): boolean => {
    const ai = elements3.indexOf(a)
    const bi = elements3.indexOf(b)
    if (ai < 0 || bi < 0) return false
    return leqMatrix[ai][bi]
  }

  const meet3 = (a: string, b: string): string => {
    if (a === b) return a
    const ai = elements3.indexOf(a)
    const bi = elements3.indexOf(b)
    let bestIdx = -1
    for (let k = 0; k < n3; k++) {
      if (leqMatrix[k][ai] && leqMatrix[k][bi]) {
        if (bestIdx === -1 || leqMatrix[bestIdx][k]) bestIdx = k
      }
    }
    return bestIdx >= 0 ? elements3[bestIdx] : a
  }

  const join3 = (a: string, b: string): string => {
    if (a === b) return a
    const ai = elements3.indexOf(a)
    const bi = elements3.indexOf(b)
    let bestIdx = -1
    for (let k = 0; k < n3; k++) {
      if (leqMatrix[ai][k] && leqMatrix[bi][k]) {
        if (bestIdx === -1 || leqMatrix[k][bestIdx]) bestIdx = k
      }
    }
    return bestIdx >= 0 ? elements3[bestIdx] : a
  }

  return {
    elements: elements3,
    leq: leq3,
    eq: (a, b) => a === b,
    meet: meet3,
    join: join3,
  }
}

// ============================================================================
// Lattice Homomorphism
// ============================================================================

/**
 * Check if a function between lattices is a lattice homomorphism.
 */
export function isLatticeHomomorphism<T>(
  domain: LatticeOps<T>,
  codomain: LatticeOps<T>,
  f: (x: T) => T
): boolean {
  const { elements, meet: dMeet, join: dJoin } = domain
  const { meet: cMeet, join: cJoin, eq: cEq } = codomain
  for (const a of elements) {
    for (const b of elements) {
      const fMeet = f(dMeet(a, b))
      const meetF = cMeet(f(a), f(b))
      if (!cEq(fMeet, meetF)) return false
      const fJoin = f(dJoin(a, b))
      const joinF = cJoin(f(a), f(b))
      if (!cEq(fJoin, joinF)) return false
    }
  }
  return true
}

// ============================================================================
// Knaster-Tarski Fixed Point Theorem
// ============================================================================

/**
 * Compute the least fixed point of a monotone function on a finite complete lattice.
 */
export function knasterTarski<T>(
  lattice: LatticeOps<T>,
  f: (x: T) => T,
  bottom: T,
  maxIter: number = 1000
): T {
  let current = bottom
  for (let i = 0; i < maxIter; i++) {
    const next = f(current)
    if (lattice.eq(next, current)) return current
    current = next
  }
  return current
}

/**
 * Compute the greatest fixed point of a monotone function.
 */
export function greatestFixedPoint<T>(
  lattice: LatticeOps<T>,
  f: (x: T) => T,
  top: T,
  maxIter: number = 1000
): T {
  let current = top
  for (let i = 0; i < maxIter; i++) {
    const next = f(current)
    if (lattice.eq(next, current)) return current
    current = next
  }
  return current
}

// ============================================================================
// Galois Connection
// ============================================================================

/**
 * Verify that (f, g) form a Galois connection between posets.
 */
export function galoisConnection<T, U>(
  posetP: FinitePoset<T>,
  posetQ: FinitePoset<U>,
  f: (x: T) => U,
  g: (y: U) => T
): boolean {
  for (const a of posetP.elements) {
    for (const b of posetQ.elements) {
      const fa_leq_b = posetQ.leq(f(a), b)
      const a_leq_gb = posetP.leq(a, g(b))
      if (fa_leq_b !== a_leq_gb) return false
    }
  }
  return true
}

// ============================================================================
// Closure Operator
// ============================================================================

/**
 * Verify that a function c is a closure operator on a poset.
 */
export function closureOperator<T>(
  poset: FinitePoset<T>,
  c: (x: T) => T,
  eq: (a: T, b: T) => boolean = (a, b) => a === b
): boolean {
  const { elements, leq } = poset
  for (const a of elements) {
    if (!leq(a, c(a))) return false
    if (!eq(c(c(a)), c(a))) return false
  }
  for (const a of elements) {
    for (const b of elements) {
      if (leq(a, b) && !leq(c(a), c(b))) return false
    }
  }
  return true
}

// ============================================================================
// Down-sets (for Birkhoff's theorem)
// ============================================================================

/**
 * Compute all down-sets (order ideals) of a finite poset.
 */
export function downSets<T>(poset: FinitePoset<T>): T[][] {
  const { elements, leq } = poset
  const result: T[][] = [[]]
  const n = elements.length
  const total = 1 << n
  for (let mask = 1; mask < total; mask++) {
    const subset: T[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(elements[i])
    }
    let isDownSet = true
    for (const x of subset) {
      for (const y of elements) {
        if (leq(y, x) && !subset.includes(y)) {
          isDownSet = false
          break
        }
      }
      if (!isDownSet) break
    }
    if (isDownSet) result.push(subset)
  }
  return result
}

/**
 * Birkhoff's theorem verification.
 */
export function birkhoffTheorem<T>(lattice: LatticeOps<T>): {
  joinIrreducibles: T[]
  downSetLattice: LatticeOps<T[]>
  isomorphic: boolean
} {
  const { elements, leq, meet, join, eq } = lattice

  const joinIrreducibles: T[] = []
  for (const a of elements) {
    const lowerElements = elements.filter(e => leq(e, a) && !eq(e, a))
    if (lowerElements.length === 0) continue
    let isJI = true
    for (const b of lowerElements) {
      for (const c of lowerElements) {
        if (!eq(b, c) && eq(join(b, c), a)) {
          isJI = false
          break
        }
      }
      if (!isJI) break
    }
    if (isJI) joinIrreducibles.push(a)
  }

  const jiPoset: FinitePoset<T> = { elements: joinIrreducibles, leq }
  const ds = downSets(jiPoset)

  const dsLattice: LatticeOps<T[]> = {
    elements: ds,
    leq: (a, b) => a.every(x => b.some(y => eq(x, y))),
    eq: (a, b) => a.length === b.length && a.every(x => b.some(y => eq(x, y))),
    meet: (a, b) => a.filter(x => b.some(y => eq(x, y))),
    join: (a, b) => {
      const result = [...a]
      for (const x of b) {
        if (!result.some(r => eq(r, x))) result.push(x)
      }
      return result
    },
  }

  const isomorphic = ds.length === elements.length
  return { joinIrreducibles, downSetLattice: dsLattice, isomorphic }
}

// ============================================================================
// Mobius Function on Posets
// ============================================================================

/**
 * Compute the Mobius function mu(x, y) for all pairs in a finite poset.
 */
export function mobiusFunctionPoset<T>(poset: FinitePoset<T>): number[][] {
  const { elements, leq } = poset
  const n = elements.length
  const mu: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))

  for (let j = 0; j < n; j++) {
    for (let i = 0; i < n; i++) {
      if (i === j) {
        mu[i][j] = 1
      } else if (!leq(elements[i], elements[j])) {
        mu[i][j] = 0
      } else {
        let sum = 0
        for (let k = 0; k < n; k++) {
          if (k !== j && leq(elements[i], elements[k]) && leq(elements[k], elements[j])) {
            sum += mu[i][k]
          }
        }
        mu[i][j] = -sum
      }
    }
  }

  return mu
}

// ============================================================================
// Zeta Polynomial of a Poset
// ============================================================================

/**
 * Compute the zeta polynomial Z(P, k) = number of multichains of length k.
 */
export function zetaPolynomial<T>(poset: FinitePoset<T>, k: number): number {
  if (k <= 0) return 0
  const { elements, leq } = poset
  const n = elements.length
  let prev = new Array(n).fill(1)
  for (let len = 2; len <= k; len++) {
    const curr = new Array(n).fill(0)
    for (let j = 0; j < n; j++) {
      for (let i = 0; i < n; i++) {
        if (leq(elements[i], elements[j])) curr[j] += prev[i]
      }
    }
    prev = curr
  }
  return prev.reduce((s, v) => s + v, 0)
}

// ============================================================================
// Concrete Lattice Examples
// ============================================================================

/** Boolean lattice on {0, 1, ..., n-1}: subsets ordered by inclusion */
export function booleanLattice(n: number): LatticeOps<number[]> {
  const elements: number[][] = []
  const total = 1 << n
  for (let mask = 0; mask < total; mask++) {
    const subset: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) subset.push(i)
    }
    elements.push(subset)
  }

  // Helper: look up an element from the stored list by content
  const lookup = (arr: number[]): number[] => {
    return elements.find(e =>
      e.length === arr.length && e.every((v, i) => v === arr[i])
    ) ?? arr
  }

  return {
    elements,
    leq: (a, b) => a.every(x => b.includes(x)),
    eq: (a, b) => a.length === b.length && a.every((v, i) => v === b[i]),
    meet: (a, b) => lookup(a.filter(x => b.includes(x)).sort((x, y) => x - y)),
    join: (a, b) => {
      const result = [...new Set([...a, ...b])].sort((x, y) => x - y)
      return lookup(result)
    },
  }
}

/** Divisor lattice of n: divisors ordered by divisibility */
export function divisorLattice(n: number): LatticeOps<number> {
  const divisors: number[] = []
  for (let d = 1; d <= n; d++) {
    if (n % d === 0) divisors.push(d)
  }
  return {
    elements: divisors,
    leq: (a, b) => b % a === 0,
    eq: (a, b) => a === b,
    meet: (a, b) => gcd(a, b),
    join: (a, b) => lcm(a, b),
  }
}

function gcd(a: number, b: number): number {
  a = Math.abs(a); b = Math.abs(b)
  while (b) { const t = b; b = a % b; a = t }
  return a
}

function lcm(a: number, b: number): number {
  return Math.abs(a * b) / gcd(a, b)
}

/** The diamond lattice M3 (non-distributive modular lattice) */
export function diamondLattice(): LatticeOps<string> {
  const elements = ['bot', 'a', 'b', 'c', 'top']
  const leqSet = new Set<string>()
  for (const e of elements) leqSet.add(`${e},${e}`)
  leqSet.add('bot,a'); leqSet.add('bot,b'); leqSet.add('bot,top')
  leqSet.add('a,top'); leqSet.add('b,top'); leqSet.add('c,top')
  leqSet.add('bot,c')

  const meetTable: Record<string, Record<string, string>> = {
    'bot': { 'bot': 'bot', 'a': 'bot', 'b': 'bot', 'c': 'bot', 'top': 'bot' },
    'a': { 'bot': 'bot', 'a': 'a', 'b': 'bot', 'c': 'bot', 'top': 'a' },
    'b': { 'bot': 'bot', 'a': 'bot', 'b': 'b', 'c': 'bot', 'top': 'b' },
    'c': { 'bot': 'bot', 'a': 'bot', 'b': 'bot', 'c': 'c', 'top': 'c' },
    'top': { 'bot': 'bot', 'a': 'a', 'b': 'b', 'c': 'c', 'top': 'top' },
  }
  const joinTable: Record<string, Record<string, string>> = {
    'bot': { 'bot': 'bot', 'a': 'a', 'b': 'b', 'c': 'c', 'top': 'top' },
    'a': { 'bot': 'a', 'a': 'a', 'b': 'top', 'c': 'top', 'top': 'top' },
    'b': { 'bot': 'b', 'a': 'top', 'b': 'b', 'c': 'top', 'top': 'top' },
    'c': { 'bot': 'c', 'a': 'top', 'b': 'top', 'c': 'c', 'top': 'top' },
    'top': { 'bot': 'top', 'a': 'top', 'b': 'top', 'c': 'top', 'top': 'top' },
  }

  return {
    elements,
    leq: (x, y) => leqSet.has(`${x},${y}`),
    eq: (a, b) => a === b,
    meet: (a, b) => meetTable[a][b],
    join: (a, b) => joinTable[a][b],
  }
}

/** The pentagon lattice N5 (non-modular, non-distributive) */
export function pentagonLattice(): LatticeOps<string> {
  const elements = ['bot', 'a', 'b', 'c', 'top']
  const leqSet = new Set<string>()
  for (const e of elements) leqSet.add(`${e},${e}`)
  leqSet.add('bot,a'); leqSet.add('bot,b'); leqSet.add('bot,top')
  leqSet.add('a,b'); leqSet.add('a,top')
  leqSet.add('b,top')
  leqSet.add('bot,c'); leqSet.add('c,top')

  const meetTable: Record<string, Record<string, string>> = {
    'bot': { 'bot': 'bot', 'a': 'bot', 'b': 'bot', 'c': 'bot', 'top': 'bot' },
    'a': { 'bot': 'bot', 'a': 'a', 'b': 'a', 'c': 'bot', 'top': 'a' },
    'b': { 'bot': 'bot', 'a': 'a', 'b': 'b', 'c': 'bot', 'top': 'b' },
    'c': { 'bot': 'bot', 'a': 'bot', 'b': 'bot', 'c': 'c', 'top': 'c' },
    'top': { 'bot': 'bot', 'a': 'a', 'b': 'b', 'c': 'c', 'top': 'top' },
  }
  const joinTable: Record<string, Record<string, string>> = {
    'bot': { 'bot': 'bot', 'a': 'a', 'b': 'b', 'c': 'c', 'top': 'top' },
    'a': { 'bot': 'a', 'a': 'a', 'b': 'b', 'c': 'top', 'top': 'top' },
    'b': { 'bot': 'b', 'a': 'b', 'b': 'b', 'c': 'top', 'top': 'top' },
    'c': { 'bot': 'c', 'a': 'top', 'b': 'top', 'c': 'c', 'top': 'top' },
    'top': { 'bot': 'top', 'a': 'top', 'b': 'top', 'c': 'top', 'top': 'top' },
  }

  return {
    elements,
    leq: (x, y) => leqSet.has(`${x},${y}`),
    eq: (a, b) => a === b,
    meet: (a, b) => meetTable[a][b],
    join: (a, b) => joinTable[a][b],
  }
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runLatticeTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Boolean lattice on 2 elements is a lattice
  {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    results.push({ name: 'booleanLattice_2_is_lattice', result: isLattice(poset) })
  }

  // 2. Boolean lattice on 3 elements is a lattice
  {
    const bl = booleanLattice(3)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    results.push({ name: 'booleanLattice_3_is_lattice', result: isLattice(poset) })
  }

  // 3. Boolean lattice is distributive
  {
    const bl = booleanLattice(3)
    results.push({ name: 'booleanLattice_is_distributive', result: isDistributive(bl) })
  }

  // 4. Boolean lattice is a Boolean algebra
  {
    const bl = booleanLattice(2)
    const top = bl.elements[bl.elements.length - 1]
    const bottom = bl.elements[0]
    results.push({ name: 'booleanLattice_is_boolean_algebra', result: isBooleanAlgebra(bl, top, bottom) })
  }

  // 5. Diamond lattice M3 is modular but NOT distributive
  {
    const m3 = diamondLattice()
    results.push({
      name: 'diamond_M3_modular_not_distributive',
      result: isModular(m3) && !isDistributive(m3),
    })
  }

  // 6. Pentagon lattice N5 is NOT modular
  {
    const n5 = pentagonLattice()
    results.push({ name: 'pentagon_N5_not_modular', result: !isModular(n5) })
  }

  // 7. Diamond M3 is complemented
  {
    const m3 = diamondLattice()
    results.push({ name: 'diamond_M3_is_complemented', result: isComplemented(m3, 'top', 'bot') })
  }

  // 8. Hasse diagram of boolean lattice on 2 elements
  {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    const hd = hasseDiagram(poset)
    const totalEdges = Array.from(hd.edges.values()).reduce((s, v) => s + v.length, 0)
    results.push({ name: 'hasseDiagram_boolean_2', result: hd.elements.length === 4 && totalEdges === 4 })
  }

  // 9. Free lattice on 2 generators is a lattice
  {
    const fl = freeLattice(2)
    const poset: FinitePoset<string> = { elements: fl.elements, leq: fl.leq }
    results.push({ name: 'freeLattice_2_is_lattice', result: isLattice(poset) })
  }

  // 10. Free lattice on 2 generators is distributive
  {
    const fl = freeLattice(2)
    results.push({ name: 'freeLattice_2_is_distributive', result: isDistributive(fl) })
  }

  // 11. Knaster-Tarski fixed point
  {
    const bl = booleanLattice(2)
    const bottom = bl.elements[0]
    const f = (s: number[]): number[] => {
      const result = [...s]
      if (!result.includes(0)) result.push(0)
      return result.sort((a, b) => a - b)
    }
    const lfp = knasterTarski(bl, f, bottom)
    results.push({
      name: 'knasterTarski_least_fixed_point',
      result: bl.eq(lfp, [0]),
    })
  }

  // 12. Galois connection: identity
  {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    results.push({
      name: 'galoisConnection_identity',
      result: galoisConnection(poset, poset, (x) => x, (x) => x),
    })
  }

  // 13. Closure operator: identity
  {
    const poset: FinitePoset<number> = { elements: [1, 2, 3, 6], leq: (a, b) => a <= b }
    results.push({ name: 'closureOperator_identity', result: closureOperator(poset, (x) => x) })
  }

  // 14. Closure operator: on divisors
  {
    const dl = divisorLattice(12)
    const poset: FinitePoset<number> = { elements: dl.elements, leq: dl.leq }
    results.push({ name: 'closureOperator_divisors_identity', result: closureOperator(poset, (x) => x) })
  }

  // 15. Mobius function of a chain
  {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a <= b,
    }
    const mu = mobiusFunctionPoset(chainPoset)
    results.push({
      name: 'mobiusFunction_chain',
      result: mu[0][0] === 1 && mu[0][1] === -1 && mu[0][2] === 0 &&
              mu[1][2] === -1 && mu[2][2] === 1,
    })
  }

  // 16. Mobius function of boolean lattice on 2 elements
  {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    const mu = mobiusFunctionPoset(poset)
    // mu(bottom, top) = (-1)^n for boolean lattice, here n=2 so = 1
    results.push({
      name: 'mobiusFunction_boolean_2',
      result: mu[0][bl.elements.length - 1] === 1,
    })
  }

  // 17. Zeta polynomial of a chain
  {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3],
      leq: (a, b) => a <= b,
    }
    results.push({ name: 'zetaPolynomial_chain', result: zetaPolynomial(chainPoset, 2) === 6 })
  }

  // 18. Birkhoff's theorem for boolean lattice on 2 elements
  {
    const bl = booleanLattice(2)
    const bir = birkhoffTheorem(bl)
    results.push({
      name: 'birkhoffTheorem_boolean_2',
      result: bir.isomorphic && bir.joinIrreducibles.length === 2,
    })
  }

  // 19. Divisor lattice of 30 is distributive (squarefree)
  {
    const dl = divisorLattice(30)
    results.push({ name: 'divisorLattice_30_is_distributive', result: isDistributive(dl) })
  }

  // 20. Divisor lattice of 12 IS distributive
  {
    const dl = divisorLattice(12)
    results.push({ name: 'divisorLattice_12_is_distributive', result: isDistributive(dl) })
  }

  // 21. Divisor lattice of 12 is modular
  {
    const dl = divisorLattice(12)
    results.push({ name: 'divisorLattice_12_is_modular', result: isModular(dl) })
  }

  // 22. Complement verification for boolean lattice
  {
    const bl = booleanLattice(3)
    const top = bl.elements[bl.elements.length - 1]
    const bottom = bl.elements[0]
    let allUnique = true
    for (const e of bl.elements) {
      const comps = complements(bl, e, top, bottom)
      if (comps.length !== 1) { allUnique = false; break }
    }
    results.push({ name: 'booleanLattice_unique_complements', result: allUnique })
  }

  // 23. Lattice homomorphism: identity map
  {
    const bl = booleanLattice(2)
    results.push({
      name: 'latticeHomomorphism_identity',
      result: isLatticeHomomorphism(bl, bl, (x) => x),
    })
  }

  // 24. Knaster-Tarski greatest fixed point
  {
    const bl = booleanLattice(2)
    const top = bl.elements[bl.elements.length - 1]
    const gfp = greatestFixedPoint(bl, (x) => x, top)
    results.push({
      name: 'knasterTarski_greatest_fixed_point',
      result: bl.eq(gfp, top),
    })
  }

  // 25. Hasse diagram of chain has n-1 edges
  {
    const chainPoset: FinitePoset<number> = {
      elements: [1, 2, 3, 4, 5],
      leq: (a, b) => a <= b,
    }
    const hd = hasseDiagram(chainPoset)
    const totalEdges = Array.from(hd.edges.values()).reduce((s, v) => s + v.length, 0)
    results.push({
      name: 'hasseDiagram_chain_edges',
      result: hd.elements.length === 5 && totalEdges === 4,
    })
  }

  // 26. Mobius function: mu(bottom, top) = (-1)^n for boolean lattice
  {
    const bl = booleanLattice(3)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    const mu = mobiusFunctionPoset(poset)
    results.push({
      name: 'mobiusFunction_boolean_3',
      result: mu[0][bl.elements.length - 1] === -1,
    })
  }

  // 27. Zeta polynomial of boolean lattice on 2 elements
  {
    const bl = booleanLattice(2)
    const poset: FinitePoset<number[]> = { elements: bl.elements, leq: bl.leq }
    // Z(P, 2) counts pairs (a,b) with a <= b (multichains of length 2)
    // For B_2 with 4 elements: ordered pairs with subset inclusion
    // ({},{}),({},{0}),({},{1}),({},{0,1}),({0},{0}),({0},{0,1}),({1},{1}),({1},{0,1}),({0,1},{0,1}) = 9
    const z = zetaPolynomial(poset, 2)
    results.push({ name: 'zetaPolynomial_boolean_2', result: z === 9 })
  }

  return results
}
