/**
 * Measure Theory: sigma-algebras, measures, integration
 * Inspired by mathlib4's MeasureTheory.*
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

export function createMeasureEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MeasureSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('Measurable', eSort(lvlZero))
  return env
}

// Sigma-algebra
export interface SigmaAlgebra<T> {
  universe: Set<T>
  contains: (set: Set<T>) => boolean
  complement: (set: Set<T>) => Set<T>
  union: (a: Set<T>, b: Set<T>) => Set<T>
  intersection: (a: Set<T>, b: Set<T>) => Set<T>
}

// Discrete sigma-algebra
export function discreteSigmaAlgebra<T>(universe: Set<T>): SigmaAlgebra<T> {
  return {
    universe,
    contains: (_set: Set<T>) => true,
    complement: (set: Set<T>) => {
      const result = new Set<T>()
      for (const x of universe) {
        if (!set.has(x)) result.add(x)
      }
      return result
    },
    union: (a: Set<T>, b: Set<T>) => {
      const result = new Set<T>(a)
      for (const x of b) result.add(x)
      return result
    },
    intersection: (a: Set<T>, b: Set<T>) => {
      const result = new Set<T>()
      for (const x of a) {
        if (b.has(x)) result.add(x)
      }
      return result
    },
  }
}

// Measure
export interface Measure<T> {
  sa: SigmaAlgebra<T>
  measure: (set: Set<T>) => number
}

// Counting measure
export function countingMeasure<T>(sa: SigmaAlgebra<T>): Measure<T> {
  return { sa, measure: (set) => set.size }
}

// Dirac measure
export function diracMeasure<T>(point: T, sa: SigmaAlgebra<T>): Measure<T> {
  return { sa, measure: (set) => set.has(point) ? 1 : 0 }
}

// Uniform probability measure
export function uniformMeasure<T>(sa: SigmaAlgebra<T>): Measure<T> {
  const n = sa.universe.size
  return { sa, measure: (set) => set.size / n }
}

// Measure property theorems
export function measureNonNeg<T>(m: Measure<T>, set: Set<T>): boolean {
  return m.measure(set) >= 0
}

export function measureEmpty<T>(m: Measure<T>): boolean {
  return m.measure(new Set()) === 0
}

export function measureUnionDisjoint<T>(m: Measure<T>, a: Set<T>, b: Set<T>): boolean {
  // Check disjoint
  for (const x of a) {
    if (b.has(x)) return true // not disjoint, vacuous
  }
  const union = m.sa.union(a, b)
  return Math.abs(m.measure(union) - m.measure(a) - m.measure(b)) < 1e-10
}

export function measureSubset<T>(m: Measure<T>, a: Set<T>, b: Set<T>): boolean {
  for (const x of a) {
    if (!b.has(x)) return true // not subset, vacuous
  }
  return m.measure(a) <= m.measure(b) + 1e-10
}

// Sigma-algebra theorems
export function containsEmpty<T>(sa: SigmaAlgebra<T>): boolean {
  return sa.contains(new Set())
}

export function containsUniverse<T>(sa: SigmaAlgebra<T>): boolean {
  return sa.contains(sa.universe)
}

export function complementInvolution<T>(sa: SigmaAlgebra<T>, set: Set<T>): boolean {
  const comp = sa.complement(set)
  const compComp = sa.complement(comp)
  if (compComp.size !== set.size) return false
  for (const x of set) {
    if (!compComp.has(x)) return false
  }
  return true
}

export function demorganUnion<T>(sa: SigmaAlgebra<T>, a: Set<T>, b: Set<T>): boolean {
  const complement = sa.complement(sa.union(a, b))
  const intersectionOfComplements = sa.intersection(sa.complement(a), sa.complement(b))
  if (complement.size !== intersectionOfComplements.size) return false
  for (const x of complement) {
    if (!intersectionOfComplements.has(x)) return false
  }
  return true
}

export function demorganIntersection<T>(sa: SigmaAlgebra<T>, a: Set<T>, b: Set<T>): boolean {
  const complement = sa.complement(sa.intersection(a, b))
  const unionOfComplements = sa.union(sa.complement(a), sa.complement(b))
  if (complement.size !== unionOfComplements.size) return false
  for (const x of complement) {
    if (!unionOfComplements.has(x)) return false
  }
  return true
}

// Probability
export function probabilityAxioms<T>(m: Measure<T>): boolean {
  if (m.measure(m.sa.universe) < 0) return false
  if (Math.abs(m.measure(m.sa.universe) - 1) > 1e-10) return false
  if (m.measure(new Set()) !== 0) return false
  return true
}

export function bayesTheorem<T>(m: Measure<T>, a: Set<T>, b: Set<T>): boolean {
  const pB = m.measure(b)
  if (pB === 0) return true
  const intersection = m.sa.intersection(a, b)
  const pAB = m.measure(intersection)
  const pA = m.measure(a)
  if (pA === 0) return true
  const pBA = m.measure(intersection) / pA
  const pAGivenB = pAB / pB
  const bayes = pBA * pA / pB
  return Math.abs(pAGivenB - bayes) < 1e-10
}

export function inclusionExclusion<T>(m: Measure<T>, a: Set<T>, b: Set<T>): boolean {
  const union = m.sa.union(a, b)
  const intersection = m.sa.intersection(a, b)
  return Math.abs(m.measure(union) - m.measure(a) - m.measure(b) + m.measure(intersection)) < 1e-10
}

export function runMeasureTheorems(): { name: string; result: boolean }[] {
  const universe = new Set([1, 2, 3, 4, 5, 6])
  const sa = discreteSigmaAlgebra(universe)
  const uniform = uniformMeasure(sa)
  const counting = countingMeasure(sa)
  const dirac = diracMeasure(3, sa)
  const a = new Set([1, 2, 3])
  const b = new Set([3, 4, 5])

  return [
    { name: 'containsEmpty', result: containsEmpty(sa) },
    { name: 'containsUniverse', result: containsUniverse(sa) },
    { name: 'complementInvolution', result: complementInvolution(sa, a) },
    { name: 'demorganUnion', result: demorganUnion(sa, a, b) },
    { name: 'demorganIntersection', result: demorganIntersection(sa, a, b) },
    { name: 'measureNonNeg', result: measureNonNeg(uniform, a) },
    { name: 'measureEmpty', result: measureEmpty(uniform) },
    { name: 'measureUnionDisjoint', result: measureUnionDisjoint(uniform, new Set([1, 2]), new Set([5, 6])) },
    { name: 'measureSubset', result: measureSubset(uniform, new Set([1]), a) },
    { name: 'probabilityAxioms', result: probabilityAxioms(uniform) },
    { name: 'bayesTheorem', result: bayesTheorem(uniform, a, b) },
    { name: 'inclusionExclusion', result: inclusionExclusion(uniform, a, b) },
    { name: 'dirac_point', result: dirac.measure(new Set([3])) === 1 },
    { name: 'dirac_other', result: dirac.measure(new Set([1])) === 0 },
    { name: 'countingMeasure', result: counting.measure(a) === 3 },
  ]
}
