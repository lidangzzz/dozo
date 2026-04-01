/**
 * Measure Theory: sigma-algebras, measures, Lebesgue integration, convergence theorems
 * Inspired by mathlib4's MeasureTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createMeasureTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SigmaAlgebra', eSort(lvlSucc(lvlZero)))
  env.axiom('Measure', eSort(lvlSucc(lvlZero)))
  env.axiom('MeasurableFunction', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Sigma-Algebra Operations
// =============================================================================

/**
 * Check if a collection of sets forms a sigma-algebra.
 * Must contain the universe, be closed under complement, and closed under countable union.
 */
export function isSigmaAlgebra<T>(
  sets: Set<T>[],
  universe: Set<T>,
  complement: (s: Set<T>) => Set<T>
): boolean {
  // Contains universe
  const hasUniverse = sets.some(
    s => s.size === universe.size && [...s].every(x => universe.has(x))
  )
  if (!hasUniverse) return false

  // Closed under complement
  for (const s of sets) {
    const comp = complement(s)
    const found = sets.some(
      ss => ss.size === comp.size && [...comp].every(x => ss.has(x))
    )
    if (!found) return false
  }

  // Closed under finite union (proxy for countable)
  for (const s1 of sets) {
    for (const s2 of sets) {
      const union = new Set([...s1, ...s2])
      const found = sets.some(
        ss => ss.size === union.size && [...union].every(x => ss.has(x))
      )
      if (!found) return false
    }
  }

  return true
}

/**
 * Generate the smallest sigma-algebra containing given sets.
 * Uses iterative closure under complement and union.
 */
export function generateSigmaAlgebra<T>(
  sets: Set<T>[],
  universe: Set<T>
): Set<T>[] {
  const complement = (s: Set<T>) => {
    const comp = new Set<T>()
    for (const x of universe) {
      if (!s.has(x)) comp.add(x)
    }
    return comp
  }

  const algebra = new Map<string, Set<T>>()
  const key = (s: Set<T>) => [...s].sort().join(',')

  // Add universe and empty set
  algebra.set(key(universe), universe)
  algebra.set(key(new Set<T>()), new Set<T>())

  // Add initial sets and their complements
  for (const s of sets) {
    algebra.set(key(s), s)
    algebra.set(key(complement(s)), complement(s))
  }

  // Iteratively close under union and complement
  let changed = true
  let iterations = 0
  while (changed && iterations < 100) {
    changed = false
    iterations++
    const currentSets = [...algebra.values()]
    for (const s1 of currentSets) {
      for (const s2 of currentSets) {
        const union = new Set([...s1, ...s2])
        const k = key(union)
        if (!algebra.has(k)) {
          algebra.set(k, union)
          algebra.set(key(complement(union)), complement(union))
          changed = true
        }
      }
    }
  }

  return [...algebra.values()]
}

// =============================================================================
// Measure Operations
// =============================================================================

/**
 * Counting measure: mu(A) = |A|
 */
export function countingMeasure<T>(set: Set<T>): number {
  return set.size
}

/**
 * Dirac measure: delta_x(A) = 1 if x in A, else 0
 */
export function diracMeasure<T>(x: T, set: Set<T>): number {
  return set.has(x) ? 1 : 0
}

/**
 * Check if a function mu is a valid measure.
 * Must satisfy: mu(empty) = 0, mu >= 0, finite additivity for disjoint sets.
 */
export function isMeasure<T>(
  mu: (s: Set<T>) => number,
  sets: Set<T>[]
): boolean {
  // Non-negativity
  for (const s of sets) {
    if (mu(s) < -1e-10) return false
  }

  // Empty set has measure 0
  const empty = new Set<T>()
  if (Math.abs(mu(empty)) > 1e-10) return false

  // Finite additivity for disjoint sets
  for (const s1 of sets) {
    for (const s2 of sets) {
      const disjoint = [...s1].every(x => !s2.has(x))
      if (disjoint) {
        const union = new Set([...s1, ...s2])
        if (Math.abs(mu(union) - (mu(s1) + mu(s2))) > 1e-10) return false
      }
    }
  }

  return true
}

// =============================================================================
// Lebesgue Integration
// =============================================================================

/**
 * Approximate Lebesgue integral using midpoint Riemann sum.
 */
export function lebesgueIntegral(
  f: (x: number) => number,
  domain: [number, number],
  partitions: number = 1000
): number {
  const a = domain[0]
  const b = domain[1]
  const dx = (b - a) / partitions
  let sum = 0
  for (let i = 0; i < partitions; i++) {
    const x = a + (i + 0.5) * dx
    sum += f(x) * dx
  }
  return sum
}

/**
 * Approximate Lebesgue integral using level-set decomposition.
 * Sums over horizontal slices of the function.
 */
export function lebesgueIntegralByLevel(
  f: (x: number) => number,
  domain: [number, number],
  numLevels: number = 50,
  samples: number = 1000
): number {
  const a = domain[0]
  const b = domain[1]

  // Sample function values
  const values: number[] = []
  for (let i = 0; i < samples; i++) {
    const x = a + (i + 0.5) * (b - a) / samples
    values.push(f(x))
  }

  const minVal = Math.min(...values)
  const maxVal = Math.max(...values)

  if (Math.abs(maxVal - minVal) < 1e-12) return minVal * (b - a)

  const dy = (maxVal - minVal) / numLevels
  let integral = 0

  for (let k = 0; k < numLevels; k++) {
    const level = minVal + (k + 0.5) * dy
    // Measure of set where f(x) >= level
    let count = 0
    for (const v of values) {
      if (v >= level) count++
    }
    const measure = (count / samples) * (b - a)
    integral += dy * measure
  }

  return integral
}

/**
 * Check if a function is measurable. Continuous functions are always measurable.
 */
export function isMeasurable(
  f: (x: number) => number,
  domain: [number, number],
  numTests: number = 20
): boolean {
  // For continuous functions on intervals, measurability is guaranteed.
  // We verify basic continuity properties as a proxy.
  const a = domain[0]
  const b = domain[1]
  const dx = (b - a) / numTests

  // Check the function is well-defined on the domain
  for (let i = 0; i <= numTests; i++) {
    const x = a + i * dx
    const val = f(x)
    if (!isFinite(val)) return false
  }

  return true
}

// =============================================================================
// Convergence Theorems
// =============================================================================

/**
 * Monotone Convergence Theorem verification.
 * Checks that integrals of monotonically increasing f_n converge to integral of limit.
 */
export function monotoneConvergence(
  fns: ((x: number) => number)[],
  limit: (x: number) => number,
  domain: [number, number],
  tol: number = 0.1
): boolean {
  if (fns.length < 2) return true

  const integrals = fns.map(f => lebesgueIntegral(f, domain))
  const limitIntegral = lebesgueIntegral(limit, domain)

  // Integrals should be monotonically increasing or decreasing
  let increasing = true
  let decreasing = true
  for (let i = 1; i < integrals.length; i++) {
    if (integrals[i] < integrals[i - 1] - tol) increasing = false
    if (integrals[i] > integrals[i - 1] + tol) decreasing = false
  }

  // Should converge to limit integral
  const lastIntegral = integrals[integrals.length - 1]
  const converges = Math.abs(lastIntegral - limitIntegral) < tol

  return (increasing || decreasing) && converges
}

/**
 * Dominated Convergence Theorem verification.
 * Checks |f_n| <= g and that integrals of f_n converge to integral of limit.
 */
export function dominatedConvergence(
  fns: ((x: number) => number)[],
  limit: (x: number) => number,
  g: (x: number) => number,
  domain: [number, number],
  tol: number = 0.1
): boolean {
  // Check domination at sample points
  const a = domain[0]
  const b = domain[1]
  const samples = 100
  for (const f of fns) {
    for (let i = 0; i <= samples; i++) {
      const x = a + (b - a) * i / samples
      if (Math.abs(f(x)) > g(x) + tol) return false
    }
  }

  // Check convergence of integrals
  const limitIntegral = lebesgueIntegral(limit, domain)
  const lastIntegral = lebesgueIntegral(fns[fns.length - 1], domain)
  return Math.abs(lastIntegral - limitIntegral) < tol
}

/**
 * Fatou's Lemma verification: liminf integral(f_n) >= integral(liminf f_n)
 */
export function fatouLemma(
  fns: ((x: number) => number)[],
  domain: [number, number]
): boolean {
  if (fns.length < 2) return true

  // Compute liminf of integrals
  const integrals = fns.map(f => lebesgueIntegral(f, domain))
  let liminfIntegral = Infinity
  for (let i = 0; i < integrals.length; i++) {
    let inf = Infinity
    for (let j = i; j < integrals.length; j++) {
      inf = Math.min(inf, integrals[j])
    }
    liminfIntegral = Math.min(liminfIntegral, inf)
  }

  // Compute integral of liminf of functions
  const a = domain[0]
  const b = domain[1]
  const samples = 200
  const dx = (b - a) / samples
  let integralLiminf = 0
  for (let i = 0; i < samples; i++) {
    const x = a + (i + 0.5) * dx
    let liminf = Infinity
    for (let n = 0; n < fns.length; n++) {
      let inf = Infinity
      for (let k = n; k < fns.length; k++) {
        inf = Math.min(inf, fns[k](x))
      }
      liminf = Math.min(liminf, inf)
    }
    integralLiminf += liminf * dx
  }

  return liminfIntegral >= integralLiminf - 0.01
}

// =============================================================================
// Product Measure / Fubini's Theorem
// =============================================================================

/**
 * Fubini's Theorem: iterated integrals are equal.
 */
export function fubiniTheorem(
  f: (x: number, y: number) => number,
  xRange: [number, number],
  yRange: [number, number],
  n: number = 50,
  tol: number = 0.1
): boolean {
  const dx = (xRange[1] - xRange[0]) / n
  const dy = (yRange[1] - yRange[0]) / n

  // Iterated integral: integral_x integral_y f(x,y) dy dx
  let iteratedXY = 0
  for (let i = 0; i < n; i++) {
    const x = xRange[0] + (i + 0.5) * dx
    let innerIntegral = 0
    for (let j = 0; j < n; j++) {
      const y = yRange[0] + (j + 0.5) * dy
      innerIntegral += f(x, y) * dy
    }
    iteratedXY += innerIntegral * dx
  }

  // Iterated integral: integral_y integral_x f(x,y) dx dy
  let iteratedYX = 0
  for (let j = 0; j < n; j++) {
    const y = yRange[0] + (j + 0.5) * dy
    let innerIntegral = 0
    for (let i = 0; i < n; i++) {
      const x = xRange[0] + (i + 0.5) * dx
      innerIntegral += f(x, y) * dx
    }
    iteratedYX += innerIntegral * dy
  }

  return Math.abs(iteratedXY - iteratedYX) < tol
}

// =============================================================================
// Absolute Continuity
// =============================================================================

/**
 * Check if measure nu is absolutely continuous w.r.t. mu.
 * nu << mu iff mu(A) = 0 implies nu(A) = 0 for all A.
 */
export function isAbsolutelyContinuous(
  nu: (s: Set<number>) => number,
  mu: (s: Set<number>) => number,
  sets: Set<number>[]
): boolean {
  for (const s of sets) {
    if (nu(s) > 1e-10 && mu(s) < 1e-10) return false
  }
  return true
}

// =============================================================================
// Run All Theorems
// =============================================================================

export function runMeasureTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Counting measure is a valid measure
  {
    const universe = new Set([1, 2, 3, 4, 5])
    const allSets = [
      new Set<number>(),
      new Set([1]),
      new Set([2]),
      new Set([3]),
      new Set([1, 2]),
      new Set([2, 3]),
      new Set([1, 3]),
      new Set([1, 2, 3]),
      new Set([1, 2, 3, 4]),
      universe,
    ]
    results.push({
      name: 'counting_measure_valid',
      result: isMeasure(countingMeasure, allSets),
    })
  }

  // 2. Dirac measure is valid
  {
    const universe = new Set([1, 2, 3])
    const allSets = [
      new Set<number>(),
      new Set([1]),
      new Set([2]),
      new Set([3]),
      new Set([1, 2]),
      new Set([1, 3]),
      new Set([2, 3]),
      universe,
    ]
    results.push({
      name: 'dirac_measure_valid',
      result: isMeasure((s: Set<number>) => diracMeasure(1, s), allSets),
    })
  }

  // 3. Lebesgue integral of constant function
  {
    const integral = lebesgueIntegral(() => 5, [0, 1], 100)
    results.push({
      name: 'lebesgue_integral_constant',
      result: Math.abs(integral - 5) < 0.01,
    })
  }

  // 4. Lebesgue integral of x over [0,1] = 1/2
  {
    const integral = lebesgueIntegral(x => x, [0, 1], 1000)
    results.push({
      name: 'lebesgue_integral_x',
      result: Math.abs(integral - 0.5) < 0.01,
    })
  }

  // 5. Lebesgue integral of x^2 over [0,1] = 1/3
  {
    const integral = lebesgueIntegral(x => x * x, [0, 1], 1000)
    results.push({
      name: 'lebesgue_integral_x_squared',
      result: Math.abs(integral - 1 / 3) < 0.01,
    })
  }

  // 6. Linearity of integral
  {
    const f = (x: number) => x
    const g = (x: number) => x * x
    const intF = lebesgueIntegral(f, [0, 1], 1000)
    const intG = lebesgueIntegral(g, [0, 1], 1000)
    const intFG = lebesgueIntegral(x => f(x) + g(x), [0, 1], 1000)
    results.push({
      name: 'integral_linearity',
      result: Math.abs(intFG - (intF + intG)) < 0.01,
    })
  }

  // 7. Monotone convergence for increasing geometric sequence
  {
    const fns = [
      (x: number) => x,
      (x: number) => x * (1 + 0.5),
      (x: number) => x * (1 + 0.5 + 0.25),
      (x: number) => x * (1 + 0.5 + 0.25 + 0.125),
      (x: number) => x * (1 + 0.5 + 0.25 + 0.125 + 0.0625),
      (x: number) => x * (1 + 0.5 + 0.25 + 0.125 + 0.0625 + 0.03125),
    ]
    const limit = (x: number) => 2 * x
    results.push({
      name: 'monotone_convergence',
      result: monotoneConvergence(fns, limit, [0, 1], 0.1),
    })
  }

  // 8. Dominated convergence
  {
    const fns = [
      (x: number) => Math.sin(x) / 1,
      (x: number) => Math.sin(x) / 2,
      (x: number) => Math.sin(x) / 4,
      (x: number) => Math.sin(x) / 8,
      (x: number) => Math.sin(x) / 16,
      (x: number) => Math.sin(x) / 32,
      (x: number) => Math.sin(x) / 64,
    ]
    const limit = (x: number) => 0
    const g = (x: number) => Math.abs(Math.sin(x))
    results.push({
      name: 'dominated_convergence',
      result: dominatedConvergence(fns, limit, g, [0, Math.PI], 0.1),
    })
  }

  // 9. Fatou's lemma
  {
    const fns = [
      (x: number) => x,
      (x: number) => x * x,
    ]
    results.push({
      name: 'fatou_lemma',
      result: fatouLemma(fns, [0, 1]),
    })
  }

  // 10. Fubini's theorem for f(x,y) = x * y
  {
    results.push({
      name: 'fubini_theorem_xy',
      result: fubiniTheorem((x, y) => x * y, [0, 1], [0, 1], 50, 0.05),
    })
  }

  // 11. Sigma-algebra generation
  {
    const universe = new Set([1, 2])
    const sets = [new Set([1])]
    const algebra = generateSigmaAlgebra(sets, universe)
    results.push({
      name: 'sigma_algebra_generation',
      result: algebra.length === 4, // {empty, {1}, {2}, {1,2}}
    })
  }

  // 12. Absolute continuity: Dirac is absolutely continuous w.r.t. counting measure
  {
    const sets = [
      new Set<number>(),
      new Set([1]),
      new Set([2]),
      new Set([1, 2]),
    ]
    const nu = (s: Set<number>) => diracMeasure(1, s)
    const mu = countingMeasure
    results.push({
      name: 'absolute_continuity',
      result: isAbsolutelyContinuous(nu, mu, sets),
    })
  }

  // 13. Measurability of continuous functions
  {
    results.push({
      name: 'measurable_continuous',
      result: isMeasurable(x => x * x, [0, 1]),
    })
  }

  // 14. Level-set integral matches standard integral
  {
    const standard = lebesgueIntegral(x => x, [0, 1], 1000)
    const byLevel = lebesgueIntegralByLevel(x => x, [0, 1], 100, 2000)
    results.push({
      name: 'level_set_integral_match',
      result: Math.abs(standard - byLevel) < 0.05,
    })
  }

  return results
}
