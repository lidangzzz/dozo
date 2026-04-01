/**
 * Measure Theory: Lebesgue Decomposition
 * Lebesgue decomposition theorem, absolutely continuous measures,
 * singular measures, Radon-Nikodym derivative.
 * Inspired by mathlib4's MeasureTheory.Decomposition.Lebesgue.*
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

export function createLebesgueDecompositionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Measure', eSort(lvlSucc(lvlZero)))
  env.axiom('AbsolutelyContinuous', eSort(lvlSucc(lvlZero)))
  env.axiom('SingularMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('RadonNikodymDerivative', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Measure Representation
// =============================================================================

/**
 * A finite measure on a finite set of atoms.
 * Each atom has a value and a weight.
 */
export interface FiniteMeasure<T> {
  /** Atoms and their weights */
  atoms: Map<T, number>
  /** Name for display */
  name: string
}

/**
 * Create a finite measure from a list of atoms and weights.
 */
export function createMeasure<T>(entries: Array<[T, number]>, name: string = ''): FiniteMeasure<T> {
  return { atoms: new Map(entries), name }
}

/**
 * Get the total mass of a measure.
 */
export function totalMass<T>(mu: FiniteMeasure<T>): number {
  let sum = 0
  for (const w of mu.atoms.values()) sum += w
  return sum
}

/**
 * Get the weight of a point.
 */
export function weight<T>(mu: FiniteMeasure<T>, x: T): number {
  return mu.atoms.get(x) ?? 0
}

/**
 * Check if a measure is a probability measure.
 */
export function isProbabilityMeasure<T>(mu: FiniteMeasure<T>): boolean {
  return Math.abs(totalMass(mu) - 1) < 1e-10
}

/**
 * Check if a measure is finite.
 */
export function isFiniteMeasure<T>(mu: FiniteMeasure<T>): boolean {
  return isFinite(totalMass(mu))
}

/**
 * Scale a measure by a non-negative constant.
 */
export function scaleMeasure<T>(mu: FiniteMeasure<T>, c: number): FiniteMeasure<T> {
  const entries: Array<[T, number]> = []
  for (const [k, v] of mu.atoms) {
    entries.push([k, c * v])
  }
  return { atoms: new Map(entries), name: `${c}*${mu.name}` }
}

/**
 * Add two measures.
 */
export function addMeasures<T>(mu: FiniteMeasure<T>, nu: FiniteMeasure<T>): FiniteMeasure<T> {
  const result = new Map(mu.atoms)
  for (const [k, v] of nu.atoms) {
    result.set(k, (result.get(k) ?? 0) + v)
  }
  return { atoms: result, name: `${mu.name}+${nu.name}` }
}

/**
 * Subtract two measures (pointwise, clamped to zero).
 */
export function subtractMeasures<T>(mu: FiniteMeasure<T>, nu: FiniteMeasure<T>): FiniteMeasure<T> {
  const result = new Map(mu.atoms)
  for (const [k, v] of nu.atoms) {
    result.set(k, Math.max(0, (result.get(k) ?? 0) - v))
  }
  return { atoms: result, name: `${mu.name}-${nu.name}` }
}

/**
 * Check if measure mu is zero on a set of atoms.
 */
export function isZeroOnSet<T>(mu: FiniteMeasure<T>, atoms: T[]): boolean {
  for (const x of atoms) {
    if ((mu.atoms.get(x) ?? 0) > 1e-10) return false
  }
  return true
}

// =============================================================================
// Absolute Continuity
// =============================================================================

/**
 * Check if mu is absolutely continuous with respect to nu.
 * mu << nu iff for all x, nu({x}) = 0 => mu({x}) = 0.
 * For finite atomic measures: mu << nu iff support(mu) ⊆ support(nu).
 */
export function isAbsolutelyContinuous<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): boolean {
  for (const [x, muW] of mu.atoms) {
    if (Math.abs(muW) > 1e-10) {
      const nuW = nu.atoms.get(x) ?? 0
      if (Math.abs(nuW) < 1e-10) return false
    }
  }
  return true
}

/**
 * Check if mu and nu are mutually absolutely continuous.
 */
export function areMutuallyAbsolutelyContinuous<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): boolean {
  return isAbsolutelyContinuous(mu, nu) && isAbsolutelyContinuous(nu, mu)
}

// =============================================================================
// Singular Measures
// // ===========================================================================

/**
 * Check if mu is singular with respect to nu.
 * mu ⊥ nu iff there exists a set S such that mu is concentrated on S
 * and nu is concentrated on the complement of S.
 * For atomic measures: support(mu) ∩ support(nu) = ∅.
 */
export function isSingular<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): boolean {
  for (const [x, muW] of mu.atoms) {
    if (Math.abs(muW) > 1e-10) {
      const nuW = nu.atoms.get(x) ?? 0
      if (Math.abs(nuW) > 1e-10) return false
    }
  }
  // Also check the other direction
  for (const [x, nuW] of nu.atoms) {
    if (Math.abs(nuW) > 1e-10) {
      const muW = mu.atoms.get(x) ?? 0
      if (Math.abs(muW) > 1e-10) return false
    }
  }
  return true
}

/**
 * Find the singular support of mu with respect to nu.
 * Returns the set of atoms where mu has mass but nu does not.
 */
export function singularSupport<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): T[] {
  const support: T[] = []
  for (const [x, muW] of mu.atoms) {
    if (Math.abs(muW) > 1e-10) {
      const nuW = nu.atoms.get(x) ?? 0
      if (Math.abs(nuW) < 1e-10) {
        support.push(x)
      }
    }
  }
  return support
}

// =============================================================================
// Lebesgue Decomposition
// =============================================================================

/**
 * The Lebesgue decomposition of mu with respect to nu.
 * mu = mu_ac + mu_s where mu_ac << nu and mu_s ⊥ nu.
 */
export interface LebesgueDecomposition<T> {
  /** Absolutely continuous part */
  absolutelyContinuous: FiniteMeasure<T>
  /** Singular part */
  singular: FiniteMeasure<T>
}

/**
 * Compute the Lebesgue decomposition of mu with respect to nu.
 * For atomic measures:
 * - mu_ac(x) = mu(x) if nu(x) > 0, else 0
 * - mu_s(x) = mu(x) if nu(x) = 0, else 0
 */
export function lebesgueDecompose<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): LebesgueDecomposition<T> {
  const acEntries: Array<[T, number]> = []
  const sEntries: Array<[T, number]> = []

  for (const [x, muW] of mu.atoms) {
    const nuW = nu.atoms.get(x) ?? 0
    if (Math.abs(nuW) > 1e-10) {
      acEntries.push([x, muW])
    } else {
      sEntries.push([x, muW])
    }
  }

  return {
    absolutelyContinuous: { atoms: new Map(acEntries), name: `${mu.name}_ac` },
    singular: { atoms: new Map(sEntries), name: `${mu.name}_s` }
  }
}

/**
 * Verify the Lebesgue decomposition theorem for given measures.
 * Returns true iff:
 * 1. mu = mu_ac + mu_s
 * 2. mu_ac << nu
 * 3. mu_s ⊥ nu
 */
export function verifyLebesgueDecomposition<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): boolean {
  const decomp = lebesgueDecompose(mu, nu)

  // Check mu = mu_ac + mu_s
  const reconstructed = addMeasures(decomp.absolutelyContinuous, decomp.singular)
  if (!measuresEqual(mu, reconstructed)) return false

  // Check mu_ac << nu
  if (!isAbsolutelyContinuous(decomp.absolutelyContinuous, nu)) return false

  // Check mu_s ⊥ nu
  if (!isSingular(decomp.singular, nu)) return false

  return true
}

// =============================================================================
// Radon-Nikodym Derivative
// =============================================================================

/**
 * Compute the Radon-Nikodym derivative dmu/dnu.
 * For atomic measures: dmu/dnu(x) = mu(x) / nu(x) when nu(x) > 0.
 */
export function radonNikodymDerivative<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): Map<T, number> {
  const derivative = new Map<T, number>()

  for (const [x, muW] of mu.atoms) {
    const nuW = nu.atoms.get(x) ?? 0
    if (Math.abs(nuW) > 1e-10) {
      derivative.set(x, muW / nuW)
    }
  }

  return derivative
}

/**
 * Verify the Radon-Nikodym theorem.
 * mu << nu implies mu(A) = integral_A (dmu/dnu) dnu for all A.
 */
export function verifyRadonNikodym<T>(
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): boolean {
  if (!isAbsolutelyContinuous(mu, nu)) return false

  const dmu_dnu = radonNikodymDerivative(mu, nu)

  // Verify for each atom
  for (const [x, muW] of mu.atoms) {
    const nuW = nu.atoms.get(x) ?? 0
    const deriv = dmu_dnu.get(x) ?? 0
    const expected = deriv * nuW
    if (Math.abs(expected - muW) > 1e-10) return false
  }

  return true
}

/**
 * Integrate a function with respect to a measure using the Radon-Nikodym derivative.
 * integral f dmu = integral f * (dmu/dnu) dnu
 */
export function integrateWithRadonNikodym<T>(
  f: (x: T) => number,
  mu: FiniteMeasure<T>,
  nu: FiniteMeasure<T>
): number {
  const dmu_dnu = radonNikodymDerivative(mu, nu)
  let integral = 0

  for (const [x, nuW] of nu.atoms) {
    const deriv = dmu_dnu.get(x) ?? 0
    integral += f(x) * deriv * nuW
  }

  return integral
}

// =============================================================================
// Measure Comparison Utilities
// // ===========================================================================

/**
 * Check if two measures are equal.
 */
export function measuresEqual<T>(mu: FiniteMeasure<T>, nu: FiniteMeasure<T>): boolean {
  const allKeys = new Set([...mu.atoms.keys(), ...nu.atoms.keys()])
  for (const k of allKeys) {
    if (Math.abs((mu.atoms.get(k) ?? 0) - (nu.atoms.get(k) ?? 0)) > 1e-10) {
      return false
    }
  }
  return true
}

/**
 * Check if mu <= nu pointwise.
 */
export function measureLeq<T>(mu: FiniteMeasure<T>, nu: FiniteMeasure<T>): boolean {
  const allKeys = new Set([...mu.atoms.keys(), ...nu.atoms.keys()])
  for (const k of allKeys) {
    if ((mu.atoms.get(k) ?? 0) > (nu.atoms.get(k) ?? 0) + 1e-10) return false
  }
  return true
}

/**
 * Compute the total variation distance between two measures.
 * d_TV(mu, nu) = sup_{A} |mu(A) - nu(A)| = 0.5 * sum |mu(x) - nu(x)|
 */
export function totalVariationDistance<T>(mu: FiniteMeasure<T>, nu: FiniteMeasure<T>): number {
  const allKeys = new Set([...mu.atoms.keys(), ...nu.atoms.keys()])
  let sum = 0
  for (const k of allKeys) {
    sum += Math.abs((mu.atoms.get(k) ?? 0) - (nu.atoms.get(k) ?? 0))
  }
  return 0.5 * sum
}

/**
 * Check if two measures are equivalent (mutually absolutely continuous).
 */
export function areEquivalent<T>(mu: FiniteMeasure<T>, nu: FiniteMeasure<T>): boolean {
  return areMutuallyAbsolutelyContinuous(mu, nu)
}

// =============================================================================
// Lebesgue Measure Approximation
// =============================================================================

/**
 * Approximate Lebesgue measure on [0,1] with n equally-spaced atoms.
 */
export function approximateLebesgueMeasure(n: number): FiniteMeasure<number> {
  const entries: Array<[number, number]> = []
  const weight = 1 / n
  for (let i = 0; i < n; i++) {
    entries.push([i / n, weight])
  }
  return { atoms: new Map(entries), name: 'Lebesgue' }
}

/**
 * Approximate a Dirac delta measure at point x0.
 */
export function diracMeasure<T>(x0: T): FiniteMeasure<T> {
  return { atoms: new Map([[x0, 1]]), name: `delta_${String(x0)}` }
}

// =============================================================================
// Hahn Decomposition
// =============================================================================

/**
 * Compute the Hahn decomposition for signed measures.
 * Returns two disjoint sets P and N such that:
 * - mu is non-negative on P
 * - mu is non-positive on N
 * - P union N = support(mu)
 */
export function hahnDecomposition<T>(
  mu: FiniteMeasure<T>
): { positive: T[]; negative: T[] } {
  const positive: T[] = []
  const negative: T[] = []

  for (const [x, w] of mu.atoms) {
    if (w > 0) positive.push(x)
    else if (w < 0) negative.push(x)
  }

  return { positive, negative }
}

/**
 * Compute the Jordan decomposition of a signed measure.
 * mu = mu+ - mu- where mu+ and mu- are non-negative.
 */
export function jordanDecomposition<T>(
  mu: FiniteMeasure<T>
): { positive: FiniteMeasure<T>; negative: FiniteMeasure<T> } {
  const posEntries: Array<[T, number]> = []
  const negEntries: Array<[T, number]> = []

  for (const [x, w] of mu.atoms) {
    if (w > 0) {
      posEntries.push([x, w])
      negEntries.push([x, 0])
    } else if (w < 0) {
      posEntries.push([x, 0])
      negEntries.push([x, -w])
    }
  }

  return {
    positive: { atoms: new Map(posEntries), name: `${mu.name}+` },
    negative: { atoms: new Map(negEntries), name: `${mu.name}-` }
  }
}

/**
 * Compute the total variation of a signed measure.
 * |mu| = mu+ + mu-
 */
export function totalVariation<T>(mu: FiniteMeasure<T>): FiniteMeasure<T> {
  const decomp = jordanDecomposition(mu)
  return addMeasures(decomp.positive, decomp.negative)
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runLebesgueDecompositionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Basic measures for testing
  const mu = createMeasure<number>([[1, 0.3], [2, 0.5], [3, 0.2]], 'mu')
  const nu = createMeasure<number>([[1, 0.4], [2, 0.6], [4, 0.1]], 'nu')
  const sigma = createMeasure<number>([[4, 0.5], [5, 0.5]], 'sigma')

  // 1. Total mass
  results.push({
    name: 'total_mass_mu',
    result: Math.abs(totalMass(mu) - 1.0) < 1e-10
  })
  results.push({
    name: 'total_mass_nu',
    result: Math.abs(totalMass(nu) - 1.1) < 1e-10
  })

  // 2. Probability measure
  results.push({
    name: 'mu_is_probability',
    result: isProbabilityMeasure(mu)
  })
  results.push({
    name: 'nu_not_probability',
    result: !isProbabilityMeasure(nu)
  })

  // 3. Absolute continuity
  results.push({
    name: 'mu_not_ac_wrt_nu',
    result: !isAbsolutelyContinuous(mu, nu)  // mu has mass at 3, nu doesn't
  })

  // Create a measure that IS absolutely continuous w.r.t. nu
  const mu2 = createMeasure<number>([[1, 0.2], [2, 0.8]], 'mu2')
  results.push({
    name: 'mu2_ac_wrt_nu',
    result: isAbsolutelyContinuous(mu2, nu)
  })

  // 4. Singularity
  results.push({
    name: 'mu_sigma_singular',
    result: isSingular(mu, sigma)  // Different supports
  })
  results.push({
    name: 'mu_nu_not_singular',
    result: !isSingular(mu, nu)  // Overlapping supports
  })

  // 5. Lebesgue decomposition
  {
    const decomp = lebesgueDecompose(mu, nu)
    // mu = mu_ac + mu_s
    // mu_ac has mass at 1 and 2 (where nu has mass)
    // mu_s has mass at 3 (where nu has no mass)
    results.push({
      name: 'lebesgue_ac_part',
      result: Math.abs((decomp.absolutelyContinuous.atoms.get(1) ?? 0) - 0.3) < 1e-10 &&
        Math.abs((decomp.absolutelyContinuous.atoms.get(2) ?? 0) - 0.5) < 1e-10
    })
    results.push({
      name: 'lebesgue_s_part',
      result: Math.abs((decomp.singular.atoms.get(3) ?? 0) - 0.2) < 1e-10
    })
  }

  // 6. Verify decomposition theorem
  results.push({
    name: 'verify_decomposition_mu_nu',
    result: verifyLebesgueDecomposition(mu, nu)
  })
  results.push({
    name: 'verify_decomposition_mu2_nu',
    result: verifyLebesgueDecomposition(mu2, nu)
  })

  // 7. Radon-Nikodym derivative
  {
    const dmu2_dnu = radonNikodymDerivative(mu2, nu)
    results.push({
      name: 'radon_nikodym_derivative',
      result: Math.abs((dmu2_dnu.get(1) ?? 0) - 0.5) < 1e-10 &&  // 0.2/0.4
        Math.abs((dmu2_dnu.get(2) ?? 0) - 4/3) < 1e-10  // 0.8/0.6
    })
  }

  // 8. Verify Radon-Nikodym theorem
  results.push({
    name: 'verify_radon_nikodym_mu2_nu',
    result: verifyRadonNikodym(mu2, nu)
  })

  // 9. Integrate using Radon-Nikodym
  {
    const integral = integrateWithRadonNikodym(
      (x: number) => x * x,
      mu2,
      nu
    )
    // integral x^2 dmu2 = 1*0.2 + 4*0.8 = 3.4
    results.push({
      name: 'radon_nikodym_integral',
      result: Math.abs(integral - 3.4) < 1e-10
    })
  }

  // 10. Mutual absolute continuity
  {
    const mu3 = createMeasure<number>([[1, 0.3], [2, 0.7]], 'mu3')
    const mu4 = createMeasure<number>([[1, 0.5], [2, 0.5]], 'mu4')
    results.push({
      name: 'mutually_ac',
      result: areMutuallyAbsolutelyContinuous(mu3, mu4)
    })
  }

  // 11. Total variation distance
  {
    const d = totalVariationDistance(mu2, nu)
    results.push({
      name: 'total_variation_distance',
      result: d > 0 && d <= 1.0
    })
  }

  // 12. Dirac measure
  {
    const delta = diracMeasure(0)
    results.push({
      name: 'dirac_total_mass',
      result: Math.abs(totalMass(delta) - 1) < 1e-10
    })
    results.push({
      name: 'dirac_at_0',
      result: weight(delta, 0) === 1
    })
    results.push({
      name: 'dirac_not_at_1',
      result: weight(delta, 1) === 0
    })
  }

  // 13. Approximate Lebesgue measure
  {
    const leb = approximateLebesgueMeasure(10)
    results.push({
      name: 'lebesgue_total_mass',
      result: Math.abs(totalMass(leb) - 1) < 1e-10
    })
  }

  // 14. Hahn decomposition
  {
    const signed = createMeasure<number>([[1, 0.3], [2, -0.5], [3, 0.2]], 'signed')
    const { positive, negative } = hahnDecomposition(signed)
    results.push({
      name: 'hahn_positive',
      result: positive.includes(1) && positive.includes(3) && !positive.includes(2)
    })
    results.push({
      name: 'hahn_negative',
      result: negative.includes(2) && !negative.includes(1) && !negative.includes(3)
    })
  }

  // 15. Jordan decomposition
  {
    const signed = createMeasure<number>([[1, 0.3], [2, -0.5], [3, 0.2]], 'signed')
    const { positive, negative } = jordanDecomposition(signed)
    results.push({
      name: 'jordan_positive',
      result: Math.abs((positive.atoms.get(1) ?? 0) - 0.3) < 1e-10 &&
        Math.abs((positive.atoms.get(2) ?? 0)) < 1e-10 &&
        Math.abs((positive.atoms.get(3) ?? 0) - 0.2) < 1e-10
    })
    results.push({
      name: 'jordan_negative',
      result: Math.abs((negative.atoms.get(1) ?? 0)) < 1e-10 &&
        Math.abs((negative.atoms.get(2) ?? 0) - 0.5) < 1e-10 &&
        Math.abs((negative.atoms.get(3) ?? 0)) < 1e-10
    })
  }

  // 16. Total variation
  {
    const signed = createMeasure<number>([[1, 0.3], [2, -0.5], [3, 0.2]], 'signed')
    const tv = totalVariation(signed)
    results.push({
      name: 'total_variation_norm',
      result: Math.abs(totalMass(tv) - 1.0) < 1e-10  // 0.3 + 0.5 + 0.2
    })
  }

  // 17. Singular support
  {
    const supp = singularSupport(mu, nu)
    results.push({
      name: 'singular_support',
      result: supp.length === 1 && supp[0] === 3
    })
  }

  // 18. Scale measure
  {
    const scaled = scaleMeasure(mu, 2)
    results.push({
      name: 'scale_measure',
      result: Math.abs(totalMass(scaled) - 2.0) < 1e-10
    })
  }

  // 19. Add measures
  {
    const sum = addMeasures(mu, sigma)
    results.push({
      name: 'add_measures',
      result: Math.abs(totalMass(sum) - 2.0) < 1e-10
    })
  }

  // 20. Measure equality
  {
    const mu5 = createMeasure<number>([[1, 0.3], [2, 0.7]], 'mu5')
    const mu6 = createMeasure<number>([[1, 0.3], [2, 0.7]], 'mu6')
    results.push({
      name: 'measures_equal',
      result: measuresEqual(mu5, mu6)
    })
  }

  // 21. Measure ordering
  {
    const mu7 = createMeasure<number>([[1, 0.2], [2, 0.3]], 'mu7')
    const mu8 = createMeasure<number>([[1, 0.5], [2, 0.5]], 'mu8')
    results.push({
      name: 'measure_leq',
      result: measureLeq(mu7, mu8)
    })
  }

  // 22. Environment
  {
    const env = createLebesgueDecompositionEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('Measure') && env.has('AbsolutelyContinuous') &&
        env.has('SingularMeasure') && env.has('RadonNikodymDerivative')
    })
  }

  return results
}
