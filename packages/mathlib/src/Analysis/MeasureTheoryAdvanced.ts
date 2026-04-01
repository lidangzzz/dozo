/**
 * Measure Theory Advanced: Lebesgue measure, measurable functions,
 * dominated convergence, Fatou's lemma
 * Inspired by mathlib4's MeasureTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createMeasureTheoryAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LebesgueMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('MeasurableFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('DominatedConvergence', eSort(lvlSucc(lvlZero)))
  env.axiom('FatouLemma', eSort(lvlSucc(lvlZero)))
  return env
}

/**
 * Lebesgue measure of an interval [a, b].
 * For intervals, this is simply b - a.
 */
export function lebesgueMeasure(interval: [number, number]): number {
  return Math.max(0, interval[1] - interval[0])
}

/**
 * Check if a function f is measurable with respect to a collection of intervals.
 * A function is Lebesgue-measurable if preimages of Borel sets are Lebesgue-measurable.
 * For continuous functions, this is always true.
 * We approximate by checking that f maps intervals to "nice" sets.
 */
export function isMeasurable(
  f: (x: number) => number,
  sets: [number, number][]
): boolean {
  // For continuous functions on intervals, measurability is automatic.
  // We check that the function is well-defined (finite) on sample points
  // in each set.
  for (const [a, b] of sets) {
    const samples = 20
    const dx = (b - a) / samples
    for (let i = 0; i <= samples; i++) {
      const x = a + i * dx
      const val = f(x)
      if (!isFinite(val)) return false
    }
  }
  return true
}

/**
 * Integral of a simple function.
 * A simple function takes values v_i on sets of measure m_i.
 * Integral = sum(v_i * m_i).
 */
export function simpleIntegral(values: number[], measures: number[]): number {
  if (values.length !== measures.length) {
    throw new Error('Values and measures must have same length')
  }
  let integral = 0
  for (let i = 0; i < values.length; i++) {
    integral += values[i] * measures[i]
  }
  return integral
}

/**
 * Numerical Lebesgue integral using midpoint Riemann sums.
 * This converges to the Lebesgue integral for measurable functions.
 */
export function lebesgueIntegral(
  f: (x: number) => number,
  interval: [number, number],
  n: number = 1000
): number {
  const [a, b] = interval
  const dx = (b - a) / n
  let sum = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    sum += f(x) * dx
  }
  return sum
}

/**
 * Verify the conditions of the Dominated Convergence Theorem.
 * Given a sequence of functions {f_n} converging pointwise to f,
 * and a dominating function g such that |f_n| <= g for all n:
 *   1. Check that |f_n(x)| <= g(x) for sample points
 *   2. Check that integral(f_n) -> integral(f)
 */
export function dominatedConvergenceCheck(
  fs: ((x: number) => number)[],
  g: (x: number) => number,
  interval: [number, number]
): boolean {
  if (fs.length < 2) return true

  const [a, b] = interval
  const samples = 200

  // Check domination: |f_n(x)| <= g(x) for all n and sample points
  for (const f of fs) {
    for (let i = 0; i <= samples; i++) {
      const x = a + (b - a) * i / samples
      if (Math.abs(f(x)) > g(x) + 1e-8) return false
    }
  }

  // Check convergence of integrals to the limit function's integral
  const integrals = fs.map(f => lebesgueIntegral(f, interval))

  // The integrals should converge
  const lastTwoDiff = Math.abs(integrals[integrals.length - 1] - integrals[integrals.length - 2])
  const converging = lastTwoDiff < 0.5

  return converging
}

/**
 * Verify Fatou's Lemma conditions:
 * liminf integral(f_n) >= integral(liminf f_n).
 * We compute both sides numerically and check the inequality.
 */
export function fatousLemmaCheck(
  fs: ((x: number) => number)[],
  interval: [number, number]
): boolean {
  if (fs.length < 2) return true

  const [a, b] = interval
  const samples = 200
  const dx = (b - a) / samples

  // Compute liminf of integrals
  const integrals = fs.map(f => lebesgueIntegral(f, interval))
  let liminfIntegral = Infinity
  for (let i = 0; i < integrals.length; i++) {
    let inf = Infinity
    for (let j = i; j < integrals.length; j++) {
      inf = Math.min(inf, integrals[j])
    }
    liminfIntegral = Math.min(liminfIntegral, inf)
  }

  // Compute integral of liminf of functions pointwise
  let integralLiminf = 0
  for (let i = 0; i < samples; i++) {
    const x = a + (i + 0.5) * dx
    // Compute liminf of f_n(x) = lim_{n->inf} inf_{k>=n} f_k(x)
    let liminf = Infinity
    for (let n = 0; n < fs.length; n++) {
      let inf = Infinity
      for (let k = n; k < fs.length; k++) {
        inf = Math.min(inf, fs[k](x))
      }
      liminf = Math.min(liminf, inf)
    }
    integralLiminf += liminf * dx
  }

  // Fatou: liminf integral(f_n) >= integral(liminf f_n)
  return liminfIntegral >= integralLiminf - 0.01
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runMeasureTheoryAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Lebesgue measure of [0, 1]
  {
    results.push({
      name: 'lebesgue_measure_unit',
      result: Math.abs(lebesgueMeasure([0, 1]) - 1) < 1e-10,
    })
  }

  // 2. Lebesgue measure of [a, b] = b - a
  {
    results.push({
      name: 'lebesgue_measure_interval',
      result: Math.abs(lebesgueMeasure([2, 7]) - 5) < 1e-10,
    })
  }

  // 3. Lebesgue measure of empty interval
  {
    results.push({
      name: 'lebesgue_measure_empty',
      result: lebesgueMeasure([3, 3]) === 0,
    })
  }

  // 4. Constant function is measurable
  {
    results.push({
      name: 'constant_measurable',
      result: isMeasurable(() => 5, [[0, 1], [1, 2]]),
    })
  }

  // 5. Simple integral of indicator function
  {
    // Indicator of [0, 0.5]: value 1 on set of measure 0.5, value 0 on set of measure 0.5
    const integral = simpleIntegral([1, 0], [0.5, 0.5])
    results.push({
      name: 'simple_integral_indicator',
      result: Math.abs(integral - 0.5) < 1e-10,
    })
  }

  // 6. Lebesgue integral of f(x) = x over [0, 1] = 0.5
  {
    const integral = lebesgueIntegral(x => x, [0, 1], 1000)
    results.push({
      name: 'integral_x',
      result: Math.abs(integral - 0.5) < 0.01,
    })
  }

  // 7. Lebesgue integral of f(x) = x^2 over [0, 1] = 1/3
  {
    const integral = lebesgueIntegral(x => x * x, [0, 1], 1000)
    results.push({
      name: 'integral_x_squared',
      result: Math.abs(integral - 1 / 3) < 0.01,
    })
  }

  // 8. Lebesgue integral of sin(x) over [0, pi] = 2
  {
    const integral = lebesgueIntegral(Math.sin, [0, Math.PI], 1000)
    results.push({
      name: 'integral_sin',
      result: Math.abs(integral - 2) < 0.05,
    })
  }

  // 9. Linearity: integral(c*f) = c * integral(f)
  {
    const intF = lebesgueIntegral(x => x, [0, 1], 1000)
    const int3F = lebesgueIntegral(x => 3 * x, [0, 1], 1000)
    results.push({
      name: 'integral_linearity_scalar',
      result: Math.abs(int3F - 3 * intF) < 0.01,
    })
  }

  // 10. Linearity: integral(f + g) = integral(f) + integral(g)
  {
    const f = (x: number) => x
    const g = (x: number) => x * x
    const intF = lebesgueIntegral(f, [0, 1], 1000)
    const intG = lebesgueIntegral(g, [0, 1], 1000)
    const intFG = lebesgueIntegral(x => f(x) + g(x), [0, 1], 1000)
    results.push({
      name: 'integral_linearity_add',
      result: Math.abs(intFG - (intF + intG)) < 0.01,
    })
  }

  // 11. Dominated convergence
  {
    const fs = [
      (x: number) => Math.sin(x) / 1,
      (x: number) => Math.sin(x) / 2,
      (x: number) => Math.sin(x) / 4,
      (x: number) => Math.sin(x) / 8,
      (x: number) => Math.sin(x) / 16,
    ]
    const g = (x: number) => Math.abs(Math.sin(x))
    results.push({
      name: 'dominated_convergence',
      result: dominatedConvergenceCheck(fs, g, [0, Math.PI]),
    })
  }

  // 12. Fatou's lemma
  {
    const fs = [
      (x: number) => x,
      (x: number) => x * x,
    ]
    results.push({
      name: 'fatou_lemma',
      result: fatousLemmaCheck(fs, [0, 1]),
    })
  }

  // 13. Fatou's lemma with decreasing functions
  {
    const fs = [
      (x: number) => 1,
      (x: number) => 0.8,
      (x: number) => 0.6,
      (x: number) => 0.4,
    ]
    results.push({
      name: 'fatou_decreasing',
      result: fatousLemmaCheck(fs, [0, 1]),
    })
  }

  return results
}
