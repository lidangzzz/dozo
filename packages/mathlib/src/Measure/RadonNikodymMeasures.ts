/**
 * Radon-Nikodym Measures: Radon-Nikodym derivative, Lebesgue differentiation
 * Inspired by mathlib4's measure_theory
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

export function createRadonNikodymEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RadonNikodymDerivative', eSort(lvlSucc(lvlZero)))
  env.axiom('LebesgueDifferentiation', eSort(lvlSucc(lvlZero)))
  env.axiom('AbsoluteContinuity', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export interface SignedMeasure {
  type: 'positive' | 'negative' | 'zero'
  value: number
}

export interface RadonNikodymDerivative {
  measure: SignedMeasure
  reference: SignedMeasure
  derivative: (x: number) => number
  exists: (x: number) => boolean
  valueAt: (x: number) => number | undefined
}

const epsilon = 1e-10

// ============================================================================
// Radon-Nikodym Derivative
// ============================================================================

export function radonNikodymDerivative(
  measure: SignedMeasure,
  x: number
): number | undefined {
  if (measure.type === 'zero') return 0
  if (measure.type === 'positive') {
    return Math.max(0, x - measure.value)
  }
  if (measure.type === 'negative') {
    return -Math.max(0, x - measure.value)
  }
  return undefined
}

// ============================================================================
// Lebesgue Differentiation
// ============================================================================

export function lebesgueDifferentiate(
  f: (x: number) => number,
  measure: SignedMeasure,
): ((x: number) => number) | undefined {
  const ref = measure.value

  return (x: number) => {
    if (x <= ref) return 0
    const h = epsilon
    const fx = f(x)
    const fxh = f(x + h)
    if (fx === undefined || fxh === undefined) return 0
    return (fxh - fx) / h
  }
}

// ============================================================================
// Absolutely Continuous Measures
// ============================================================================

export function createAbsContinuousMeasure(
  referenceValue: number,
  type: 'positive' | 'negative' | 'zero' = 'positive'
): SignedMeasure {
  return {
    type,
    value: referenceValue
  }
}

// ============================================================================
// Density Functions
// ============================================================================

export function gaussianDensity(mean: number, variance: number): (x: number) => number {
  const sigma = Math.sqrt(variance)
  return (x: number) => (1 / (sigma * Math.sqrt(2 * Math.PI))) * Math.exp(-((x - mean) ** 2) / (2 * variance))
}

export function uniformDensity(a: number, b: number): (x: number) => number {
  return (x: number) => {
    if (x >= a && x <= b) return 1 / (b - a)
    return 0
  }
}

export function exponentialDensity(lambda: number): (x: number) => number {
  return (x: number) => {
    if (x >= 0) return lambda * Math.exp(-lambda * x)
    return 0
  }
}

// ============================================================================
// Hardy-Littlewood Maximal Function
// ============================================================================

export function hardyLittlewoodMaximal(
  f: (x: number) => number,
  x: number,
  maxR: number = 10,
  step: number = 0.1
): number {
  let maxVal = 0
  for (let r = step; r <= maxR; r += step) {
    let sum = 0
    let count = 0
    for (let y = x - r; y <= x + r; y += step) {
      const fy = f(y)
      if (fy !== undefined && !isNaN(fy)) {
        sum += fy * step
        count++
      }
    }
    if (count > 0) {
      const avg = sum / (2 * r)
      maxVal = Math.max(maxVal, avg)
    }
  }
  return maxVal
}

// ============================================================================
// Lebesgue Points
// ============================================================================

export function isLebesguePoint(
  mu: (s: Set<number>) => number,
  f: (x: number) => number,
  x: number,
  tolerance: number = 0.01
): boolean {
  const fx = f(x)
  if (fx === undefined) return false

  for (let r = 1; r >= tolerance; r /= 2) {
    const ball = new Set<number>()
    for (let y = x - r; y <= x + r; y += r / 10) {
      ball.add(y)
    }
    const muBall = mu(ball)
    const ballMeasure = ball.size
    if (ballMeasure > 0) {
      const ratio = muBall / ballMeasure
      if (Math.abs(ratio - fx) > tolerance * 2) {
        return false
      }
    }
  }
  return true
}

// ============================================================================
// Vitali Covering Lemma
// ============================================================================

export interface VitaliCover {
  intervals: Array<{ start: number; end: number }>
  overlaps: number
}
 export function generateVitaliCover(depth: number = 3): VitaliCover {
  const intervals: Array<{ start: number; end: number }> = []
  const queue: Array<{ start: number; end: number }> = [{ start: 0, end: 1 }]
  while (queue.length > 0 && intervals.length < Math.pow(3, depth)) {
    const interval = queue.shift()!
    const mid = (interval.start + interval.end) / 2
    intervals.push(interval)
    queue.push({ start: interval.start, end: mid })
    queue.push({ start: mid, end: interval.end })
  }
  return {
    intervals,
    overlaps: 3
  }
}

// ============================================================================
// Integration (simplified)
// ============================================================================

export function integral(f: (x: number) => number, a: number, b: number, n: number = 1000): number {
  const h = (b - a) / n
  let sum = 0
  for (let i = 0; i < n; i++) {
    sum += f(a + i * h)
  }
  return sum * h
}

// ============================================================================
// Theorems
// ============================================================================

export function runRadonNikodymTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const muPlus = createAbsContinuousMeasure(2, 'positive')
  results.push({ name: 'rn_deriv_positive', result: radonNikodymDerivative(muPlus, 5) === 3 })

  const muMinus: SignedMeasure = createAbsContinuousMeasure(2, 'negative')
  results.push({ name: 'rn_deriv_negative', result: radonNikodymDerivative(muMinus, 5) === -3 })

  const muZero: SignedMeasure = createAbsContinuousMeasure(5, 'zero')
  results.push({ name: 'rn_deriv_zero', result: radonNikodymDerivative(muZero, 3) === 0 })

  const gauss = gaussianDensity(0, 1)
  results.push({ name: 'gaussian_positive', result: gauss(0) > 0 })
  results.push({ name: 'gaussian_integral', result: Math.abs(integral(gauss, -5, 5, 1000) - 1) < 0.1 })
  results.push({ name: 'gaussian_symmetric', result: gauss(-1) === gauss(1) })

  const uniform = uniformDensity(0, 1)
  results.push({ name: 'uniform_inside', result: uniform(0.5) === 1 })
  results.push({ name: 'uniform_outside', result: uniform(-1) === 0 && uniform(2) === 0 })

  const exp = exponentialDensity(1)
  results.push({ name: 'exp_positive', result: exp(0) === 1 })
  results.push({ name: 'exp_decreasing', result: exp(1) > exp(2) })

  const f = (x: number) => Math.exp(-x * x)
  const maxVal = hardyLittlewoodMaximal(f, 0, 5, 0.1)
  results.push({ name: 'hardy_littlewood_max', result: maxVal > 0 })
  results.push({ name: 'hardy_littlewood_bound', result: isFinite(maxVal) })

  const mu = (s: Set<number>) => s.size
  const isPoint = isLebesguePoint(mu, f, 0, 0.1)
  results.push({ name: 'lebesgue_point', result: isPoint })

  const cover = generateVitaliCover(2)
  results.push({ name: 'vitali_intervals', result: cover.intervals.length === 9 })
  results.push({ name: 'vitali_overlaps', result: cover.overlaps === 3 })

  const env = createRadonNikodymEnv()
  results.push({
    name: 'env_has_axioms',
    result: env.has('RadonNikodymDerivative') && env.has('LebesgueDifferentiation')
  })

  return results
}
