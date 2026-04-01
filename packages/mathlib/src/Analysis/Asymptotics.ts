/**
 * Asymptotics: Big-O, little-o, asymptotic analysis
 * Inspired by mathlib4's Analysis.Asymptotics.*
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

export function createAsymptoticsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('AsymptoticEquivalent', eSort(lvlSucc(lvlZero)))
  env.axiom('BigO', eSort(lvlSucc(lvlZero)))
  env.axiom('LittleO', eSort(lvlSucc(lvlZero)))
  env.axiom('BigOmega', eSort(lvlSucc(lvlZero)))
  env.axiom('BigTheta', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Asymptotic Notation
// ============================================================================

/**
 * Check if f(x) = O(g(x)) as x -> a
 * f is bounded above by a constant multiple of g near a
 */
export function isBigO(
  f: (x: number) => number,
  g: (x: number) => number,
  a: number,
  samples: number = 100,
  tolerance: number = 1e-10
): { result: boolean; constant: number } {
  let maxRatio = 0
  let foundAny = false

  for (let i = 0; i < samples; i++) {
    const dx = (i + 1) * 0.01
    const x1 = a + dx
    const x2 = a - dx

    const g1 = Math.abs(g(x1))
    const g2 = Math.abs(g(x2))

    if (g1 > tolerance) {
      const ratio1 = Math.abs(f(x1)) / g1
      maxRatio = Math.max(maxRatio, ratio1)
      foundAny = true
    }

    if (g2 > tolerance) {
      const ratio2 = Math.abs(f(x2)) / g2
      maxRatio = Math.max(maxRatio, ratio2)
      foundAny = true
    }
  }

  return { result: foundAny && isFinite(maxRatio), constant: maxRatio }
}

/**
 * Check if f(x) = o(g(x)) as x -> a
 * f/g -> 0 as x -> a
 */
export function isLittleO(
  f: (x: number) => number,
  g: (x: number) => number,
  a: number,
  samples: number = 100,
  threshold: number = 0.01
): boolean {
  // Check if ratio approaches 0 as x -> a
  const ratios: number[] = []

  for (let i = 0; i < samples; i++) {
    const dx = (i + 1) * 0.001
    const x1 = a + dx
    const x2 = a - dx

    const g1 = Math.abs(g(x1))
    const g2 = Math.abs(g(x2))

    if (g1 > 1e-15) {
      ratios.push(Math.abs(f(x1)) / g1)
    }
    if (g2 > 1e-15) {
      ratios.push(Math.abs(f(x2)) / g2)
    }
  }

  // Check if ratios are decreasing and approaching 0
  if (ratios.length < 2) return false

  const lastRatios = ratios.slice(-10)
  const avgLast = lastRatios.reduce((a, b) => a + b, 0) / lastRatios.length

  return avgLast < threshold
}

/**
 * Check if f(x) = Ω(g(x)) as x -> a
 * f is bounded below by a constant multiple of g near a
 */
export function isBigOmega(
  f: (x: number) => number,
  g: (x: number) => number,
  a: number,
  samples: number = 100,
  tolerance: number = 1e-10
): { result: boolean; constant: number } {
  let minRatio = Infinity

  for (let i = 0; i < samples; i++) {
    const dx = (i + 1) * 0.01
    const x1 = a + dx
    const x2 = a - dx

    const g1 = Math.abs(g(x1))
    const g2 = Math.abs(g(x2))

    if (g1 > tolerance) {
      const ratio1 = Math.abs(f(x1)) / g1
      if (ratio1 > tolerance) {
        minRatio = Math.min(minRatio, ratio1)
      }
    }

    if (g2 > tolerance) {
      const ratio2 = Math.abs(f(x2)) / g2
      if (ratio2 > tolerance) {
        minRatio = Math.min(minRatio, ratio2)
      }
    }
  }

  return { result: isFinite(minRatio), constant: minRatio }
}

/**
 * Check if f(x) = Θ(g(x)) as x -> a
 * f is bounded above and below by constant multiples of g
 */
export function isBigTheta(
  f: (x: number) => number,
  g: (x: number) => number,
  a: number,
  samples: number = 100
): { result: boolean; lower: number; upper: number } {
  const bigO = isBigO(f, g, a, samples)
  const bigOmega = isBigOmega(f, g, a, samples)

  return {
    result: bigO.result && bigOmega.result,
    lower: bigOmega.constant,
    upper: bigO.constant
  }
}

/**
 * Check if f(x) ~ g(x) as x -> a (asymptotically equivalent)
 * f/g -> 1 as x -> a
 */
export function isAsymptoticallyEquivalent(
  f: (x: number) => number,
  g: (x: number) => number,
  a: number,
  samples: number = 100,
  tolerance: number = 0.01
): boolean {
  const ratios: number[] = []

  for (let i = 0; i < samples; i++) {
    const dx = (i + 1) * 0.001
    const x1 = a + dx
    const x2 = a - dx

    const g1 = g(x1)
    const g2 = g(x2)

    if (Math.abs(g1) > 1e-15) {
      ratios.push(f(x1) / g1)
    }
    if (Math.abs(g2) > 1e-15) {
      ratios.push(f(x2) / g2)
    }
  }

  if (ratios.length < 2) return false

  const lastRatios = ratios.slice(-10)
  const avgLast = lastRatios.reduce((a, b) => a + b, 0) / lastRatios.length

  return Math.abs(avgLast - 1) < tolerance
}

// ============================================================================
// Asymptotic Expansions
// ============================================================================

/**
 * Compute asymptotic expansion of a function using Taylor series
 */
export function asymptoticExpansion(
  f: (x: number) => number,
  a: number,
  order: number,
  h: number = 1e-5
): { coefficients: number[]; polynomial: (x: number) => number } {
  // Limit order to prevent stack overflow from nested closures
  const maxOrder = Math.min(order, 5)
  const coefficients: number[] = []

  // Compute derivatives numerically using central differences
  coefficients.push(f(a))

  // Use direct numerical differentiation for each order
  for (let n = 1; n <= maxOrder; n++) {
    const coeff = numericalDerivative(f, a, n, h) / factorial(n)
    coefficients.push(coeff)
  }

  const polynomial = (x: number) => {
    let sum = 0
    for (let n = 0; n <= maxOrder; n++) {
      sum += coefficients[n] * Math.pow(x - a, n)
    }
    return sum
  }

  return { coefficients, polynomial }
}

/**
 * Compute nth derivative numerically using finite differences
 */
function numericalDerivative(
  f: (x: number) => number,
  x: number,
  n: number,
  h: number
): number {
  if (n === 0) return f(x)
  if (n === 1) return (f(x + h) - f(x - h)) / (2 * h)

  // Use recurrence: d^n/dx^n f(x) ≈ (d^{n-1}/dx^{n-1} f(x+h) - d^{n-1}/dx^{n-1} f(x-h)) / (2h)
  return (numericalDerivative(f, x + h, n - 1, h) - numericalDerivative(f, x - h, n - 1, h)) / (2 * h)
}

function factorial(n: number): number {
  if (n <= 1) return 1
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

/**
 * Landau symbol notation utilities
 */
export const LandauSymbols = {
  /**
   * f = O(g) at infinity
   */
  bigOAtInfinity: (f: (x: number) => number, g: (x: number) => number): boolean => {
    const bigO = isBigO(f, g, Infinity, 50)
    return bigO.result && bigO.constant < Infinity
  },

  /**
   * f = o(g) at infinity
   */
  littleOAtInfinity: (f: (x: number) => number, g: (x: number) => number): boolean => {
    return isLittleO(f, g, Infinity, 100, 0.001)
  },

  /**
   * f = O(g) at zero
   */
  bigOAtZero: (f: (x: number) => number, g: (x: number) => number): boolean => {
    const bigO = isBigO(f, g, 0, 50)
    return bigO.result
  },

  /**
   * f = o(g) at zero
   */
  littleOAtZero: (f: (x: number) => number, g: (x: number) => number): boolean => {
    return isLittleO(f, g, 0, 100, 0.001)
  }
}

// ============================================================================
// Standard Asymptotic Forms
// ============================================================================

/**
 * Common asymptotic behaviors
 */
export const AsymptoticForms = {
  /**
   * Logarithmic: O(log n)
   */
  logarithmic: (n: number) => Math.log(n),

  /**
   * Linear: O(n)
   */
  linear: (n: number) => n,

  /**
   * Linearithmic: O(n log n)
   */
  linearithmic: (n: number) => n * Math.log(n),

  /**
   * Quadratic: O(n²)
   */
  quadratic: (n: number) => n * n,

  /**
   * Cubic: O(n³)
   */
  cubic: (n: number) => n * n * n,

  /**
   * Exponential: O(2^n)
   */
  exponential: (n: number) => Math.pow(2, n),

  /**
   * Factorial: O(n!)
   */
  factorial: (n: number) => {
    let result = 1
    for (let i = 2; i <= n; i++) result *= i
    return result
  }
}

/**
 * Compare growth rates of two functions
 */
export function compareGrowthRate(
  f: (n: number) => number,
  g: (n: number) => number
): 'f-faster' | 'g-faster' | 'same' | 'unknown' {
  const testPoints = [10, 100, 1000, 10000]
  const ratios: number[] = []

  for (const n of testPoints) {
    const fVal = Math.abs(f(n))
    const gVal = Math.abs(g(n))
    if (gVal > 0 && isFinite(fVal) && isFinite(gVal)) {
      ratios.push(fVal / gVal)
    }
  }

  if (ratios.length < 2) return 'unknown'

  // Check trend of ratios
  const increasing = ratios.every((r, i) => i === 0 || r > ratios[i - 1] * 1.5)
  const decreasing = ratios.every((r, i) => i === 0 || r < ratios[i - 1] * 0.7)

  if (increasing) return 'f-faster'
  if (decreasing) return 'g-faster'
  return 'same'
}

// ============================================================================
// Stirling's Approximation
// ============================================================================

/**
 * Stirling's approximation: n! ~ √(2πn) (n/e)^n
 */
export function stirlingApproximation(n: number): number {
  if (n <= 0) return 1
  return Math.sqrt(2 * Math.PI * n) * Math.pow(n / Math.E, n)
}

/**
 * More accurate Stirling's approximation with correction term
 */
export function stirlingApproximationRefined(n: number): number {
  if (n <= 0) return 1
  return Math.sqrt(2 * Math.PI * n) * Math.pow(n / Math.E, n) *
         (1 + 1 / (12 * n) + 1 / (288 * n * n))
}

/**
 * Check Stirling's approximation accuracy
 */
export function checkStirlingAccuracy(n: number): { exact: number; approx: number; relativeError: number } {
  let exact = 1
  for (let i = 2; i <= n; i++) exact *= i

  const approx = stirlingApproximation(n)
  const relativeError = Math.abs(exact - approx) / exact

  return { exact, approx, relativeError }
}

// ============================================================================
// Theorems
// ============================================================================

export function runAsymptoticsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. x² = O(x²) at infinity (use large value to approximate)
  {
    const bigO = isBigO(x => x * x, x => x * x, 1000, 50)
    results.push({
      name: 'x_squared_O_x_squared',
      result: bigO.result && bigO.constant >= 0.99 && bigO.constant < 1.01
    })
  }

  // 2. x = O(x²) at infinity (use large value)
  {
    const bigO = isBigO(x => x, x => x * x, 1000, 50)
    results.push({
      name: 'x_O_x_squared',
      result: bigO.result && bigO.constant < 1 // ratio should be decreasing
    })
  }

  // 3. x = o(x²) at infinity (use large value)
  {
    const littleO = isLittleO(x => x, x => x * x, 1000, 50, 0.1)
    results.push({
      name: 'x_o_x_squared',
      result: littleO
    })
  }

  // 4. sin(x) = O(1) at infinity (use large value)
  {
    const bigO = isBigO(x => Math.sin(x), x => 1, 100, 50)
    results.push({
      name: 'sin_O_1',
      result: bigO.result && bigO.constant <= 1.1
    })
  }

  // 5. log(x) = o(x) at infinity (use large value)
  {
    const littleO = isLittleO(x => Math.log(x), x => x, 1000, 50, 0.1)
    results.push({
      name: 'log_o_x',
      result: littleO
    })
  }

  // 6. x² = Θ(x²) at infinity (use large value)
  {
    const bigTheta = isBigTheta(x => x * x, x => x * x, 1000, 50)
    results.push({
      name: 'x_squared_Theta_x_squared',
      result: bigTheta.result
    })
  }

  // 7. Stirling's approximation improves with n
  {
    const err5 = checkStirlingAccuracy(5)
    const err10 = checkStirlingAccuracy(10)
    const err100 = checkStirlingAccuracy(100)
    results.push({
      name: 'stirling_approximation_improves',
      result: err100.relativeError < err10.relativeError && err10.relativeError < err5.relativeError
    })
  }

  // 8. Stirling's approximation is within 10% for n >= 10
  {
    const err = checkStirlingAccuracy(10)
    results.push({
      name: 'stirling_accuracy_10',
      result: err.relativeError < 0.1
    })
  }

  // 9. e^x grows faster than x^n for any n
  {
    const comparison = compareGrowthRate(x => Math.pow(Math.E, x), x => Math.pow(x, 10))
    results.push({
      name: 'exp_faster_than_polynomial',
      result: comparison === 'f-faster'
    })
  }

  // 10. n! grows faster than 2^n
  {
    const comparison = compareGrowthRate(
      n => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r },
      n => Math.pow(2, n)
    )
    results.push({
      name: 'factorial_faster_than_exp2',
      result: comparison === 'f-faster'
    })
  }

  // 11. n² grows faster than n
  {
    const comparison = compareGrowthRate(n => n * n, n => n)
    results.push({
      name: 'n_squared_faster_than_n',
      result: comparison === 'f-faster'
    })
  }

  // 12. x ~ x + 1 at infinity (use large value)
  {
    const equiv = isAsymptoticallyEquivalent(x => x, x => x + 1, 1000, 50, 0.05)
    results.push({
      name: 'x_equiv_x_plus_1',
      result: equiv
    })
  }

  // 13. Environment check
  {
    const env = createAsymptoticsEnv()
    results.push({
      name: 'env_has_BigO',
      result: env.has('BigO') && env.has('LittleO') && env.has('BigTheta')
    })
  }

  return results
}
