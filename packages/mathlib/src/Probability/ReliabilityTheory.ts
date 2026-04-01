/**
 * Reliability Theory: exponential and Weibull reliability,
 * series/parallel/k-out-of-n systems, MTBF, hazard rates.
 *
 * Inspired by mathlib4's Probability.* and reliability engineering theory.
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

export function createReliabilityTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ReliabilityFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('SystemReliability', eSort(lvlSucc(lvlZero)))
  env.axiom('HazardRate', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Basic Reliability Functions
// =============================================================================

/**
 * Exponential reliability function.
 * R(t) = exp(-lambda * t)
 *
 * @param lambda - failure rate (constant)
 * @param t - time
 */
export function exponentialReliability(lambda: number, t: number): number {
  return Math.exp(-lambda * t)
}

/**
 * Weibull reliability function.
 * R(t) = exp(-(t/eta)^beta)
 *
 * @param beta - shape parameter (beta > 0)
 * @param eta - scale parameter (eta > 0)
 * @param t - time
 */
export function weibullReliability(beta: number, eta: number, t: number): number {
  if (t < 0) return 1
  return Math.exp(-Math.pow(t / eta, beta))
}

/**
 * Series system reliability.
 * All n components must work.
 * R_series = product of individual reliabilities = R1 * R2 * ... * Rn
 */
export function seriesReliability(reliabilities: number[]): number {
  let R = 1
  for (const r of reliabilities) {
    R *= r
  }
  return R
}

/**
 * Parallel system reliability.
 * At least one of n components must work.
 * R_parallel = 1 - product of (1 - Ri) = 1 - (1-R1)*(1-R2)*...*(1-Rn)
 */
export function parallelReliability(reliabilities: number[]): number {
  let productFailures = 1
  for (const r of reliabilities) {
    productFailures *= (1 - r)
  }
  return 1 - productFailures
}

/**
 * k-out-of-n system reliability.
 * At least k out of n components must work for the system to function.
 * All components have the same individual reliability R.
 *
 * R_k/n = sum_{i=k}^{n} C(n, i) * R^i * (1-R)^{n-i}
 */
export function kOutOfNReliability(
  k: number,
  n: number,
  R: number
): number {
  let reliability = 0
  for (let i = k; i <= n; i++) {
    reliability += binomial(n, i) * Math.pow(R, i) * Math.pow(1 - R, n - i)
  }
  return reliability
}

/**
 * Compute binomial coefficient C(n, k).
 */
function binomial(n: number, k: number): number {
  if (k > n || k < 0) return 0
  if (k === 0 || k === n) return 1
  // Use the smaller of k and n-k for efficiency
  let kk = k
  if (k > n - k) kk = n - k
  let result = 1
  for (let i = 0; i < kk; i++) {
    result = result * (n - i) / (i + 1)
  }
  return result
}

/**
 * Mean Time Between Failures (MTBF) for exponential distribution.
 * MTBF = 1 / lambda
 *
 * For a series system of n exponential components:
 * MTBF = 1 / (sum of failure rates)
 */
export function mtbf(failureRates: number[]): number {
  const totalRate = failureRates.reduce((a, b) => a + b, 0)
  if (totalRate === 0) return Infinity
  return 1 / totalRate
}

/**
 * Compute the hazard rate (instantaneous failure rate) at time t.
 *
 * For exponential: h(t) = lambda (constant)
 * For Weibull: h(t) = (beta / eta) * (t / eta)^{beta - 1}
 *
 * We compute h(t) numerically from the reliability function:
 * h(t) = -d/dt [ln R(t)] = f(t) / R(t)
 *
 * This overload uses a provided reliability function.
 */
export function hazardRate(
  reliabilityFn: (t: number) => number,
  t: number,
  dt: number = 1e-6
): number {
  const R = reliabilityFn(t)
  if (R < 1e-15) return 0 // system already failed
  const Rplus = reliabilityFn(t + dt)
  // h(t) = -d/dt[ln R(t)] = -R'(t) / R(t)
  const dR = (Rplus - R) / dt
  return -dR / R
}

/**
 * Compute the overall system reliability at time t given component
 * failure rates and system configuration.
 *
 * Configuration is specified as a structure:
 * - 'series': all components must work
 * - 'parallel': at least one component must work
 * - 'k-of-n': at least k must work
 *
 * All components have exponential failure rates.
 */
export function systemReliability(
  failureRates: number[],
  t: number,
  config: 'series' | 'parallel' | { type: 'k-of-n'; k: number }
): number {
  const componentReliabilities = failureRates.map(lambda => exponentialReliability(lambda, t))

  if (config === 'series') {
    return seriesReliability(componentReliabilities)
  } else if (config === 'parallel') {
    return parallelReliability(componentReliabilities)
  } else {
    // k-of-n: all components assumed identical? No, we use general formula.
    // For identical reliabilities, use kOutOfNReliability.
    // For non-identical, we need the general computation.
    const n = failureRates.length
    const k = config.k
    return generalKOutOfNReliability(componentReliabilities, k, n)
  }
}

/**
 * General k-out-of-n reliability for non-identical components.
 * Uses inclusion-exclusion / dynamic programming approach.
 */
function generalKOutOfNReliability(
  reliabilities: number[],
  k: number,
  n: number
): number {
  // DP: dp[j] = probability of exactly j components working
  // dp[0] = 1 initially, then iterate through components
  const dp: number[] = new Array(n + 1).fill(0)
  dp[0] = 1

  for (let i = 0; i < n; i++) {
    const r = reliabilities[i]
    // Update in reverse to avoid overwriting
    for (let j = i + 1; j >= 1; j--) {
      dp[j] = dp[j] * (1 - r) + dp[j - 1] * r
    }
    dp[0] = dp[0] * (1 - r)
  }

  // Sum probabilities of k or more working
  let result = 0
  for (let j = k; j <= n; j++) {
    result += dp[j]
  }
  return result
}

// =============================================================================
// Theorems
// =============================================================================

export function runReliabilityTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Exponential reliability at t=0 is 1
  {
    const R = exponentialReliability(0.1, 0)
    results.push({
      name: 'exp_reliability_at_zero',
      result: Math.abs(R - 1) < 1e-10,
    })
  }

  // 2. Exponential reliability at t -> inf is 0
  {
    const R = exponentialReliability(0.1, 1000)
    results.push({
      name: 'exp_reliability_at_infinity',
      result: R < 1e-10,
    })
  }

  // 3. Exponential reliability decreases over time
  {
    const R1 = exponentialReliability(0.1, 1)
    const R2 = exponentialReliability(0.1, 2)
    const R3 = exponentialReliability(0.1, 3)
    results.push({
      name: 'exp_reliability_decreasing',
      result: R1 > R2 && R2 > R3,
    })
  }

  // 4. Weibull with beta=1 equals exponential with lambda=1/eta
  {
    const eta = 10
    const lambda = 1 / eta
    const t = 5
    const weibull = weibullReliability(1, eta, t)
    const exponential = exponentialReliability(lambda, t)
    results.push({
      name: 'weibull_beta1_equals_exponential',
      result: Math.abs(weibull - exponential) < 1e-10,
    })
  }

  // 5. Series reliability: all perfect -> 1
  {
    const R = seriesReliability([1, 1, 1])
    results.push({
      name: 'series_perfect',
      result: Math.abs(R - 1) < 1e-10,
    })
  }

  // 6. Series reliability: one failed -> 0
  {
    const R = seriesReliability([0.9, 0, 0.8])
    results.push({
      name: 'series_one_failed',
      result: Math.abs(R) < 1e-10,
    })
  }

  // 7. Series reliability: product
  {
    const R = seriesReliability([0.9, 0.8, 0.7])
    results.push({
      name: 'series_product',
      result: Math.abs(R - 0.504) < 1e-10,
    })
  }

  // 8. Parallel reliability: all failed -> 0
  {
    const R = parallelReliability([0, 0, 0])
    results.push({
      name: 'parallel_all_failed',
      result: Math.abs(R) < 1e-10,
    })
  }

  // 9. Parallel reliability: one perfect -> 1
  {
    const R = parallelReliability([0, 1, 0])
    results.push({
      name: 'parallel_one_perfect',
      result: Math.abs(R - 1) < 1e-10,
    })
  }

  // 10. Parallel reliability formula
  {
    const R = parallelReliability([0.9, 0.8])
    const expected = 1 - (1 - 0.9) * (1 - 0.8) // = 1 - 0.02 = 0.98
    results.push({
      name: 'parallel_formula',
      result: Math.abs(R - expected) < 1e-10,
    })
  }

  // 11. k-out-of-n: 1-out-of-n equals parallel
  {
    const R = kOutOfNReliability(1, 3, 0.8)
    const Rparallel = parallelReliability([0.8, 0.8, 0.8])
    results.push({
      name: 'kofn_1ofn_equals_parallel',
      result: Math.abs(R - Rparallel) < 1e-10,
    })
  }

  // 12. k-out-of-n: n-out-of-n equals series
  {
    const R = kOutOfNReliability(3, 3, 0.8)
    const Rseries = seriesReliability([0.8, 0.8, 0.8])
    results.push({
      name: 'kofn_nofn_equals_series',
      result: Math.abs(R - Rseries) < 1e-10,
    })
  }

  // 13. k-out-of-n: probabilities sum property
  {
    // P(k of n) for k=0..n should sum to 1
    let sum = 0
    for (let k = 0; k <= 3; k++) {
      sum += kOutOfNReliability(k, 3, 0.8) - kOutOfNReliability(k + 1, 3, 0.8)
    }
    // Actually: sum of all exact probabilities = 1
    // P(exactly i work) = C(3,i) * R^i * (1-R)^{3-i}
    let sumExact = 0
    for (let i = 0; i <= 3; i++) {
      sumExact += binomial(3, i) * Math.pow(0.8, i) * Math.pow(0.2, 3 - i)
    }
    results.push({
      name: 'kofn_probabilities_sum',
      result: Math.abs(sumExact - 1) < 1e-10,
    })
  }

  // 14. MTBF for single exponential
  {
    const m = mtbf([0.01])
    results.push({
      name: 'mtbf_single',
      result: Math.abs(m - 100) < 1e-10,
    })
  }

  // 15. MTBF for series system
  {
    const m = mtbf([0.01, 0.02, 0.03])
    results.push({
      name: 'mtbf_series',
      result: Math.abs(m - (1 / 0.06)) < 1e-10,
    })
  }

  // 16. Hazard rate for exponential is constant
  {
    const lambda = 0.1
    const h1 = hazardRate(t => exponentialReliability(lambda, t), 1)
    const h5 = hazardRate(t => exponentialReliability(lambda, t), 5)
    const h10 = hazardRate(t => exponentialReliability(lambda, t), 10)
    results.push({
      name: 'hazard_rate_exponential_constant',
      result: Math.abs(h1 - lambda) < 0.01 && Math.abs(h5 - lambda) < 0.01 && Math.abs(h10 - lambda) < 0.01,
    })
  }

  // 17. System reliability: series
  {
    const R = systemReliability([0.1, 0.2], 10, 'series')
    const expected = exponentialReliability(0.1, 10) * exponentialReliability(0.2, 10)
    results.push({
      name: 'system_reliability_series',
      result: Math.abs(R - expected) < 1e-10,
    })
  }

  // 18. System reliability: parallel
  {
    const R = systemReliability([0.1, 0.2], 10, 'parallel')
    const r1 = exponentialReliability(0.1, 10)
    const r2 = exponentialReliability(0.2, 10)
    const expected = 1 - (1 - r1) * (1 - r2)
    results.push({
      name: 'system_reliability_parallel',
      result: Math.abs(R - expected) < 1e-10,
    })
  }

  // 19. Weibull reliability at t=0 is 1
  {
    const R = weibullReliability(2, 10, 0)
    results.push({
      name: 'weibull_at_zero',
      result: Math.abs(R - 1) < 1e-10,
    })
  }

  // 20. Weibull reliability decreases for beta > 0
  {
    const R1 = weibullReliability(2, 10, 5)
    const R2 = weibullReliability(2, 10, 15)
    results.push({
      name: 'weibull_decreasing',
      result: R1 > R2,
    })
  }

  return results
}
