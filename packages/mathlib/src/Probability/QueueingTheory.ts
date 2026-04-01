/**
 * Queueing Theory: M/M/1, M/M/1/K, M/M/s queues,
 * Erlang B and C formulas, Little's Law.
 *
 * Inspired by mathlib4's Probability.* and operations research theory.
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

export function createQueueingTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('QueueingSystem', eSort(lvlSucc(lvlZero)))
  env.axiom('SteadyStateDistribution', eSort(lvlSucc(lvlZero)))
  env.axiom('LittleLaw', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Factorial helper
// =============================================================================

function factorial(n: number): number {
  let result = 1
  for (let i = 2; i <= n; i++) {
    result *= i
  }
  return result
}

// =============================================================================
// M/M/1 Queue
// =============================================================================

/**
 * M/M/1 steady-state probabilities.
 * lambda = arrival rate, mu = service rate.
 * rho = lambda / mu (utilization).
 *
 * p_n = (1 - rho) * rho^n  for rho < 1
 *
 * Returns an array of probabilities [p_0, p_1, ..., p_maxN].
 */
export function mm1SteadyState(
  lambda: number,
  mu: number,
  maxN: number = 20
): number[] {
  const rho = lambda / mu
  if (rho >= 1) {
    throw new Error('M/M/1 requires rho = lambda/mu < 1 for stability')
  }
  const probs: number[] = []
  for (let n = 0; n <= maxN; n++) {
    probs.push((1 - rho) * Math.pow(rho, n))
  }
  return probs
}

/**
 * M/M/1 mean queue length (number in system, including service).
 * L = rho / (1 - rho)
 */
export function mm1MeanQueueLength(lambda: number, mu: number): number {
  const rho = lambda / mu
  if (rho >= 1) {
    throw new Error('M/M/1 requires rho < 1 for stability')
  }
  return rho / (1 - rho)
}

/**
 * M/M/1 mean wait time in system (sojourn time).
 * W = 1 / (mu - lambda)
 */
export function mm1MeanWaitTime(lambda: number, mu: number): number {
  if (lambda >= mu) {
    throw new Error('M/M/1 requires lambda < mu for stability')
  }
  return 1 / (mu - lambda)
}

/**
 * M/M/1 server utilization.
 * rho = lambda / mu
 */
export function mm1Utilization(lambda: number, mu: number): number {
  return lambda / mu
}

// =============================================================================
// M/M/1/K Queue (finite capacity)
// =============================================================================

/**
 * M/M/1/K steady-state probabilities.
 * System has capacity K (max K customers, including one in service).
 * Arrivals when system is full are lost.
 *
 * p_n = rho^n * (1 - rho) / (1 - rho^{K+1})  for rho != 1
 * p_n = 1 / (K + 1)                            for rho == 1
 */
export function mm1kSteadyState(
  lambda: number,
  mu: number,
  K: number
): number[] {
  const rho = lambda / mu
  const probs: number[] = []

  if (Math.abs(rho - 1) < 1e-12) {
    // rho == 1
    for (let n = 0; n <= K; n++) {
      probs.push(1 / (K + 1))
    }
  } else {
    // rho != 1
    const denom = 1 - Math.pow(rho, K + 1)
    for (let n = 0; n <= K; n++) {
      probs.push(Math.pow(rho, n) * (1 - rho) / denom)
    }
  }

  return probs
}

// =============================================================================
// Erlang Formulas
// =============================================================================

/**
 * Erlang B formula (blocking probability for M/M/s/s loss system).
 * B(s, a) = (a^s / s!) / sum_{k=0}^{s} (a^k / k!)
 *
 * where a = lambda / mu = offered load in Erlangs, s = number of servers.
 */
export function erlangB(a: number, s: number): number {
  // Use iterative computation to avoid large factorials
  // B(s, a) = 1 / (1 + sum_{k=1}^{s} (s! / k!) * (1/a)^{s-k})
  // Better: compute incrementally
  let sum = 0
  for (let k = 0; k <= s; k++) {
    sum += Math.pow(a, k) / factorial(k)
  }
  return (Math.pow(a, s) / factorial(s)) / sum
}

/**
 * Erlang C formula (probability of waiting for M/M/s queue).
 * C(s, a) = (a^s / (s! * (1 - rho))) / (sum_{k=0}^{s-1} a^k/k! + a^s/(s!*(1-rho)))
 *
 * where a = lambda / mu, s = number of servers, rho = a/s < 1.
 */
export function erlangC(a: number, s: number): number {
  const rho = a / s
  if (rho >= 1) {
    throw new Error('Erlang C requires rho = a/s < 1 for stability')
  }

  // Compute sum_{k=0}^{s-1} a^k/k!
  let sum = 0
  for (let k = 0; k <= s - 1; k++) {
    sum += Math.pow(a, k) / factorial(k)
  }

  // Last term: a^s / (s! * (1 - rho))
  const lastTerm = Math.pow(a, s) / (factorial(s) * (1 - rho))

  return lastTerm / (sum + lastTerm)
}

// =============================================================================
// Little's Law
// =============================================================================

/**
 * Little's Law: L = lambda * W
 *
 * Given any two of the three quantities, compute the third.
 * - L: long-term average number of customers in the system
 * - lambda: long-term average arrival rate
 * - W: long-term average time a customer spends in the system
 */
export function littleLaw(
  L?: number,
  lambda?: number,
  W?: number
): number {
  const defined = [L, lambda, W].filter(v => v !== undefined).length
  if (defined !== 2) {
    throw new Error('Little\'s Law requires exactly 2 of L, lambda, W to be defined')
  }

  if (L === undefined) {
    // L = lambda * W
    return lambda! * W!
  } else if (lambda === undefined) {
    // lambda = L / W
    return L / W!
  } else {
    // W = L / lambda
    return L / lambda
  }
}

// =============================================================================
// M/M/s Queue (multi-server)
// =============================================================================

/**
 * M/M/s steady-state probabilities.
 * s servers, each with service rate mu, arrival rate lambda.
 * rho = lambda / (s * mu) must be < 1.
 *
 * p_0 = 1 / (sum_{k=0}^{s-1} (a^k/k!) + a^s / (s! * (1-rho)))
 * p_n = a^n / n! * p_0                  for n < s
 * p_n = a^n / (s! * s^{n-s}) * p_0      for n >= s
 *
 * where a = lambda / mu (offered load).
 */
export function mmsSteadyState(
  lambda: number,
  mu: number,
  s: number,
  maxN: number = 20
): number[] {
  const a = lambda / mu
  const rho = a / s
  if (rho >= 1) {
    throw new Error('M/M/s requires rho = lambda/(s*mu) < 1 for stability')
  }

  // Compute p_0
  let sumPart = 0
  for (let k = 0; k <= s - 1; k++) {
    sumPart += Math.pow(a, k) / factorial(k)
  }
  const lastTerm = Math.pow(a, s) / (factorial(s) * (1 - rho))
  const p0 = 1 / (sumPart + lastTerm)

  const probs: number[] = []
  for (let n = 0; n <= maxN; n++) {
    if (n < s) {
      probs.push(Math.pow(a, n) / factorial(n) * p0)
    } else {
      probs.push(Math.pow(a, n) / (factorial(s) * Math.pow(s, n - s)) * p0)
    }
  }

  return probs
}

// =============================================================================
// Theorems
// =============================================================================

export function runQueueingTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. M/M/1 steady-state probabilities sum to 1
  {
    const probs = mm1SteadyState(2, 5, 30)
    const total = probs.reduce((a, b) => a + b, 0)
    results.push({
      name: 'mm1_probs_sum_to_1',
      result: Math.abs(total - 1) < 1e-10,
    })
  }

  // 2. M/M/1 p_0 = 1 - rho
  {
    const lambda = 3, mu = 5
    const rho = lambda / mu
    const probs = mm1SteadyState(lambda, mu, 30)
    results.push({
      name: 'mm1_p0_equals_1_minus_rho',
      result: Math.abs(probs[0] - (1 - rho)) < 1e-10,
    })
  }

  // 3. M/M/1 mean queue length matches formula
  {
    const lambda = 3, mu = 5
    const rho = lambda / mu
    const L = mm1MeanQueueLength(lambda, mu)
    const expected = rho / (1 - rho)
    results.push({
      name: 'mm1_mean_queue_length',
      result: Math.abs(L - expected) < 1e-10,
    })
  }

  // 4. M/M/1 mean wait time
  {
    const lambda = 2, mu = 5
    const W = mm1MeanWaitTime(lambda, mu)
    const expected = 1 / (mu - lambda)
    results.push({
      name: 'mm1_mean_wait_time',
      result: Math.abs(W - expected) < 1e-10,
    })
  }

  // 5. M/M/1 utilization
  {
    const lambda = 3, mu = 5
    const rho = mm1Utilization(lambda, mu)
    results.push({
      name: 'mm1_utilization',
      result: Math.abs(rho - 0.6) < 1e-10,
    })
  }

  // 6. M/M/1/K probabilities sum to 1
  {
    const probs = mm1kSteadyState(2, 3, 5)
    const total = probs.reduce((a, b) => a + b, 0)
    results.push({
      name: 'mm1k_probs_sum_to_1',
      result: Math.abs(total - 1) < 1e-10,
    })
  }

  // 7. M/M/1/K with rho = 1 gives uniform
  {
    const probs = mm1kSteadyState(3, 3, 4)
    const uniform = 1 / 5
    const allUniform = probs.every(p => Math.abs(p - uniform) < 1e-10)
    results.push({
      name: 'mm1k_rho1_uniform',
      result: allUniform,
    })
  }

  // 8. Erlang B is between 0 and 1
  {
    const B = erlangB(2, 3)
    results.push({
      name: 'erlang_b_range',
      result: B >= 0 && B <= 1,
    })
  }

  // 9. Erlang B with zero load is 0
  {
    const B = erlangB(0, 3)
    results.push({
      name: 'erlang_b_zero_load',
      result: Math.abs(B) < 1e-10,
    })
  }

  // 10. Erlang C is between 0 and 1
  {
    const C = erlangC(2, 3)
    results.push({
      name: 'erlang_c_range',
      result: C >= 0 && C <= 1,
    })
  }

  // 11. Little's Law: L = lambda * W
  {
    const lambda = 3, W = 2
    const L = littleLaw(undefined, lambda, W)
    results.push({
      name: 'little_law_L',
      result: Math.abs(L - 6) < 1e-10,
    })
  }

  // 12. Little's Law: lambda = L / W
  {
    const L = 6, W = 2
    const lambda = littleLaw(L, undefined, W)
    results.push({
      name: 'little_law_lambda',
      result: Math.abs(lambda - 3) < 1e-10,
    })
  }

  // 13. Little's Law: W = L / lambda
  {
    const L = 6, lambda = 3
    const W = littleLaw(L, lambda, undefined)
    results.push({
      name: 'little_law_W',
      result: Math.abs(W - 2) < 1e-10,
    })
  }

  // 14. M/M/s probabilities sum to ~1
  {
    const probs = mmsSteadyState(3, 5, 2, 30)
    const total = probs.reduce((a, b) => a + b, 0)
    results.push({
      name: 'mms_probs_sum_to_1',
      result: Math.abs(total - 1) < 1e-10,
    })
  }

  // 15. M/M/s with s=1 matches M/M/1
  {
    const lambda = 2, mu = 5
    const mm1Probs = mm1SteadyState(lambda, mu, 10)
    const mmsProbs = mmsSteadyState(lambda, mu, 1, 10)
    let match = true
    for (let i = 0; i <= 10; i++) {
      if (Math.abs(mm1Probs[i] - mmsProbs[i]) > 1e-10) {
        match = false
        break
      }
    }
    results.push({
      name: 'mms_s1_matches_mm1',
      result: match,
    })
  }

  // 16. M/M/1 Little's Law consistency
  {
    const lambda = 2, mu = 5
    const L = mm1MeanQueueLength(lambda, mu)
    const W = mm1MeanWaitTime(lambda, mu)
    // Little's Law: L = lambda * W
    results.push({
      name: 'mm1_little_law_consistency',
      result: Math.abs(L - lambda * W) < 1e-10,
    })
  }

  return results
}
