/**
 * Probability Measure: probability spaces, expectation, variance, moments,
 * characteristic functions, Markov/Chebyshev inequalities
 * Inspired by mathlib4's Probability.*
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

export function createProbabilityMeasureEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ProbabilitySpace', eSort(lvlSucc(lvlZero)))
  env.axiom('RandomVariable', eSort(lvlSucc(lvlZero)))
  env.axiom('Distribution', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Expectation (Expected Value)
// =============================================================================

/**
 * Compute the expected value E[X] for a discrete random variable.
 * values[i] = value of X, probs[i] = P(X = values[i])
 */
export function expectation(values: number[], probs: number[]): number {
  let sum = 0
  for (let i = 0; i < values.length; i++) {
    sum += values[i] * probs[i]
  }
  return sum
}

// =============================================================================
// Variance
// =============================================================================

/**
 * Compute the variance Var(X) = E[(X - E[X])^2] = E[X^2] - (E[X])^2
 */
export function variance(values: number[], probs: number[]): number {
  const mu = expectation(values, probs)
  let sum = 0
  for (let i = 0; i < values.length; i++) {
    const diff = values[i] - mu
    sum += diff * diff * probs[i]
  }
  return sum
}

// =============================================================================
// Standard Deviation
// =============================================================================

/**
 * Compute the standard deviation sigma = sqrt(Var(X))
 */
export function standardDeviation(values: number[], probs: number[]): number {
  return Math.sqrt(variance(values, probs))
}

// =============================================================================
// Covariance
// =============================================================================

/**
 * Compute the covariance Cov(X, Y) = E[XY] - E[X]E[Y]
 * x and y are the values of the two random variables (paired by index).
 * probs is the joint probability distribution (assuming same events).
 */
export function covariance(x: number[], y: number[], probs: number[]): number {
  const muX = expectation(x, probs)
  const muY = expectation(y, probs)
  let sum = 0
  for (let i = 0; i < x.length; i++) {
    sum += x[i] * y[i] * probs[i]
  }
  return sum - muX * muY
}

// =============================================================================
// Correlation
// =============================================================================

/**
 * Compute the Pearson correlation coefficient:
 * rho(X, Y) = Cov(X, Y) / (sigma_X * sigma_Y)
 */
export function correlation(x: number[], y: number[], probs: number[]): number {
  const cov = covariance(x, y, probs)
  const sigmaX = standardDeviation(x, probs)
  const sigmaY = standardDeviation(y, probs)
  if (Math.abs(sigmaX) < 1e-15 || Math.abs(sigmaY) < 1e-15) return 0
  return cov / (sigmaX * sigmaY)
}

// =============================================================================
// Moments
// =============================================================================

/**
 * Compute the k-th raw moment E[X^k].
 */
export function moment(values: number[], probs: number[], k: number): number {
  let sum = 0
  for (let i = 0; i < values.length; i++) {
    sum += Math.pow(values[i], k) * probs[i]
  }
  return sum
}

// =============================================================================
// Moment Generating Function
// =============================================================================

/**
 * Evaluate the moment generating function M_X(t) = E[e^{tX}].
 */
export function momentGeneratingFunction(values: number[], probs: number[], t: number): number {
  let sum = 0
  for (let i = 0; i < values.length; i++) {
    sum += Math.exp(t * values[i]) * probs[i]
  }
  return sum
}

// =============================================================================
// Markov Inequality
// =============================================================================

/**
 * Verify Markov's inequality: P(X >= a) <= E[X] / a for X >= 0 and a > 0.
 * Returns true if the inequality holds.
 */
export function markovInequality(values: number[], probs: number[], a: number): boolean {
  if (a <= 0) return true

  // Compute P(X >= a)
  let probGeqA = 0
  for (let i = 0; i < values.length; i++) {
    if (values[i] >= a) probGeqA += probs[i]
  }

  const mu = expectation(values, probs)
  return probGeqA <= mu / a + 1e-10
}

// =============================================================================
// Chebyshev Inequality
// =============================================================================

/**
 * Verify Chebyshev's inequality: P(|X - mu| >= k*sigma) <= 1/k^2.
 * Returns true if the inequality holds.
 */
export function chebyshevInequality(values: number[], probs: number[], k: number): boolean {
  if (k <= 0) return true

  const mu = expectation(values, probs)
  const sigma = standardDeviation(values, probs)
  if (sigma < 1e-15) return true

  // Compute P(|X - mu| >= k*sigma)
  let probFar = 0
  for (let i = 0; i < values.length; i++) {
    if (Math.abs(values[i] - mu) >= k * sigma - 1e-10) {
      probFar += probs[i]
    }
  }

  return probFar <= 1 / (k * k) + 1e-10
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runProbabilityMeasureTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Fair coin: values = [0, 1], probs = [0.5, 0.5]
  const coinVals = [0, 1]
  const coinProbs = [0.5, 0.5]

  // Fair die: values = [1,2,3,4,5,6], probs = [1/6, 1/6, 1/6, 1/6, 1/6, 1/6]
  const dieVals = [1, 2, 3, 4, 5, 6]
  const dieProbs = [1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

  // 1. Expectation of fair coin
  results.push({
    name: 'expectation_coin',
    result: Math.abs(expectation(coinVals, coinProbs) - 0.5) < 1e-10,
  })

  // 2. Expectation of fair die = 3.5
  results.push({
    name: 'expectation_die',
    result: Math.abs(expectation(dieVals, dieProbs) - 3.5) < 1e-10,
  })

  // 3. Variance of fair coin
  {
    const v = variance(coinVals, coinProbs)
    results.push({
      name: 'variance_coin',
      result: Math.abs(v - 0.25) < 1e-10,
    })
  }

  // 4. Variance of fair die = 35/12
  {
    const v = variance(dieVals, dieProbs)
    results.push({
      name: 'variance_die',
      result: Math.abs(v - 35 / 12) < 1e-10,
    })
  }

  // 5. Standard deviation of fair coin
  {
    const sd = standardDeviation(coinVals, coinProbs)
    results.push({
      name: 'stddev_coin',
      result: Math.abs(sd - 0.5) < 1e-10,
    })
  }

  // 6. Covariance: perfect positive correlation
  {
    const x = [1, 2, 3]
    const y = [2, 4, 6]
    const p = [1 / 3, 1 / 3, 1 / 3]
    const corr = correlation(x, y, p)
    results.push({
      name: 'correlation_perfect_positive',
      result: Math.abs(corr - 1) < 1e-10,
    })
  }

  // 7. Covariance: perfect negative correlation
  {
    const x = [1, 2, 3]
    const y = [3, 2, 1]
    const p = [1 / 3, 1 / 3, 1 / 3]
    const corr = correlation(x, y, p)
    results.push({
      name: 'correlation_perfect_negative',
      result: Math.abs(corr - (-1)) < 1e-10,
    })
  }

  // 8. Covariance: zero correlation (uncorrelated)
  {
    const x = [-1, 1]
    const y = [-1, 1]
    const p = [0.25, 0.25, 0.25, 0.25]
    // For paired data, we need matched arrays
    const xPaired = [-1, -1, 1, 1]
    const yPaired = [-1, 1, -1, 1]
    const corr = correlation(xPaired, yPaired, p)
    results.push({
      name: 'correlation_zero',
      result: Math.abs(corr) < 1e-10,
    })
  }

  // 9. First moment equals expectation
  {
    const m1 = moment(dieVals, dieProbs, 1)
    const exp = expectation(dieVals, dieProbs)
    results.push({
      name: 'first_moment_expectation',
      result: Math.abs(m1 - exp) < 1e-10,
    })
  }

  // 10. Second moment of fair die
  {
    const m2 = moment(dieVals, dieProbs, 2)
    // E[X^2] = (1+4+9+16+25+36)/6 = 91/6
    results.push({
      name: 'second_moment_die',
      result: Math.abs(m2 - 91 / 6) < 1e-10,
    })
  }

  // 11. MGF at t=0 equals 1
  {
    const mgf0 = momentGeneratingFunction(dieVals, dieProbs, 0)
    results.push({
      name: 'mgf_at_zero',
      result: Math.abs(mgf0 - 1) < 1e-10,
    })
  }

  // 12. MGF first derivative at 0 equals expectation
  {
    const h = 0.0001
    const mgfPlus = momentGeneratingFunction(dieVals, dieProbs, h)
    const mgfMinus = momentGeneratingFunction(dieVals, dieProbs, -h)
    const deriv = (mgfPlus - mgfMinus) / (2 * h)
    const exp = expectation(dieVals, dieProbs)
    results.push({
      name: 'mgf_derivative_expectation',
      result: Math.abs(deriv - exp) < 0.01,
    })
  }

  // 13. Markov inequality for fair die: P(X >= 6) <= E[X]/6 = 3.5/6
  {
    results.push({
      name: 'markov_die',
      result: markovInequality(dieVals, dieProbs, 6),
    })
  }

  // 14. Markov inequality for constant random variable
  {
    const vals = [5, 5, 5]
    const probs = [1 / 3, 1 / 3, 1 / 3]
    results.push({
      name: 'markov_constant',
      result: markovInequality(vals, probs, 5),
    })
  }

  // 15. Chebyshev inequality for fair die: k=2
  {
    results.push({
      name: 'chebyshev_die_k2',
      result: chebyshevInequality(dieVals, dieProbs, 2),
    })
  }

  // 16. Chebyshev for fair coin: k=1
  {
    results.push({
      name: 'chebyshev_coin_k1',
      result: chebyshevInequality(coinVals, coinProbs, 1),
    })
  }

  // 17. Covariance of identical variables equals variance
  {
    const cov = covariance(dieVals, dieVals, dieProbs)
    const varX = variance(dieVals, dieProbs)
    results.push({
      name: 'covariance_identical_variance',
      result: Math.abs(cov - varX) < 1e-10,
    })
  }

  // 18. Variance = E[X^2] - (E[X])^2
  {
    const m2 = moment(dieVals, dieProbs, 2)
    const m1 = moment(dieVals, dieProbs, 1)
    const v = variance(dieVals, dieProbs)
    results.push({
      name: 'variance_moment_identity',
      result: Math.abs(v - (m2 - m1 * m1)) < 1e-10,
    })
  }

  return results
}
