/**
 * Large Deviations Theory: Cramer's theorem, Sanov's theorem,
 * large deviation principle for coin flips, Chernoff bounds,
 * Schilder's theorem (Gaussian)
 * Inspired by mathlib4's Probability.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createLargeDeviationsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LargeDeviationPrinciple', eSort(lvlSucc(lvlZero)))
  env.axiom('RateFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('ChernoffBound', eSort(lvlSucc(lvlZero)))
  return env
}

// --- Cramer's theorem ---
// For i.i.d. random variables X_i with mean mu and finite moment generating function M(t),
// the rate function is I(x) = sup_t [tx - log M(t)]
// where M(t) = E[e^{tX}]

// Cumulant generating function: log M(t) = log E[e^{tX}]
export function cumulantGeneratingFunction(
  values: number[],
  probs: number[],
  t: number
): number {
  let mgf = 0
  for (let i = 0; i < values.length; i++) {
    mgf += probs[i] * Math.exp(t * values[i])
  }
  return Math.log(mgf)
}

// Cramer rate function: I(x) = sup_t [tx - Lambda(t)]
// where Lambda(t) = log M(t)
export function cramerRateFunction(
  values: number[],
  probs: number[],
  x: number,
  tRange: [number, number] = [-10, 10],
  steps: number = 1000
): number {
  const [tMin, tMax] = tRange
  const dt = (tMax - tMin) / steps
  let sup = -Infinity

  for (let i = 0; i <= steps; i++) {
    const t = tMin + i * dt
    const lambda = cumulantGeneratingFunction(values, probs, t)
    const val = t * x - lambda
    if (val > sup) sup = val
  }

  return Math.max(0, sup)
}

// Compute mean of a distribution
export function computeMean(values: number[], probs: number[]): number {
  let mu = 0
  for (let i = 0; i < values.length; i++) {
    mu += values[i] * probs[i]
  }
  return mu
}

// Compute variance of a distribution
export function computeVariance(values: number[], probs: number[]): number {
  const mu = computeMean(values, probs)
  let variance = 0
  for (let i = 0; i < values.length; i++) {
    variance += probs[i] * Math.pow(values[i] - mu, 2)
  }
  return variance
}

// --- Sanov's theorem ---
// For empirical distribution of i.i.d. samples from mu,
// P(L_n in A) ~ exp(-n * inf_{nu in A} D(nu || mu))
// where D(nu || mu) is the KL divergence

// KL divergence: D(P || Q) = sum_i P(i) * log(P(i) / Q(i))
export function klDivergence(p: number[], q: number[]): number {
  let kl = 0
  for (let i = 0; i < p.length; i++) {
    if (p[i] > 0 && q[i] > 0) {
      kl += p[i] * Math.log(p[i] / q[i])
    } else if (p[i] > 0 && q[i] === 0) {
      return Infinity
    }
  }
  return kl
}

// Sanov's theorem: rate function for type class
export function sanovRateFunction(
  empiricalDist: number[],
  trueDist: number[]
): number {
  return klDivergence(empiricalDist, trueDist)
}

// --- Large deviation principle for coin flips ---
// For n fair coin flips, P(S_n/n >= x) ~ exp(-n * I(x))
// where I(x) is the rate function for Bernoulli(1/2)

// Bernoulli rate function: I(x) = x*log(x/p) + (1-x)*log((1-x)/(1-p))
export function bernoulliRateFunction(x: number, p: number = 0.5): number {
  if (x <= 0 || x >= 1) return x === 0 || x === 1 ? 0 : Infinity
  if (p <= 0 || p >= 1) return Infinity
  return x * Math.log(x / p) + (1 - x) * Math.log((1 - x) / (1 - p))
}

// Exact binomial probability for n coin flips with P(heads) = p
export function binomialProbability(
  n: number,
  k: number,
  p: number = 0.5
): number {
  if (k < 0 || k > n) return 0
  const logBinom = logBinomialCoefficient(n, k)
  return Math.exp(logBinom + k * Math.log(p) + (n - k) * Math.log(1 - p))
}

// Log of binomial coefficient
function logBinomialCoefficient(n: number, k: number): number {
  if (k > n || k < 0) return -Infinity
  if (k === 0 || k === n) return 0
  // Use log(n!) - log(k!) - log((n-k)!)
  let result = 0
  for (let i = 1; i <= k; i++) {
    result += Math.log(n - k + i) - Math.log(i)
  }
  return result
}

// Verify large deviation principle: P(S_n/n >= x) ~ exp(-n * I(x))
export function verifyLDP(
  n: number,
  x: number,
  p: number = 0.5
): { exact: number; ldApprox: number; ratio: number } {
  // Exact: P(S_n >= n*x) = sum_{k=ceil(nx)}^{n} C(n,k) p^k (1-p)^{n-k}
  const kMin = Math.ceil(n * x)
  let exact = 0
  for (let k = kMin; k <= n; k++) {
    exact += binomialProbability(n, k, p)
  }

  // LDP approximation: exp(-n * I(x))
  const I = bernoulliRateFunction(x, p)
  const ldApprox = Math.exp(-n * I)

  return {
    exact,
    ldApprox,
    ratio: exact > 0 ? ldApprox / exact : Infinity
  }
}

// --- Chernoff bounds ---

// Hoeffding/Chernoff upper tail bound for Bernoulli(p)
// P(S_n >= n*(p + eps)) <= exp(-2n*eps^2) [Hoeffding]
export function chernoffUpperTail(
  n: number,
  p: number,
  eps: number
): number {
  return Math.exp(-2 * n * eps * eps)
}

// Chernoff lower tail bound for Bernoulli(p)
// P(S_n <= n*(p - eps)) <= exp(-2n*eps^2) [Hoeffding]
export function chernoffLowerTail(
  n: number,
  p: number,
  eps: number
): number {
  return Math.exp(-2 * n * eps * eps)
}

// Two-sided Chernoff bound
export function chernoffTwoSided(
  n: number,
  p: number,
  eps: number
): number {
  return 2 * Math.exp(-2 * n * eps * eps)
}

// Chernoff bound using KL divergence (tighter)
// P(S_n/n >= p + eps) <= exp(-n * D(p+eps || p))
export function chernoffKlBound(
  n: number,
  p: number,
  eps: number
): number {
  const q = p + eps
  if (q <= 0 || q >= 1) return 0
  return Math.exp(-n * klDivergence([q, 1 - q], [p, 1 - p]))
}

// Verify Chernoff bound holds (upper tail)
export function verifyChernoffUpperTail(
  n: number,
  p: number,
  eps: number
): boolean {
  // Compute exact probability
  const kMin = Math.ceil(n * (p + eps))
  let exact = 0
  for (let k = kMin; k <= n; k++) {
    exact += binomialProbability(n, k, p)
  }
  const bound = chernoffUpperTail(n, p, eps)
  return bound >= exact - 1e-10
}

// --- Schilder's theorem (Gaussian) ---
// For Brownian motion, the rate function on path space is
// I(f) = (1/2) * integral_0^1 |f'(t)|^2 dt
// For finite-dimensional marginals: I(x) = x^T Sigma^{-1} x / 2

// Gaussian rate function: I(x) = x^2 / (2 * sigma^2)
export function gaussianRateFunction(x: number, sigma: number): number {
  return (x * x) / (2 * sigma * sigma)
}

// Schilder's theorem: P(||B||^2 > r) ~ exp(-r / 2) for unit-variance BM
export function schilderRateFunction(r: number, dim: number = 1): number {
  return r / (2 * dim)
}

// Verify Gaussian tail bound using rate function
export function gaussianTailBound(
  x: number,
  sigma: number,
  n: number = 1
): { exact: number; bound: number } {
  // Exact: P(N(0,sigma^2) > x) = 1 - Phi(x/sigma)
  // Approximate using complementary error function
  const z = x / sigma
  const exact = 0.5 * erfc(z / Math.sqrt(2))
  // LDP bound: exp(-n * I(x))
  const I = gaussianRateFunction(x, sigma)
  const bound = Math.exp(-n * I)
  return { exact, bound }
}

// Complementary error function approximation
function erfc(x: number): number {
  // Abramowitz and Stegun approximation
  const t = 1 / (1 + 0.3275911 * Math.abs(x))
  const poly = t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))))
  const result = poly * Math.exp(-x * x)
  return x >= 0 ? result : 2 - result
}

// --- Theorems ---

export function runLargeDeviationsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Cramer rate function for fair coin (values=[0,1], probs=[0.5,0.5])
  const coinValues = [0, 1]
  const coinProbs = [0.5, 0.5]

  // Rate function at the mean should be 0
  const rateAtMean = cramerRateFunction(coinValues, coinProbs, 0.5)
  results.push({ name: 'cramer_rate_at_mean', result: Math.abs(rateAtMean) < 0.01 })

  // Rate function should be positive away from mean
  const rateAway = cramerRateFunction(coinValues, coinProbs, 0.8)
  results.push({ name: 'cramer_rate_away', result: rateAway > 0 })

  // Rate function should be symmetric for fair coin
  const rateLeft = cramerRateFunction(coinValues, coinProbs, 0.3)
  const rateRight = cramerRateFunction(coinValues, coinProbs, 0.7)
  results.push({ name: 'cramer_symmetry', result: Math.abs(rateLeft - rateRight) < 0.05 })

  // KL divergence properties
  // KL(P || P) = 0
  const klSelf = klDivergence([0.3, 0.7], [0.3, 0.7])
  results.push({ name: 'kl_self_zero', result: Math.abs(klSelf) < 1e-10 })

  // KL(P || Q) >= 0 (Gibbs inequality)
  const kl = klDivergence([0.3, 0.7], [0.5, 0.5])
  results.push({ name: 'kl_nonneg', result: kl >= -1e-10 })

  // Bernoulli rate function
  const bernRate = bernoulliRateFunction(0.8, 0.5)
  results.push({ name: 'bernoulli_rate_positive', result: bernRate > 0 })
  results.push({ name: 'bernoulli_rate_at_mean', result: Math.abs(bernoulliRateFunction(0.5, 0.5)) < 1e-10 })

  // Sanov's theorem
  const sanov = sanovRateFunction([0.6, 0.4], [0.5, 0.5])
  results.push({ name: 'sanov_positive', result: sanov > 0 })

  // Chernoff bounds
  results.push({ name: 'chernoff_upper_100', result: verifyChernoffUpperTail(100, 0.5, 0.1) })
  results.push({ name: 'chernoff_upper_50', result: verifyChernoffUpperTail(50, 0.5, 0.15) })
  results.push({ name: 'chernoff_bound_positive', result: chernoffUpperTail(100, 0.5, 0.1) > 0 })

  // Gaussian rate function
  results.push({ name: 'gaussian_rate_zero', result: Math.abs(gaussianRateFunction(0, 1)) < 1e-10 })
  results.push({ name: 'gaussian_rate_positive', result: gaussianRateFunction(2, 1) > 0 })

  // Schilder's theorem
  results.push({ name: 'schilder_rate_positive', result: schilderRateFunction(4, 1) > 0 })

  // Gaussian tail bound
  const gtb = gaussianTailBound(2, 1)
  results.push({ name: 'gaussian_tail_bound', result: gtb.bound >= gtb.exact - 0.01 })

  return results
}
