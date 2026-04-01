/**
 * Bayesian Inference: Bayes theorem, prior/posterior, conjugate priors, MLE, MAP
 * Inspired by mathlib4's Probability.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createBayesianInferenceEnv(): Environment {
  const env = Environment.empty()
  env.axiom('BayesianInference', eSort(lvlSucc(lvlZero)))
  env.axiom('Prior', eSort(lvlSucc(lvlZero)))
  env.axiom('Posterior', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Log-gamma via Lanczos approximation
// ---------------------------------------------------------------------------

function lnGamma(x: number): number {
  if (x <= 0) return Infinity
  if (x < 0.5) return Math.log(Math.PI / Math.sin(Math.PI * x)) - lnGamma(1 - x)
  x -= 1
  const g = 7
  const c = [
    0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.32342877765313, -176.61502916214059, 12.507343278686905,
    -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7,
  ]
  let s = c[0]
  for (let i = 1; i < g + 2; i++) {
    s += c[i] / (x + i)
  }
  const t = x + g + 0.5
  return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(s)
}

function betaFn(a: number, b: number): number {
  return Math.exp(lnGamma(a) + lnGamma(b) - lnGamma(a + b))
}

// ---------------------------------------------------------------------------
// Bayes' theorem: P(A|B) = P(B|A) * P(A) / P(B)
// where P(B) = P(B|A)*P(A) + P(B|~A)*P(~A)
// ---------------------------------------------------------------------------

export function bayesTheorem(
  priorA: number,
  likelihoodBA: number,
  likelihoodBnotA: number
): number {
  const evidence = likelihoodBA * priorA + likelihoodBnotA * (1 - priorA)
  return (likelihoodBA * priorA) / evidence
}

// ---------------------------------------------------------------------------
// Posterior update: P(H|D) = P(D|H) * P(H) / P(D)
// ---------------------------------------------------------------------------

export function posteriorUpdate(
  prior: number,
  likelihood: number,
  evidence: number
): number {
  if (evidence === 0) return 0
  return (likelihood * prior) / evidence
}

// ---------------------------------------------------------------------------
// Beta distribution PDF: f(x; alpha, beta) = x^(a-1) * (1-x)^(b-1) / B(a,b)
// ---------------------------------------------------------------------------

export function betaPrior(alpha: number, beta: number, x: number): number {
  if (x <= 0 || x >= 1) return 0
  const norm = 1 / betaFn(alpha, beta)
  return norm * Math.pow(x, alpha - 1) * Math.pow(1 - x, beta - 1)
}

// ---------------------------------------------------------------------------
// Beta-Binomial conjugate prior:
// Prior: Beta(alpha, beta)
// Data: successes and failures
// Posterior: Beta(alpha + successes, beta + failures)
// ---------------------------------------------------------------------------

export function conjugatePrior(
  priorAlpha: number,
  priorBeta: number,
  successes: number,
  failures: number
): { alpha: number; beta: number } {
  return {
    alpha: priorAlpha + successes,
    beta: priorBeta + failures,
  }
}

// ---------------------------------------------------------------------------
// Maximum Likelihood Estimation (grid search)
// Find theta that maximizes sum of log-likelihood of data
// ---------------------------------------------------------------------------

export function maximumLikelihood(
  data: number[],
  model: (x: number, theta: number) => number
): number {
  const gridSteps = 200
  let bestTheta = 0
  let bestLL = -Infinity

  for (let i = 0; i <= gridSteps; i++) {
    const theta = i / gridSteps
    let ll = 0
    for (const x of data) {
      const p = model(x, theta)
      if (p <= 0) {
        ll = -Infinity
        break
      }
      ll += Math.log(p)
    }
    if (ll > bestLL) {
      bestLL = ll
      bestTheta = theta
    }
  }

  return bestTheta
}

// ---------------------------------------------------------------------------
// MAP Estimate (Maximum A Posteriori)
// Find theta that maximizes: log prior(theta) + log likelihood(data | theta)
// ---------------------------------------------------------------------------

export function mapEstimate(
  data: number[],
  prior: (theta: number) => number,
  likelihood: (data: number[], theta: number) => number
): number {
  const gridSteps = 200
  let bestTheta = 0
  let bestScore = -Infinity

  for (let i = 0; i <= gridSteps; i++) {
    const theta = i / gridSteps
    const priorVal = prior(theta)
    const likVal = likelihood(data, theta)
    const score = Math.log(Math.max(priorVal, 1e-300)) + Math.log(Math.max(likVal, 1e-300))
    if (score > bestScore) {
      bestScore = score
      bestTheta = theta
    }
  }

  return bestTheta
}

// ---------------------------------------------------------------------------
// Credible Interval (equal-tailed)
// For a discrete posterior distribution over grid points,
// find the interval [lower, upper] that contains (1-alpha) probability mass
// ---------------------------------------------------------------------------

export function credibleInterval(
  posterior: number[],
  alpha: number
): { lower: number; upper: number } {
  const n = posterior.length
  if (n === 0) return { lower: 0, upper: 0 }

  // Normalize posterior
  const total = posterior.reduce((s, v) => s + v, 0)
  const normalized = posterior.map(v => v / total)

  // Cumulative distribution
  const cdf: number[] = []
  let cumSum = 0
  for (let i = 0; i < n; i++) {
    cumSum += normalized[i]
    cdf.push(cumSum)
  }

  const lowerP = alpha / 2
  const upperP = 1 - alpha / 2

  let lower = 0
  let upper = n - 1

  for (let i = 0; i < n; i++) {
    if (cdf[i] >= lowerP) {
      lower = i
      break
    }
  }

  for (let i = n - 1; i >= 0; i--) {
    if (cdf[i] <= upperP) {
      upper = i
      break
    }
  }

  return { lower, upper }
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runBayesianInferenceTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Bayes' theorem: basic calculation
  const post1 = bayesTheorem(0.01, 0.99, 0.05)
  results.push({
    name: 'bayes_basic',
    result: post1 > 0 && post1 < 1,
  })

  // 2. Bayes' theorem: symmetric case
  // P(A) = 0.5, P(B|A) = 0.8, P(B|~A) = 0.8 => P(A|B) = 0.5
  const post2 = bayesTheorem(0.5, 0.8, 0.8)
  results.push({
    name: 'bayes_symmetric',
    result: Math.abs(post2 - 0.5) < 1e-10,
  })

  // 3. Bayes' theorem: certain evidence
  // P(A) = 0.5, P(B|A) = 1.0, P(B|~A) = 0.0 => P(A|B) = 1.0
  const post3 = bayesTheorem(0.5, 1.0, 0.0)
  results.push({
    name: 'bayes_certain',
    result: Math.abs(post3 - 1) < 1e-10,
  })

  // 4. Posterior update
  const post4 = posteriorUpdate(0.5, 0.8, 0.5)
  results.push({
    name: 'posterior_update',
    result: Math.abs(post4 - 0.8) < 1e-10,
  })

  // 5. Posterior update: identity
  const post5 = posteriorUpdate(0.3, 0.5, 0.5)
  results.push({
    name: 'posterior_update_identity',
    result: Math.abs(post5 - 0.3) < 1e-10,
  })

  // 6. Beta prior: uniform at alpha=1, beta=1
  const pdf1 = betaPrior(1, 1, 0.3)
  const pdf2 = betaPrior(1, 1, 0.7)
  results.push({
    name: 'beta_uniform',
    result: Math.abs(pdf1 - 1) < 1e-8 && Math.abs(pdf2 - 1) < 1e-8,
  })

  // 7. Beta prior: mode at (a-1)/(a+b-2) for a,b > 1
  const alpha7 = 3, beta7 = 5
  const mode7 = (alpha7 - 1) / (alpha7 + beta7 - 2)
  // Check that PDF is maximized near the mode
  let maxPdf = 0
  let maxPdfX = 0
  for (let i = 1; i < 100; i++) {
    const x = i / 100
    const pdf = betaPrior(alpha7, beta7, x)
    if (pdf > maxPdf) {
      maxPdf = pdf
      maxPdfX = x
    }
  }
  results.push({
    name: 'beta_mode',
    result: Math.abs(maxPdfX - mode7) < 0.05,
  })

  // 8. Conjugate prior: Beta-Binomial
  const post8 = conjugatePrior(1, 1, 3, 7)
  results.push({
    name: 'conjugate_beta_binomial',
    result: post8.alpha === 4 && post8.beta === 8,
  })

  // 9. Conjugate prior: preserves conjugacy
  const post9 = conjugatePrior(2, 3, 10, 20)
  results.push({
    name: 'conjugate_preserved',
    result: post9.alpha === 12 && post9.beta === 23,
  })

  // 10. MLE: coin flip (Bernoulli)
  const data10 = [1, 1, 1, 0, 1, 1, 0, 1] // 6 heads, 2 tails
  const mle10 = maximumLikelihood(data10, (x, theta) =>
    x === 1 ? theta : 1 - theta
  )
  results.push({
    name: 'mle_coin_flip',
    result: Math.abs(mle10 - 0.75) < 0.02,
  })

  // 11. MAP: with uniform prior, MAP ≈ MLE
  const data11 = [1, 0, 1, 1]
  const map11 = mapEstimate(
    data11,
    (_theta: number) => 1, // uniform prior
    (data: number[], theta: number) =>
      data.reduce((p, x) => p * (x === 1 ? theta : 1 - theta), 1)
  )
  results.push({
    name: 'map_uniform_prior',
    result: Math.abs(map11 - 0.75) < 0.03,
  })

  // 12. Credible interval: contains the peak
  const posterior12 = Array.from({ length: 100 }, (_, i) => {
    const x = (i + 0.5) / 100
    return betaPrior(4, 4, x)
  })
  const ci12 = credibleInterval(posterior12, 0.05)
  results.push({
    name: 'credible_interval_contains_peak',
    result: ci12.lower < 50 && ci12.upper > 50,
  })

  // 13. Credible interval: lower < upper
  results.push({
    name: 'credible_interval_lower_lt_upper',
    result: ci12.lower < ci12.upper,
  })

  // 14. Beta prior is 0 at boundaries
  results.push({
    name: 'beta_boundary_zero',
    result: betaPrior(2, 3, 0) === 0 && betaPrior(2, 3, 1) === 0,
  })

  return results
}
