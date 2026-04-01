/**
 * Information Theory: Entropy, KL divergence, mutual information
 * Inspired by mathlib4's InformationTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createInformationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('InformationMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('Entropy', eSort(lvlSucc(lvlZero)))
  return env
}

// Shannon entropy H(X) = -sum p(x) log2 p(x)
export function shannonEntropy(probabilities: number[]): number {
  return -probabilities
    .filter(p => p > 0)
    .reduce((sum, p) => sum + p * Math.log2(p), 0)
}

// Binary entropy H_b(p) = -p log2(p) - (1-p) log2(1-p)
export function binaryEntropy(p: number): number {
  if (p <= 0 || p >= 1) return 0
  return -p * Math.log2(p) - (1 - p) * Math.log2(1 - p)
}

// KL divergence D_KL(P || Q) = sum p(x) log2(p(x)/q(x))
export function klDivergence(p: number[], q: number[]): number {
  let divergence = 0
  for (let i = 0; i < p.length; i++) {
    if (p[i] > 0 && q[i] > 0) {
      divergence += p[i] * Math.log2(p[i] / q[i])
    }
  }
  return divergence
}

// Mutual information I(X; Y)
export function mutualInformation(
  jointProb: number[][],
  px: number[],
  py: number[]
): number {
  let mi = 0
  for (let i = 0; i < jointProb.length; i++) {
    for (let j = 0; j < jointProb[i].length; j++) {
      if (jointProb[i][j] > 0 && px[i] > 0 && py[j] > 0) {
        mi += jointProb[i][j] * Math.log2(jointProb[i][j] / (px[i] * py[j]))
      }
    }
  }
  return mi
}

// Cross entropy H(P, Q) = -sum P(x) log2 Q(x)
export function crossEntropy(p: number[], q: number[]): number {
  let ce = 0
  for (let i = 0; i < p.length; i++) {
    if (p[i] > 0 && q[i] > 0) {
      ce -= p[i] * Math.log2(q[i])
    }
  }
  return ce
}

// Jensen-Shannon divergence
export function jensenShannonDivergence(p: number[], q: number[]): number {
  const m = p.map((pi, i) => (pi + q[i]) / 2)
  return (klDivergence(p, m) + klDivergence(q, m)) / 2
}

// Conditional entropy H(X | Y) = H(X, Y) - H(Y)
export function conditionalEntropy(jointEntropy: number, marginalEntropyY: number): number {
  return jointEntropy - marginalEntropyY
}

// Theorems
export function runInformationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Entropy is non-negative
  results.push({
    name: 'entropy_nonneg',
    result: shannonEntropy([0.5, 0.5]) >= 0
  })

  // Uniform distribution has maximum entropy
  const uniform = [0.25, 0.25, 0.25, 0.25]
  const peaked = [0.9, 0.05, 0.03, 0.02]
  results.push({
    name: 'uniform_max_entropy',
    result: shannonEntropy(uniform) > shannonEntropy(peaked)
  })

  // KL divergence is non-negative
  results.push({
    name: 'kl_nonneg',
    result: klDivergence([0.5, 0.5], [0.3, 0.7]) >= -1e-10
  })

  // KL divergence is zero when P = Q
  results.push({
    name: 'kl_zero_same',
    result: Math.abs(klDivergence([0.5, 0.5], [0.5, 0.5])) < 1e-10
  })

  // Mutual information is non-negative
  const joint = [[0.25, 0.25], [0.25, 0.25]]
  results.push({
    name: 'mi_nonneg',
    result: mutualInformation(joint, [0.5, 0.5], [0.5, 0.5]) >= -1e-10
  })

  // JS divergence is bounded by 1
  results.push({
    name: 'js_bounded',
    result: jensenShannonDivergence([0.5, 0.5], [0.5, 0.5]) <= 1
  })

  // Binary entropy is maximized at p = 0.5
  results.push({
    name: 'binary_entropy_max',
    result: binaryEntropy(0.5) > binaryEntropy(0.1)
  })

  // Fair coin has entropy 1
  results.push({
    name: 'fair_coin_entropy',
    result: Math.abs(shannonEntropy([0.5, 0.5]) - 1) < 1e-10
  })

  return results
}
