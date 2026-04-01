/**
 * Probability Theory: events, random variables, distributions
 * Inspired by mathlib4's Probability.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createProbabilityEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ProbabilitySpace', eSort(lvlSucc(lvlZero)))
  env.axiom('RandomVariable', eSort(lvlSucc(lvlZero)))
  return env
}

// Simple probability space: finite sample space with probabilities
export interface ProbabilitySpace<T> {
  outcomes: T[]
  probability: (outcome: T) => number
}

// Discrete random variable
export type RandomVariable<T> = (outcome: T) => number

// Create uniform probability space
export function uniformSpace<T>(outcomes: T[]): ProbabilitySpace<T> {
  const p = 1 / outcomes.length
  return {
    outcomes,
    probability: () => p,
  }
}

// Create probability space with given probabilities
export function weightedSpace<T>(outcomes: [T, number][]): ProbabilitySpace<T> {
  const total = outcomes.reduce((sum, [_, p]) => sum + p, 0)
  const probs = new Map(outcomes.map(([o, p]) => [o, p / total]))
  return {
    outcomes: outcomes.map(([o, _]) => o),
    probability: (o) => probs.get(o) || 0,
  }
}

// Probability of an event (subset of outcomes)
export function prob<T>(space: ProbabilitySpace<T>, event: (outcome: T) => boolean): number {
  return space.outcomes
    .filter(event)
    .reduce((sum, o) => sum + space.probability(o), 0)
}

// Expected value
export function expectation<T>(space: ProbabilitySpace<T>, X: RandomVariable<T>): number {
  return space.outcomes.reduce(
    (sum, o) => sum + space.probability(o) * X(o),
    0
  )
}

// Variance
export function variance<T>(space: ProbabilitySpace<T>, X: RandomVariable<T>): number {
  const mu = expectation(space, X)
  return expectation(space, (o) => Math.pow(X(o) - mu, 2))
}

// Standard deviation
export function stdDev<T>(space: ProbabilitySpace<T>, X: RandomVariable<T>): number {
  return Math.sqrt(variance(space, X))
}

// Covariance
export function covariance<T>(
  space: ProbabilitySpace<T>,
  X: RandomVariable<T>,
  Y: RandomVariable<T>
): number {
  const muX = expectation(space, X)
  const muY = expectation(space, Y)
  return expectation(space, (o) => (X(o) - muX) * (Y(o) - muY))
}

// Correlation
export function correlation<T>(
  space: ProbabilitySpace<T>,
  X: RandomVariable<T>,
  Y: RandomVariable<T>
): number {
  const cov = covariance(space, X, Y)
  const stdX = stdDev(space, X)
  const stdY = stdDev(space, Y)
  if (stdX === 0 || stdY === 0) return 0
  return cov / (stdX * stdY)
}

// Conditional probability P(A|B) = P(A∩B) / P(B)
export function conditionalProb<T>(
  space: ProbabilitySpace<T>,
  eventA: (o: T) => boolean,
  eventB: (o: T) => boolean
): number {
  const pB = prob(space, eventB)
  if (pB === 0) return 0
  const pAB = prob(space, (o) => eventA(o) && eventB(o))
  return pAB / pB
}

// Independence
export function independent<T>(
  space: ProbabilitySpace<T>,
  eventA: (o: T) => boolean,
  eventB: (o: T) => boolean
): boolean {
  const pA = prob(space, eventA)
  const pB = prob(space, eventB)
  const pAB = prob(space, (o) => eventA(o) && eventB(o))
  return Math.abs(pAB - pA * pB) < 1e-10
}

// Distributions

// Bernoulli distribution
export function bernoulli(p: number): ProbabilitySpace<number> {
  return weightedSpace([
    [1, p],
    [0, 1 - p],
  ])
}

// Binomial distribution (approximated with finite outcomes)
export function binomial(n: number, p: number): ProbabilitySpace<number> {
  const outcomes: [number, number][] = []
  for (let k = 0; k <= n; k++) {
    // Binomial coefficient * p^k * (1-p)^(n-k)
    const coef = factorial(n) / (factorial(k) * factorial(n - k))
    const prob = coef * Math.pow(p, k) * Math.pow(1 - p, n - k)
    outcomes.push([k, prob])
  }
  return weightedSpace(outcomes)
}

// Helper: factorial
function factorial(n: number): number {
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

// Theorems
export function probNonNeg<T>(space: ProbabilitySpace<T>, event: (o: T) => boolean): boolean {
  return prob(space, event) >= 0
}

export function probTotal<T>(space: ProbabilitySpace<T>): boolean {
  const p = prob(space, () => true)
  return Math.abs(p - 1) < 1e-10
}

export function probComplement<T>(space: ProbabilitySpace<T>, event: (o: T) => boolean): boolean {
  const pA = prob(space, event)
  const pNotA = prob(space, (o) => !event(o))
  return Math.abs(pA + pNotA - 1) < 1e-10
}

export function probAddition<T>(space: ProbabilitySpace<T>, A: (o: T) => boolean, B: (o: T) => boolean): boolean {
  const pA = prob(space, A)
  const pB = prob(space, B)
  const pUnion = prob(space, (o) => A(o) || B(o))
  const pIntersect = prob(space, (o) => A(o) && B(o))
  return Math.abs(pUnion - (pA + pB - pIntersect)) < 1e-10
}

export function expectationLinear<T>(space: ProbabilitySpace<T>, X: RandomVariable<T>, Y: RandomVariable<T>): boolean {
  const eX = expectation(space, X)
  const eY = expectation(space, Y)
  const eXY = expectation(space, (o) => X(o) + Y(o))
  return Math.abs(eXY - (eX + eY)) < 1e-10
}

export function expectationScale<T>(space: ProbabilitySpace<T>, c: number, X: RandomVariable<T>): boolean {
  const eX = expectation(space, X)
  const ecX = expectation(space, (o) => c * X(o))
  return Math.abs(ecX - c * eX) < 1e-10
}

export function varianceConstant<T>(space: ProbabilitySpace<T>, c: number): boolean {
  const X: RandomVariable<T> = () => c
  return Math.abs(variance(space, X)) < 1e-10
}

export function varianceScale<T>(space: ProbabilitySpace<T>, c: number, X: RandomVariable<T>): boolean {
  const varX = variance(space, X)
  const varcX = variance(space, (o) => c * X(o))
  return Math.abs(varcX - c * c * varX) < 1e-10
}

export function chebyshev<T>(space: ProbabilitySpace<T>, X: RandomVariable<T>, k: number): boolean {
  // P(|X - μ| ≥ kσ) ≤ 1/k²
  const mu = expectation(space, X)
  const sigma = stdDev(space, X)
  if (sigma === 0) return true
  const p = prob(space, (o) => Math.abs(X(o) - mu) >= k * sigma)
  return p <= 1 / (k * k) + 1e-10
}

export function runProbabilityTheorems(): { name: string; result: boolean }[] {
  const space = uniformSpace([1, 2, 3, 4, 5, 6])
  const X: RandomVariable<number> = (o) => o
  const Y: RandomVariable<number> = (o) => o * o

  return [
    { name: 'probNonNeg', result: probNonNeg(space, (o) => o > 3) },
    { name: 'probTotal', result: probTotal(space) },
    { name: 'probComplement', result: probComplement(space, (o) => o > 3) },
    { name: 'probAddition', result: probAddition(space, (o) => o > 4, (o) => o % 2 === 0) },
    { name: 'expectationLinear', result: expectationLinear(space, X, Y) },
    { name: 'expectationScale', result: expectationScale(space, 2, X) },
    { name: 'varianceConstant', result: varianceConstant(space, 5) },
    { name: 'varianceScale', result: varianceScale(space, 2, X) },
    { name: 'chebyshev', result: chebyshev(space, X, 2) },
  ]
}
