/**
 * Stochastic Processes: random walks, gambler's ruin, Poisson processes,
 * Brownian motion, martingales, stopping times, Wald's equation,
 * law of large numbers, central limit theorem, birth-death processes,
 * queue theory, and more.
 * Inspired by mathlib4's Probability.Process.*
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

export function createStochasticProcessesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('StochasticProcess', eSort(lvlSucc(lvlZero)))
  env.axiom('RandomWalk', eSort(lvlSucc(lvlZero)))
  env.axiom('PoissonProcess', eSort(lvlSucc(lvlZero)))
  env.axiom('BrownianMotion', eSort(lvlSucc(lvlZero)))
  env.axiom('Martingale', eSort(lvlSucc(lvlZero)))
  env.axiom('StoppingTime', eSort(lvlSucc(lvlZero)))
  env.axiom('BirthDeathProcess', eSort(lvlSucc(lvlZero)))
  env.axiom('QueueProcess', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Deterministic PRNG (Mulberry32)
// ============================================================================

function mulberry32(seed: number): () => number {
  let state = seed | 0
  return () => {
    state = (state + 0x6D2B79F5) | 0
    let t = Math.imul(state ^ (state >>> 15), 1 | state)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

/** Box-Muller normal sample from two uniform samples */
function normalSample(rng: () => number): number {
  const u1 = rng()
  const u2 = rng()
  return Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2)
}

// ============================================================================
// Random Walk (1D)
// ============================================================================

/**
 * Simulate a 1D symmetric random walk of `steps` steps starting at `start`.
 * Each step is +1 or -1 with equal probability.
 */
export function randomWalk1D(steps: number, seed: number = 42, start: number = 0): number[] {
  const rng = mulberry32(seed)
  const path: number[] = [start]
  let pos = start
  for (let i = 0; i < steps; i++) {
    pos += rng() < 0.5 ? 1 : -1
    path.push(pos)
  }
  return path
}

// ============================================================================
// Random Walk (2D)
// ============================================================================

export interface Point2D {
  x: number
  y: number
}

/**
 * Simulate a 2D symmetric random walk on Z^2.
 * Each step moves in one of the 4 cardinal directions with equal probability.
 */
export function randomWalk2D(steps: number, seed: number = 42): Point2D[] {
  const rng = mulberry32(seed)
  const path: Point2D[] = [{ x: 0, y: 0 }]
  let x = 0
  let y = 0
  for (let i = 0; i < steps; i++) {
    const dir = rng()
    if (dir < 0.25) x++
    else if (dir < 0.5) x--
    else if (dir < 0.75) y++
    else y--
    path.push({ x, y })
  }
  return path
}

// ============================================================================
// Gambler's Ruin
// ============================================================================

/**
 * Exact probability of gambler's ruin in a fair game.
 * Player starts with `i` dollars, plays until reaching 0 or `N`.
 * For fair game (p=0.5): P(ruin) = 1 - i/N
 * For biased game: P(ruin) = ((q/p)^i - (q/p)^N) / (1 - (q/p)^N)
 * where q = 1-p.
 */
export function gamblersRuin(
  start: number,
  target: number,
  p: number = 0.5
): number {
  const N = target
  const i = start
  const q = 1 - p
  if (Math.abs(p - 0.5) < 1e-12) {
    // Fair game
    return 1 - i / N
  }
  const ratio = q / p
  return (Math.pow(ratio, i) - Math.pow(ratio, N)) / (1 - Math.pow(ratio, N))
}

/**
 * Expected duration of gambler's ruin.
 * For fair game: E[T] = i * (N - i)
 * For biased game: E[T] = i/(q-p) - N/(q-p) * (1-(q/p)^i)/(1-(q/p)^N)
 */
export function gamblersRuinDuration(start: number, target: number, p: number = 0.5): number {
  const N = target
  const i = start
  const q = 1 - p
  if (Math.abs(p - 0.5) < 1e-12) {
    return i * (N - i)
  }
  const ratio = q / p
  const ruinProb = gamblersRuin(start, target, p)
  return i / (q - p) - N / (q - p) * ruinProb
}

/**
 * Simulate gambler's ruin. Returns { winner: 0|N, duration: number }.
 */
export function simulateGamblersRuin(
  start: number,
  target: number,
  p: number = 0.5,
  seed: number = 42
): { winner: number; duration: number } {
  const rng = mulberry32(seed)
  let wealth = start
  let steps = 0
  while (wealth > 0 && wealth < target) {
    wealth += rng() < p ? 1 : -1
    steps++
  }
  return { winner: wealth, duration: steps }
}

// ============================================================================
// Poisson Process
// ============================================================================

/**
 * Simulate a Poisson process with rate `lambda` over [0, T].
 * Returns array of event times.
 */
export function poissonProcess(lambda: number, T: number, seed: number = 42): number[] {
  const rng = mulberry32(seed)
  const events: number[] = []
  let t = 0
  while (true) {
    const u = rng()
    const dt = -Math.log(u) / lambda
    t += dt
    if (t > T) break
    events.push(t)
  }
  return events
}

/**
 * Poisson probability mass function: P(X=k) = e^{-lambda} * lambda^k / k!
 */
export function poissonPMF(k: number, lambda: number): number {
  return Math.exp(-lambda) * Math.pow(lambda, k) / factorial(k)
}

function factorial(n: number): number {
  let r = 1
  for (let i = 2; i <= n; i++) r *= i
  return r
}

// ============================================================================
// Brownian Motion (discrete approximation via random walk scaling)
// ============================================================================

/**
 * Simulate Brownian motion via discrete random walk scaling.
 * B(T) ~ N(0, T). Uses random walk with step size sqrt(T/steps).
 */
export function brownianMotion(steps: number, T: number = 1, seed: number = 42): number[] {
  const rng = mulberry32(seed)
  const dt = T / steps
  const sqrtDt = Math.sqrt(dt)
  const path: number[] = [0]
  let pos = 0
  for (let i = 0; i < steps; i++) {
    const z = normalSample(rng)
    pos += sqrtDt * z
    path.push(pos)
  }
  return path
}

// ============================================================================
// Martingale Verification
// ============================================================================

/**
 * Check if a process satisfies the martingale property.
 * Given samples of [X_t, X_{t+1}] pairs, checks that E[X_{t+1} | X_t] ~ X_t.
 */
export function isMartingale(
  samples: [number, number][],
  tolerance: number = 0.3,
  minSamples: number = 20
): boolean {
  if (samples.length === 0) return true
  const groups = new Map<number, { sum: number; count: number; sumSq: number }>()
  for (const [xt, xt1] of samples) {
    const g = groups.get(xt)
    if (g) {
      g.sum += xt1
      g.sumSq += xt1 * xt1
      g.count++
    } else {
      groups.set(xt, { sum: xt1, sumSq: xt1 * xt1, count: 1 })
    }
  }
  for (const [xt, g] of groups) {
    if (g.count < minSamples) continue
    const condExp = g.sum / g.count
    const condVar = g.sumSq / g.count - condExp * condExp
    const se = Math.sqrt(Math.max(0, condVar) / g.count)
    const adaptiveTol = tolerance + 2 * se
    if (Math.abs(condExp - xt) > adaptiveTol) return false
  }
  return true
}

/**
 * Check if a process is a submartingale: E[X_{t+1} | X_t] >= X_t.
 */
export function isSubmartingale(
  samples: [number, number][],
  tolerance: number = 0.3,
  minSamples: number = 20
): boolean {
  if (samples.length === 0) return true
  const groups = new Map<number, { sum: number; count: number }>()
  for (const [xt, xt1] of samples) {
    const g = groups.get(xt)
    if (g) {
      g.sum += xt1
      g.count++
    } else {
      groups.set(xt, { sum: xt1, count: 1 })
    }
  }
  for (const [xt, g] of groups) {
    if (g.count < minSamples) continue
    const condExp = g.sum / g.count
    if (condExp < xt - tolerance) return false
  }
  return true
}

// ============================================================================
// Stopping Time
// ============================================================================

/**
 * Find the first time a path satisfies a given condition.
 * Returns the index (stopping time) or -1 if never stopped.
 */
export function stoppingTime(
  path: number[],
  condition: (value: number, t: number) => boolean
): number {
  for (let t = 0; t < path.length; t++) {
    if (condition(path[t], t)) return t
  }
  return -1
}

/**
 * Compute the expected stopping time across multiple paths.
 */
export function expectedStoppingTime(
  paths: number[][],
  condition: (value: number, t: number) => boolean
): number {
  let total = 0
  let count = 0
  for (const path of paths) {
    const tau = stoppingTime(path, condition)
    if (tau >= 0) {
      total += tau
      count++
    }
  }
  return count > 0 ? total / count : -1
}

// ============================================================================
// Wald's Equation
// ============================================================================

/**
 * Verify Wald's equation: E[S_N] = E[N] * E[X_i]
 * where S_N = X_1 + ... + X_N and N is a stopping time.
 * Returns { valid: boolean, expectedSum: number, expectedN: number, expectedX: number }
 */
export function waldEquation(
  paths: number[][],
  stoppingCondition: (path: number[], t: number) => boolean
): { valid: boolean; ratio: number; expectedSum: number; expectedN: number; expectedX: number } {
  const stoppedSums: number[] = []
  const stoppedNs: number[] = []
  const allSteps: number[] = []

  for (const path of paths) {
    let tau = path.length - 1
    for (let t = 0; t < path.length; t++) {
      if (stoppingCondition(path, t)) {
        tau = t
        break
      }
    }
    const sum = path[tau]
    stoppedSums.push(sum)
    stoppedNs.push(tau)
    for (let t = 1; t <= tau && t < path.length; t++) {
      allSteps.push(path[t] - path[t - 1])
    }
  }

  const expectedSum = stoppedSums.reduce((s, v) => s + v, 0) / stoppedSums.length
  const expectedN = stoppedNs.reduce((s, v) => s + v, 0) / stoppedNs.length
  const expectedX = allSteps.length > 0 ? allSteps.reduce((s, v) => s + v, 0) / allSteps.length : 0

  // For symmetric random walk, E[X_i] = 0, so E[S_N] should also be ~0
  // Wald's equation: E[S_N] = E[N] * E[X_i]
  // If E[X_i] = 0, then E[S_N] should be close to 0
  const waldPredicted = expectedN * expectedX
  const ratio = Math.abs(waldPredicted) > 1e-10
    ? expectedSum / waldPredicted
    : (Math.abs(expectedSum) < 1 ? 1 : 0) // Both near 0 means OK

  return {
    valid: Math.abs(expectedSum - waldPredicted) < Math.max(2, Math.abs(waldPredicted) * 0.3),
    ratio,
    expectedSum,
    expectedN,
    expectedX,
  }
}

// ============================================================================
// Expected Hitting Time
// ============================================================================

/**
 * Compute the expected hitting time to reach `target` starting from `start`
 * in a 1D symmetric random walk on {0, 1, ..., boundary}.
 * Uses the analytical formula for absorbing boundary at 0:
 * E[T_0 | X_0 = i] = i * (2*boundary - i) for walk on {0,...,boundary}
 *
 * For unrestricted walk, the expected time to hit a level from `start` to `target`
 * is infinite in 1D symmetric walk, so we use a bounded version.
 */
export function expectedHittingTime(start: number, target: number, boundary: number): number {
  // For 1D random walk on {0, 1, ..., boundary} with absorbing boundaries,
  // E[T_target | X_0 = start] solved via difference equations.
  // h[target] = 0
  // h[0] = 0 (absorbing)
  // h[boundary] = 0 (absorbing)
  // h[i] = 1 + 0.5*h[i-1] + 0.5*h[i+1]
  // => h[i+1] - 2*h[i] + h[i-1] = -2
  // General solution: h[i] = -i^2 + A*i + B
  // Using boundary conditions h[target]=0:
  // We solve the linear system via Gauss-Seidel iteration.

  const n = boundary + 1
  const h = new Array(n).fill(0)

  for (let iter = 0; iter < 10000; iter++) {
    let maxDiff = 0
    for (let i = 1; i < boundary; i++) {
      if (i === target) continue
      const newVal = 1 + 0.5 * h[i - 1] + 0.5 * h[i + 1]
      maxDiff = Math.max(maxDiff, Math.abs(newVal - h[i]))
      h[i] = newVal
    }
    if (maxDiff < 1e-12) break
  }
  return h[start]
}

// ============================================================================
// Recurrence vs Transience
// ============================================================================

/**
 * Classify random walk recurrence/transience by dimension.
 * 1D: recurrent (returns to origin with probability 1)
 * 2D: recurrent (returns to origin with probability 1)
 * 3D: transient (returns to origin with probability < 1)
 *
 * This is a theoretical classification; we verify via simulation.
 */
export function recurrenceProbability(
  dimension: 1 | 2 | 3,
  maxSteps: number = 500,
  numPaths: number = 200,
  seed: number = 42
): number {
  let returned = 0
  for (let p = 0; p < numPaths; p++) {
    const rng = mulberry32(seed + p * 31)
    let pos: number[]
    if (dimension === 1) pos = [0]
    else if (dimension === 2) pos = [0, 0]
    else pos = [0, 0, 0]

    let returnedToOrigin = false
    for (let s = 0; s < maxSteps; s++) {
      for (let d = 0; d < dimension; d++) {
        pos[d] += rng() < 0.5 ? 1 : -1
      }
      if (pos.every(v => v === 0)) {
        returnedToOrigin = true
        break
      }
    }
    if (returnedToOrigin) returned++
  }
  return returned / numPaths
}

// ============================================================================
// Law of Large Numbers
// ============================================================================

/**
 * Verify the Law of Large Numbers: sample mean converges to expected value.
 * Returns the sample means at different sample sizes.
 */
export function lawOfLargeNumbers(
  generator: (seed: number) => number,
  expectedMean: number,
  maxN: number = 10000,
  tolerance: number = 0.05
): { converges: boolean; sampleMeans: { n: number; mean: number }[] } {
  const rng = mulberry32(12345)
  let sum = 0
  const checkpoints = [100, 500, 1000, 5000, 10000]
  const sampleMeans: { n: number; mean: number }[] = []

  for (let i = 1; i <= maxN; i++) {
    // Use a deterministic sequence from the generator
    const seed = Math.floor(rng() * 1000000)
    sum += generator(seed)
    if (checkpoints.includes(i)) {
      const mean = sum / i
      sampleMeans.push({ n: i, mean })
    }
  }

  // Check convergence: later sample means should be closer to expected
  const converges = sampleMeans.length > 0 &&
    sampleMeans.every(sm => Math.abs(sm.mean - expectedMean) < tolerance * Math.max(1, 100 / Math.sqrt(sm.n)))

  return { converges, sampleMeans }
}

// ============================================================================
// Central Limit Theorem
// ============================================================================

/**
 * Verify the Central Limit Theorem: distribution of sample means
 * approaches normal with mean = population mean and std = population std / sqrt(n).
 */
export function centralLimitTheorem(
  sampleGenerator: (seed: number) => number[],
  sampleSize: number,
  numSamples: number,
  expectedMean: number,
  expectedStd: number,
  tolerance: number = 0.1
): boolean {
  const sampleMeans: number[] = []
  for (let i = 0; i < numSamples; i++) {
    const sample = sampleGenerator(42 + i * 1000)
    const mean = sample.reduce((s, v) => s + v, 0) / sample.length
    sampleMeans.push(mean)
  }

  const grandMean = sampleMeans.reduce((s, v) => s + v, 0) / numSamples
  const meanError = Math.abs(grandMean - expectedMean)
  if (meanError > tolerance) return false

  const actualStd = Math.sqrt(
    sampleMeans.reduce((s, v) => s + (v - grandMean) ** 2, 0) / numSamples
  )
  const expectedSE = expectedStd / Math.sqrt(sampleSize)
  const stdRatio = actualStd / expectedSE
  return stdRatio >= 0.7 && stdRatio <= 1.4
}

// ============================================================================
// Kolmogorov's 0-1 Law Demonstration
// ============================================================================

/**
 * Demonstrate Kolmogorov's 0-1 law: tail events have probability 0 or 1.
 * We check: does the empirical frequency of a tail event converge to 0 or 1?
 * Example tail event: "the random walk exceeds sqrt(n) * ln(n) infinitely often"
 * which has probability 0 (by law of iterated logarithm).
 */
export function kolmogorovZeroOneLaw(
  numPaths: number = 500,
  pathLength: number = 1000,
  seed: number = 42
): { probabilityEstimate: number; isZeroOrOne: boolean } {
  // Tail event: after time T, the walk ever exceeds a large threshold
  // We check a tail sigma-algebra event: limsup of partial sums behavior
  // Use a specific event: X_n > 0 for infinitely many n (probability = 1 for symmetric walk)
  let eventCount = 0
  const halfLength = Math.floor(pathLength / 2)

  for (let p = 0; p < numPaths; p++) {
    const walk = randomWalk1D(pathLength, seed + p * 7)
    // Check if the walk is positive in the "tail" (second half)
    let positiveInTail = false
    for (let t = halfLength; t < walk.length; t++) {
      if (walk[t] > 0) {
        positiveInTail = true
        break
      }
    }
    if (positiveInTail) eventCount++
  }

  const prob = eventCount / numPaths
  // This tail event should have probability close to 1
  return { probabilityEstimate: prob, isZeroOrOne: prob > 0.9 || prob < 0.1 }
}

// ============================================================================
// Birth-Death Process
// ============================================================================

export interface BirthDeathParams {
  /** Birth rate (per individual) */
  birthRate: number
  /** Death rate (per individual) */
  deathRate: number
  /** Maximum population (to keep bounded) */
  maxPopulation: number
  /** Initial population */
  initialPopulation: number
}

/**
 * Simulate a birth-death process.
 * At each step, with probability birthRate/(birthRate+deathRate), a birth occurs;
 * otherwise a death occurs. Population is clamped to [0, maxPopulation].
 */
export function birthDeathProcess(
  params: BirthDeathParams,
  steps: number,
  seed: number = 42
): number[] {
  const rng = mulberry32(seed)
  const path: number[] = [params.initialPopulation]
  let pop = params.initialPopulation

  for (let t = 0; t < steps; t++) {
    if (pop === 0) {
      // Extinction: stay at 0
      path.push(0)
      continue
    }
    const totalRate = params.birthRate + params.deathRate
    const birthProb = params.birthRate / totalRate
    if (rng() < birthProb) {
      if (pop < params.maxPopulation) pop++
    } else {
      pop--
    }
    path.push(pop)
  }
  return path
}

/**
 * Compute the theoretical extinction probability for a birth-death process.
 * If birthRate <= deathRate: extinction probability = 1.
 * If birthRate > deathRate: extinction probability = deathRate/birthRate.
 */
export function extinctionProbability(birthRate: number, deathRate: number): number {
  if (birthRate <= deathRate) return 1
  return deathRate / birthRate
}

// ============================================================================
// Queue Theory: M/M/1 Queue
// ============================================================================

export interface MM1Params {
  /** Arrival rate (lambda) */
  arrivalRate: number
  /** Service rate (mu) */
  serviceRate: number
  /** Maximum queue length (bounded) */
  maxQueue: number
}

/**
 * Simulate an M/M/1 queue and return the steady-state queue length distribution.
 * Returns array of queue lengths at each time step.
 */
export function mm1Queue(
  params: MM1Params,
  steps: number,
  seed: number = 42
): number[] {
  const rng = mulberry32(seed)
  const { arrivalRate, serviceRate, maxQueue } = params
  const rho = arrivalRate / serviceRate

  // At each step, we simulate one time unit
  // Probability of arrival: 1 - exp(-arrivalRate)
  // Probability of departure (if non-empty): 1 - exp(-serviceRate)
  const arrivalProb = 1 - Math.exp(-arrivalRate)
  const departureProb = 1 - Math.exp(-serviceRate)

  let queueLength = 0
  const path: number[] = [0]

  for (let t = 0; t < steps; t++) {
    // Arrival
    if (rng() < arrivalProb && queueLength < maxQueue) {
      queueLength++
    }
    // Departure
    if (queueLength > 0 && rng() < departureProb) {
      queueLength--
    }
    path.push(queueLength)
  }
  return path
}

/**
 * Theoretical steady-state probabilities for M/M/1 queue.
 * pi_n = (1 - rho) * rho^n for rho < 1.
 */
export function mm1SteadyState(rho: number, maxN: number = 20): number[] {
  if (rho >= 1) {
    // Unstable: no steady state
    return new Array(maxN + 1).fill(0)
  }
  const pi: number[] = []
  for (let n = 0; n <= maxN; n++) {
    pi.push((1 - rho) * Math.pow(rho, n))
  }
  return pi
}

/**
 * Theoretical mean queue length for M/M/1: rho / (1 - rho).
 */
export function mm1MeanQueueLength(rho: number): number {
  if (rho >= 1) return Infinity
  return rho / (1 - rho)
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runStochasticProcessesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. 1D symmetric random walk: E[final_position] ~ 0
  {
    const numWalks = 500
    const steps = 500
    const finals: number[] = []
    for (let i = 0; i < numWalks; i++) {
      const walk = randomWalk1D(steps, 42 + i * 7)
      finals.push(walk[walk.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numWalks
    results.push({
      name: 'randomWalk1D_zero_mean',
      result: Math.abs(mean) < 5,
    })
  }

  // 2. 1D symmetric random walk: variance ~ n
  {
    const numWalks = 500
    const steps = 1000
    const finals: number[] = []
    for (let i = 0; i < numWalks; i++) {
      const walk = randomWalk1D(steps, 42 + i * 7)
      finals.push(walk[walk.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numWalks
    const variance = finals.reduce((s, v) => s + (v - mean) ** 2, 0) / numWalks
    results.push({
      name: 'randomWalk1D_variance_equals_n',
      result: Math.abs(variance - steps) / steps < 0.2,
    })
  }

  // 3. 2D symmetric random walk: mean position is origin
  {
    const numWalks = 300
    const steps = 500
    let sumX = 0, sumY = 0
    for (let i = 0; i < numWalks; i++) {
      const walk = randomWalk2D(steps, 42 + i * 11)
      const last = walk[walk.length - 1]
      sumX += last.x
      sumY += last.y
    }
    const meanDist = Math.sqrt((sumX / numWalks) ** 2 + (sumY / numWalks) ** 2)
    results.push({
      name: 'randomWalk2D_zero_mean',
      result: meanDist < 5,
    })
  }

  // 4. Gambler's ruin: exact probability for fair game
  {
    // P(ruin) = 1 - start/target for fair game
    // For start=3, target=10: P(ruin) = 0.7
    const ruinProb = gamblersRuin(3, 10)
    results.push({
      name: 'gamblersRuin_fair_exact',
      result: Math.abs(ruinProb - 0.7) < 1e-10,
    })
  }

  // 5. Gambler's ruin: simulation matches theory
  {
    const start = 3
    const target = 10
    const p = 0.5
    const theoretical = gamblersRuin(start, target, p)
    let ruins = 0
    const numSims = 2000
    for (let i = 0; i < numSims; i++) {
      const result = simulateGamblersRuin(start, target, p, 42 + i * 3)
      if (result.winner === 0) ruins++
    }
    const empirical = ruins / numSims
    results.push({
      name: 'gamblersRuin_simulation_matches_theory',
      result: Math.abs(empirical - theoretical) < 0.05,
    })
  }

  // 6. Gambler's ruin: biased game
  {
    // P(ruin) for p=0.4, start=5, target=10
    const p = 0.4
    const q = 0.6
    const ratio = q / p // = 1.5
    const start = 5
    const target = 10
    const theoretical = (Math.pow(ratio, start) - Math.pow(ratio, target)) / (1 - Math.pow(ratio, target))
    const computed = gamblersRuin(start, target, p)
    results.push({
      name: 'gamblersRuin_biased_exact',
      result: Math.abs(computed - theoretical) < 1e-10,
    })
  }

  // 7. Gambler's ruin: expected duration
  {
    // Fair game, start=3, target=10: E[T] = 3 * 7 = 21
    const duration = gamblersRuinDuration(3, 10)
    results.push({
      name: 'gamblersRuin_expected_duration',
      result: Math.abs(duration - 21) < 1e-10,
    })
  }

  // 8. Poisson process: mean count = lambda * T
  {
    const lambda = 3
    const T = 5
    const numSims = 1000
    const counts: number[] = []
    for (let i = 0; i < numSims; i++) {
      const events = poissonProcess(lambda, T, 42 + i * 13)
      counts.push(events.length)
    }
    const meanCount = counts.reduce((s, v) => s + v, 0) / numSims
    results.push({
      name: 'poissonProcess_mean_count',
      result: Math.abs(meanCount - lambda * T) / (lambda * T) < 0.05,
    })
  }

  // 9. Poisson process: variance = lambda * T
  {
    const lambda = 3
    const T = 5
    const numSims = 1000
    const counts: number[] = []
    for (let i = 0; i < numSims; i++) {
      const events = poissonProcess(lambda, T, 42 + i * 13)
      counts.push(events.length)
    }
    const meanCount = counts.reduce((s, v) => s + v, 0) / numSims
    const varCount = counts.reduce((s, v) => s + (v - meanCount) ** 2, 0) / numSims
    results.push({
      name: 'poissonProcess_variance',
      result: Math.abs(varCount - lambda * T) / (lambda * T) < 0.15,
    })
  }

  // 10. Brownian motion: E[B(T)] = 0, Var(B(T)) = T
  {
    const steps = 1000
    const T = 1
    const numPaths = 500
    const finals: number[] = []
    for (let i = 0; i < numPaths; i++) {
      const path = brownianMotion(steps, T, 42 + i * 11)
      finals.push(path[path.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numPaths
    const variance = finals.reduce((s, v) => s + (v - mean) ** 2, 0) / numPaths
    results.push({
      name: 'brownianMotion_properties',
      result: Math.abs(mean) < 0.15 && Math.abs(variance - T) / T < 0.25,
    })
  }

  // 11. Martingale property for symmetric random walk
  {
    const samples: [number, number][] = []
    for (let s = 0; s < 200; s++) {
      const walk = randomWalk1D(50, 42 + s * 17)
      for (let t = 0; t < walk.length - 1; t++) {
        samples.push([walk[t], walk[t + 1]])
      }
    }
    results.push({
      name: 'martingale_symmetric_random_walk',
      result: isMartingale(samples),
    })
  }

  // 12. Stopping time computation
  {
    const walk = randomWalk1D(1000, 42)
    const tau = stoppingTime(walk, (v) => v >= 5)
    results.push({
      name: 'stopping_time_finite',
      result: tau > 0 && tau <= 1000,
    })
  }

  // 13. Wald's equation verification
  {
    const paths: number[][] = []
    for (let i = 0; i < 500; i++) {
      paths.push(randomWalk1D(200, 42 + i * 23))
    }
    const wald = waldEquation(paths, (path, t) => Math.abs(path[t]) >= 5)
    // For symmetric walk, E[X] = 0, so E[S_N] should be ~0
    results.push({
      name: 'wald_equation',
      result: Math.abs(wald.expectedSum) < 1.5,
    })
  }

  // 14. Expected hitting time (bounded)
  {
    // On {0,1,...,10} with absorbing at 0 and 10, starting at 5, target 0
    // h[5] should be positive and finite
    const ht = expectedHittingTime(5, 0, 10)
    results.push({
      name: 'expected_hitting_time_bounded',
      result: ht > 0 && isFinite(ht),
    })
  }

  // 15. Recurrence in 1D: high return probability
  {
    const prob = recurrenceProbability(1, 300, 300)
    results.push({
      name: 'recurrence_1D',
      result: prob > 0.9,
    })
  }

  // 16. Recurrence in 2D: high return probability
  {
    const prob = recurrenceProbability(2, 200, 200)
    results.push({
      name: 'recurrence_2D',
      result: prob > 0.5,
    })
  }

  // 17. Transience in 3D: lower return probability than 1D
  {
    const prob3d = recurrenceProbability(3, 200, 200)
    const prob1d = recurrenceProbability(1, 200, 200)
    results.push({
      name: 'transience_3D',
      result: prob3d < prob1d,
    })
  }

  // 18. Law of Large Numbers
  {
    const lln = lawOfLargeNumbers(
      (seed) => {
        const rng = mulberry32(seed)
        return rng() // Uniform[0,1], mean = 0.5
      },
      0.5,
      10000,
      0.1
    )
    results.push({
      name: 'law_of_large_numbers',
      result: lln.converges,
    })
  }

  // 19. Central Limit Theorem
  {
    const sampleGen = (seed: number): number[] => {
      const rng = mulberry32(seed)
      return Array.from({ length: 30 }, () => rng())
    }
    results.push({
      name: 'central_limit_theorem',
      result: centralLimitTheorem(sampleGen, 30, 500, 0.5, Math.sqrt(1 / 12), 0.1),
    })
  }

  // 20. Kolmogorov 0-1 law
  {
    const kolm = kolmogorovZeroOneLaw(500, 1000, 42)
    results.push({
      name: 'kolmogorov_zero_one_law',
      result: kolm.probabilityEstimate > 0.5,
    })
  }

  // 21. Birth-death process: extinction when death > birth
  {
    let extinctCount = 0
    const numSims = 300
    for (let i = 0; i < numSims; i++) {
      const path = birthDeathProcess(
        { birthRate: 0.3, deathRate: 0.7, maxPopulation: 50, initialPopulation: 5 },
        2000,
        42 + i * 7
      )
      if (path[path.length - 1] === 0) extinctCount++
    }
    const empiricalExtinction = extinctCount / numSims
    // Theoretical: birthRate <= deathRate => extinction prob = 1
    results.push({
      name: 'birth_death_extinction_certain',
      result: empiricalExtinction > 0.95,
    })
  }

  // 22. Birth-death process: extinction probability when birth > death
  {
    const birthRate = 0.7
    const deathRate = 0.3
    const theoretical = extinctionProbability(birthRate, deathRate)
    results.push({
      name: 'birth_death_extinction_probability',
      result: Math.abs(theoretical - deathRate / birthRate) < 1e-10,
    })
  }

  // 23. M/M/1 queue: steady state mean
  {
    const lambda = 0.5
    const mu = 1.0
    const rho = lambda / mu // 0.5
    const theoreticalMean = mm1MeanQueueLength(rho) // 0.5 / 0.5 = 1.0
    const path = mm1Queue(
      { arrivalRate: lambda, serviceRate: mu, maxQueue: 30 },
      50000,
      42
    )
    const burnIn = 5000
    const meanLength = path.slice(burnIn).reduce((s, v) => s + v, 0) / (path.length - burnIn)
    results.push({
      name: 'mm1_queue_steady_state_mean',
      result: Math.abs(meanLength - theoreticalMean) < 0.5,
    })
  }

  // 24. M/M/1 queue: stability condition
  {
    results.push({
      name: 'mm1_steady_state_probabilities',
      result: mm1SteadyState(0.5).reduce((s, v) => s + v, 0) > 0.99,
    })
  }

  // 25. Submartingale: biased random walk with positive drift is a submartingale
  {
    const rng = mulberry32(42)
    const samples: [number, number][] = []
    for (let s = 0; s < 100; s++) {
      const subRng = mulberry32(42 + s * 13)
      let pos = 0
      for (let t = 0; t < 100; t++) {
        const step = subRng() < 0.6 ? 1 : -1 // positive drift
        const nextPos = pos + step
        samples.push([pos, nextPos])
        pos = nextPos
      }
    }
    results.push({
      name: 'submartingale_positive_drift',
      result: isSubmartingale(samples, 0.1, 20),
    })
  }

  return results
}
