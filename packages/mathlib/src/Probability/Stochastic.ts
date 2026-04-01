/**
 * Stochastic Processes: Markov chains, martingales, Brownian motion, etc.
 * Inspired by mathlib4's Probability.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createStochasticEnv(): Environment {
  const env = Environment.empty()
  env.axiom('StochasticProcess', eSort(lvlSucc(lvlZero)))
  env.axiom('MarkovChain', eSort(lvlSucc(lvlZero)))
  env.axiom('Martingale', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Deterministic pseudo-random number generator (Mulberry32)
// ---------------------------------------------------------------------------

function mulberry32(seed: number): () => number {
  let state = seed | 0
  return () => {
    state = (state + 0x6D2B79F5) | 0
    let t = Math.imul(state ^ (state >>> 15), 1 | state)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

// ---------------------------------------------------------------------------
// Matrix helpers
// ---------------------------------------------------------------------------

type Matrix = number[][]

function matMul(A: Matrix, B: Matrix): Matrix {
  const n = A.length
  const m = B[0].length
  const p = B.length
  const C: Matrix = Array.from({ length: n }, () => new Array(m).fill(0))
  for (let i = 0; i < n; i++)
    for (let j = 0; j < m; j++)
      for (let k = 0; k < p; k++)
        C[i][j] += A[i][k] * B[k][j]
  return C
}

function matVec(M: Matrix, v: number[]): number[] {
  const n = M.length
  const res = new Array(n).fill(0)
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++)
      res[i] += M[i][j] * v[j]
  return res
}

function matPower(M: Matrix, k: number): Matrix {
  const n = M.length
  let result: Matrix = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))
  )
  let base = M
  let exp = k
  while (exp > 0) {
    if (exp % 2 === 1) result = matMul(result, base)
    base = matMul(base, base)
    exp = Math.floor(exp / 2)
  }
  return result
}

// ---------------------------------------------------------------------------
// Markov Chain
// ---------------------------------------------------------------------------

export interface MarkovChain {
  /** Number of states */
  n: number
  /** Transition matrix P[i][j] = P(X_{t+1}=j | X_t=i) */
  P: Matrix
  /** Optional state labels */
  labels?: string[]
}

/** Create a Markov chain from a transition matrix (rows must sum to 1). */
export function createMarkovChain(P: Matrix, labels?: string[]): MarkovChain {
  const n = P.length
  return { n, P, labels }
}

/** Simulate n steps of a Markov chain starting from state `start`. */
export function simulateMarkovChain(
  chain: MarkovChain,
  start: number,
  steps: number,
  seed: number = 42
): number[] {
  const rng = mulberry32(seed)
  const path: number[] = [start]
  let current = start
  for (let t = 0; t < steps; t++) {
    const r = rng()
    let cumProb = 0
    let next = current
    for (let j = 0; j < chain.n; j++) {
      cumProb += chain.P[current][j]
      if (r < cumProb) {
        next = j
        break
      }
    }
    path.push(next)
    current = next
  }
  return path
}

/**
 * Find the stationary distribution via the eigenvalue/power-iteration method.
 * Solves pi * P = pi, i.e. (P^T - I) pi = 0 with sum(pi) = 1.
 * We use power iteration on P^T which converges for ergodic chains.
 */
export function stationaryDistribution(chain: MarkovChain): number[] {
  const n = chain.n
  // Start with uniform distribution
  let pi = new Array(n).fill(1 / n)
  // Power iteration: pi_{k+1} = P^T * pi_k, then normalize
  const PT: Matrix = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => chain.P[j][i])
  )
  for (let iter = 0; iter < 10000; iter++) {
    const newPi = matVec(PT, pi)
    const sum = newPi.reduce((s, v) => s + v, 0)
    for (let i = 0; i < n; i++) newPi[i] /= sum
    let maxDiff = 0
    for (let i = 0; i < n; i++)
      maxDiff = Math.max(maxDiff, Math.abs(newPi[i] - pi[i]))
    pi = newPi
    if (maxDiff < 1e-12) break
  }
  return pi
}

/**
 * Check if a Markov chain is ergodic (irreducible + aperiodic).
 * We check:
 *  - Irreducible: P^n has all positive entries for some n (check up to n^2).
 *  - Aperiodic: the GCD of return times to each state is 1.
 */
export function isErgodic(chain: MarkovChain): boolean {
  const n = chain.n

  // Check irreducibility: find states reachable from state 0
  const reachable = new Set<number>()
  reachable.add(0)
  let changed = true
  while (changed) {
    changed = false
    for (const s of reachable) {
      for (let j = 0; j < n; j++) {
        if (chain.P[s][j] > 0 && !reachable.has(j)) {
          reachable.add(j)
          changed = true
        }
      }
    }
  }
  if (reachable.size !== n) return false

  // Also check that every state can reach every other state
  for (let start = 1; start < n; start++) {
    const reachSet = new Set<number>()
    reachSet.add(start)
    let ch = true
    while (ch) {
      ch = false
      for (const s of reachSet) {
        for (let j = 0; j < n; j++) {
          if (chain.P[s][j] > 0 && !reachSet.has(j)) {
            reachSet.add(j)
            ch = true
          }
        }
      }
    }
    if (reachSet.size !== n) return false
  }

  // Check aperiodicity: for each state, find the GCD of lengths of all
  // cycles returning to it. If GCD = 1 for all states, chain is aperiodic.
  for (let s = 0; s < n; s++) {
    // Find cycle lengths using BFS
    const cycleLengths: number[] = []
    // Check direct self-loop first
    if (chain.P[s][s] > 0) return true // self-loop implies aperiodic for this state

    // BFS to find paths from s back to s of various lengths
    const visited: Map<number, number> = new Map() // state -> distance
    const queue: number[] = [s]
    visited.set(s, 0)
    const head = { val: 0 }
    while (head.val < queue.length) {
      const curr = queue[head.val++]
      const dist = visited.get(curr)!
      if (dist > n * 2) break // limit search
      for (let j = 0; j < n; j++) {
        if (chain.P[curr][j] > 0) {
          if (j === s && dist + 1 > 0) {
            cycleLengths.push(dist + 1)
          }
          if (!visited.has(j)) {
            visited.set(j, dist + 1)
            queue.push(j)
          }
        }
      }
    }

    if (cycleLengths.length === 0) return false
    let g = cycleLengths[0]
    for (let i = 1; i < cycleLengths.length; i++) {
      g = gcd(g, cycleLengths[i])
    }
    if (g !== 1) return false
  }

  return true
}

function gcd(a: number, b: number): number {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

/**
 * Compute the expected hitting time from state `from` to state `target`.
 * Solves: h[target] = 0, h[i] = 1 + sum_j P[i][j] * h[j] for i != target.
 * This is a system of linear equations solved via iteration.
 */
export function hittingTime(chain: MarkovChain, from: number, target: number): number {
  if (from === target) return 0
  const n = chain.n
  // h[target] = 0, solve for others via Gauss-Seidel iteration
  const h = new Array(n).fill(0)
  // Initialize with large values
  for (let i = 0; i < n; i++) h[i] = i === target ? 0 : 1

  for (let iter = 0; iter < 10000; iter++) {
    let maxDiff = 0
    for (let i = 0; i < n; i++) {
      if (i === target) continue
      const newVal = 1 + chain.P[i].reduce((sum, pij, j) => sum + pij * h[j], 0)
      maxDiff = Math.max(maxDiff, Math.abs(newVal - h[i]))
      h[i] = newVal
    }
    if (maxDiff < 1e-12) break
  }
  return h[from]
}

// ---------------------------------------------------------------------------
// Random Walk (1D)
// ---------------------------------------------------------------------------

/**
 * Simulate a 1D symmetric random walk of `steps` steps starting at 0.
 * Each step is +1 or -1 with equal probability.
 */
export function randomWalk(steps: number, seed: number = 42): number[] {
  const rng = mulberry32(seed)
  const path: number[] = [0]
  let pos = 0
  for (let i = 0; i < steps; i++) {
    pos += rng() < 0.5 ? 1 : -1
    path.push(pos)
  }
  return path
}

// ---------------------------------------------------------------------------
// Poisson Process
// ---------------------------------------------------------------------------

/**
 * Simulate a Poisson process with rate `lambda` over time interval [0, T].
 * Returns an array of event times.
 */
export function poissonProcess(lambda: number, T: number, seed: number = 42): number[] {
  const rng = mulberry32(seed)
  const events: number[] = []
  let t = 0
  while (true) {
    // Exponential inter-arrival time via inverse CDF: -ln(U)/lambda
    const u = rng()
    const dt = -Math.log(u) / lambda
    t += dt
    if (t > T) break
    events.push(t)
  }
  return events
}

// ---------------------------------------------------------------------------
// Brownian Motion (discrete approximation)
// ---------------------------------------------------------------------------

/**
 * Simulate Brownian motion via discrete approximation.
 * Returns array of positions at equally spaced times in [0, T].
 */
export function brownianMotion(
  steps: number,
  T: number = 1,
  seed: number = 42
): number[] {
  const rng = mulberry32(seed)
  const dt = T / steps
  const sqrtDt = Math.sqrt(dt)
  const path: number[] = [0]
  let pos = 0
  for (let i = 0; i < steps; i++) {
    // Box-Muller for approximate normal (using two uniform samples)
    const u1 = rng()
    const u2 = rng()
    const z = Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2)
    pos += sqrtDt * z
    path.push(pos)
  }
  return path
}

// ---------------------------------------------------------------------------
// Martingale
// ---------------------------------------------------------------------------

/**
 * Numerically check if a process satisfies the martingale property.
 * Given samples of (X_t, X_{t+1}) pairs, checks that E[X_{t+1} | X_t] = X_t
 * approximately. We group samples by the exact value of X_t and check that
 * the conditional expectation E[X_{t+1} | X_t = x] is close to x.
 *
 * @param samples Array of [X_t, X_{t+1}] pairs
 * @param tolerance Maximum allowed deviation from martingale property
 * @param minSamples Minimum samples in a group to be checked
 */
export function isMartingale(
  samples: [number, number][],
  tolerance: number = 0.3,
  minSamples: number = 20
): boolean {
  if (samples.length === 0) return true

  // Group by exact X_t value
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

  // For each group with enough samples, check E[X_{t+1} | X_t=x] ~ x
  // Use an adaptive tolerance: tolerance + 2*SE, where SE = std/sqrt(n)
  for (const [xt, g] of groups) {
    if (g.count < minSamples) continue
    const condExp = g.sum / g.count
    const condVar = g.sumSq / g.count - condExp * condExp
    const se = Math.sqrt(Math.max(0, condVar) / g.count)
    // Allow tolerance + 2 standard errors (95% CI)
    const adaptiveTol = tolerance + 2 * se
    if (Math.abs(condExp - xt) > adaptiveTol) return false
  }
  return true
}

/**
 * Verify the optional stopping theorem.
 * For a martingale X_t and stopping time tau, E[X_tau] = E[X_0].
 * We check this numerically by simulating paths with a given stopping rule.
 */
export function optionalStopping(
  paths: number[][],
  stoppingRule: (path: number[], t: number) => boolean,
  tolerance: number = 0.1
): boolean {
  const stoppedValues: number[] = []
  for (const path of paths) {
    let stopTime = path.length - 1
    for (let t = 0; t < path.length; t++) {
      if (stoppingRule(path, t)) {
        stopTime = t
        break
      }
    }
    stoppedValues.push(path[stopTime])
  }
  const meanStopped = stoppedValues.reduce((s, v) => s + v, 0) / stoppedValues.length
  // X_0 = 0 for our simulations
  return Math.abs(meanStopped - 0) < tolerance
}

// ---------------------------------------------------------------------------
// Monte Carlo Integration
// ---------------------------------------------------------------------------

/**
 * Estimate integral of f over [a, b] via Monte Carlo with n samples.
 */
export function monteCarloIntegration(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number,
  seed: number = 42
): number {
  const rng = mulberry32(seed)
  let sum = 0
  for (let i = 0; i < n; i++) {
    const x = a + (b - a) * rng()
    sum += f(x)
  }
  return ((b - a) / n) * sum
}

/**
 * Monte Carlo integration with importance sampling.
 * Uses proposal distribution g(x) uniform on [a, b] with bias toward
 * regions where |f(x)| is large.
 */
export function importanceSampling(
  f: (x: number) => number,
  g: (x: number) => number,  // proposal density (must be > 0 where f != 0)
  gSample: () => number,     // sampler from g
  n: number
): number {
  let sum = 0
  for (let i = 0; i < n; i++) {
    const x = gSample()
    const gx = g(x)
    if (gx === 0) continue
    sum += f(x) / gx
  }
  return sum / n
}

// ---------------------------------------------------------------------------
// Inequality verification
// ---------------------------------------------------------------------------

const EPS = 1e-4

/**
 * Verify Markov's inequality:
 * For non-negative X, P(X >= a) <= E[X]/a
 */
export function markovInequality(
  samples: number[],
  a: number,
  tolerance: number = EPS
): boolean {
  const n = samples.length
  const mean = samples.reduce((s, v) => s + v, 0) / n
  const probAbove = samples.filter(v => v >= a).length / n
  return probAbove <= mean / a + tolerance
}

/**
 * Verify Chebyshev's inequality:
 * P(|X - mu| >= k*sigma) <= 1/k^2
 */
export function chebyshevInequality(
  samples: number[],
  k: number,
  tolerance: number = EPS
): boolean {
  const n = samples.length
  const mean = samples.reduce((s, v) => s + v, 0) / n
  const variance = samples.reduce((s, v) => s + (v - mean) ** 2, 0) / n
  const sigma = Math.sqrt(variance)
  if (sigma === 0) return true
  const probOutside = samples.filter(v => Math.abs(v - mean) >= k * sigma).length / n
  return probOutside <= 1 / (k * k) + tolerance
}

/**
 * Verify the Central Limit Theorem: sample means should be approximately
 * normally distributed. We check that the sample mean of means is close to
 * the population mean, and the standard error is approximately sigma/sqrt(n).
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

  // Check mean of sample means
  const grandMean = sampleMeans.reduce((s, v) => s + v, 0) / numSamples
  const meanError = Math.abs(grandMean - expectedMean)
  if (meanError > tolerance) return false

  // Check std of sample means is approximately sigma / sqrt(n)
  const actualStd = Math.sqrt(
    sampleMeans.reduce((s, v) => s + (v - grandMean) ** 2, 0) / numSamples
  )
  const expectedSE = expectedStd / Math.sqrt(sampleSize)
  const stdRatio = actualStd / expectedSE
  if (stdRatio < 0.7 || stdRatio > 1.4) return false

  return true
}

// ---------------------------------------------------------------------------
// Theorem runner
// ---------------------------------------------------------------------------

export function runStochasticTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Stationary distribution is invariant: pi * P = pi
  {
    const chain = createMarkovChain([
      [0.7, 0.3],
      [0.4, 0.6],
    ])
    const pi = stationaryDistribution(chain)
    const piP = matVec(chain.P, pi).map((_, i) => {
      // pi * P means sum_j pi[j] * P[j][i]
      let s = 0
      for (let j = 0; j < chain.n; j++) s += pi[j] * chain.P[j][i]
      return s
    })
    const invariant = pi.every((v, i) => Math.abs(v - piP[i]) < EPS)
    results.push({ name: 'stationaryDistribution_invariant', result: invariant })
  }

  // 2. Stationary distribution sums to 1
  {
    const chain = createMarkovChain([
      [0.7, 0.3],
      [0.4, 0.6],
    ])
    const pi = stationaryDistribution(chain)
    results.push({
      name: 'stationaryDistribution_sums_to_1',
      result: Math.abs(pi.reduce((s, v) => s + v, 0) - 1) < EPS,
    })
  }

  // 3. Markov chain reaches equilibrium (empirical distribution converges)
  {
    const chain = createMarkovChain([
      [0.7, 0.3],
      [0.4, 0.6],
    ])
    const pi = stationaryDistribution(chain)
    // Simulate many steps, discard burn-in
    const steps = 50000
    const path = simulateMarkovChain(chain, 0, steps, 123)
    const burnIn = 5000
    const counts = new Array(chain.n).fill(0)
    for (let t = burnIn; t < path.length; t++) {
      counts[path[t]]++
    }
    const total = path.length - burnIn
    const empirical = counts.map(c => c / total)
    const converges = pi.every((v, i) => Math.abs(v - empirical[i]) < 0.02)
    results.push({ name: 'markovChain_equilibrium', result: converges })
  }

  // 4. Ergodic chain detection
  {
    const ergodic = createMarkovChain([
      [0.5, 0.5],
      [0.5, 0.5],
    ])
    const nonErgodic = createMarkovChain([
      [1, 0],
      [0, 1],
    ])
    results.push({
      name: 'isErgodic_correct',
      result: isErgodic(ergodic) === true && isErgodic(nonErgodic) === false,
    })
  }

  // 5. Random walk properties: E[position] ~ 0, variance grows with steps
  {
    const steps = 1000
    const numWalks = 500
    const finalPositions: number[] = []
    for (let i = 0; i < numWalks; i++) {
      const walk = randomWalk(steps, 42 + i * 7)
      finalPositions.push(walk[walk.length - 1])
    }
    const mean = finalPositions.reduce((s, v) => s + v, 0) / numWalks
    const variance = finalPositions.reduce((s, v) => s + (v - mean) ** 2, 0) / numWalks
    // E[X_n] = 0, Var(X_n) = n = 1000
    const meanOk = Math.abs(mean) < 5 // loose bound for random
    const varOk = Math.abs(variance - steps) / steps < 0.2
    results.push({ name: 'randomWalk_properties', result: meanOk && varOk })
  }

  // 6. Poisson process: number of events ~ Poisson(lambda*T)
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
    // E[N] = lambda * T = 15
    const meanOk = Math.abs(meanCount - lambda * T) / (lambda * T) < 0.05
    // Variance should also be ~ lambda * T
    const varCount = counts.reduce((s, v) => s + (v - meanCount) ** 2, 0) / numSims
    const varOk = Math.abs(varCount - lambda * T) / (lambda * T) < 0.15
    results.push({ name: 'poissonProcess_properties', result: meanOk && varOk })
  }

  // 7. Brownian motion: E[B(T)] = 0, Var(B(T)) = T
  {
    const steps = 1000
    const T = 1
    const numPaths = 500
    const finalPositions: number[] = []
    for (let i = 0; i < numPaths; i++) {
      const path = brownianMotion(steps, T, 42 + i * 11)
      finalPositions.push(path[path.length - 1])
    }
    const mean = finalPositions.reduce((s, v) => s + v, 0) / numPaths
    const variance = finalPositions.reduce((s, v) => s + (v - mean) ** 2, 0) / numPaths
    const meanOk = Math.abs(mean) < 0.15
    const varOk = Math.abs(variance - T) / T < 0.25
    results.push({ name: 'brownianMotion_properties', result: meanOk && varOk })
  }

  // 8. Martingale property for fair random walk
  {
    // Fair random walk is a martingale: E[X_{t+1} | X_t] = X_t
    const samples: [number, number][] = []
    for (let s = 0; s < 200; s++) {
      const walk = randomWalk(50, 42 + s * 17)
      for (let t = 0; t < walk.length - 1; t++) {
        samples.push([walk[t], walk[t + 1]])
      }
    }
    results.push({ name: 'martingale_fairGame', result: isMartingale(samples) })
  }

  // 9. Optional stopping theorem for bounded stopping
  {
    const paths: number[][] = []
    for (let i = 0; i < 300; i++) {
      paths.push(randomWalk(200, 42 + i * 23))
    }
    // Stop at first time |X_t| >= 5, or at end
    const stopOk = optionalStopping(
      paths,
      (path, t) => Math.abs(path[t]) >= 5,
      0.5
    )
    results.push({ name: 'optionalStopping_theorem', result: stopOk })
  }

  // 10. Markov inequality
  {
    // Generate non-negative samples from exponential-like distribution
    const rng = mulberry32(99)
    const samples: number[] = []
    for (let i = 0; i < 10000; i++) {
      samples.push(-Math.log(1 - rng()) as number) // Exp(1)
    }
    results.push({ name: 'markovInequality', result: markovInequality(samples, 3) })
  }

  // 11. Chebyshev inequality
  {
    const rng = mulberry32(77)
    const samples: number[] = []
    for (let i = 0; i < 10000; i++) {
      // Standard normal samples via Box-Muller
      const u1 = rng()
      const u2 = rng()
      samples.push(Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2))
    }
    results.push({ name: 'chebyshevInequality', result: chebyshevInequality(samples, 2) })
  }

  // 12. Central limit theorem
  {
    // Generate sample means of uniform[0,1] samples
    // E[Uniform] = 0.5, Var(Uniform) = 1/12
    const sampleGen = (seed: number): number[] => {
      const rng = mulberry32(seed)
      return Array.from({ length: 30 }, () => rng())
    }
    results.push({
      name: 'centralLimitTheorem',
      result: centralLimitTheorem(sampleGen, 30, 500, 0.5, Math.sqrt(1 / 12), 0.1),
    })
  }

  // 13. Hitting time for a simple chain
  {
    // 3-state chain where hitting time from 0 to 2 can be computed
    const chain = createMarkovChain([
      [0.5, 0.5, 0],
      [0.3, 0.4, 0.3],
      [0, 0, 1],
    ])
    // State 2 is absorbing, hitting time from 0 should be finite and positive
    const ht = hittingTime(chain, 0, 2)
    results.push({
      name: 'hittingTime_finite',
      result: ht > 0 && isFinite(ht),
    })
  }

  // 14. Monte Carlo integration
  {
    // Integrate x^2 from 0 to 1 = 1/3
    const estimate = monteCarloIntegration(
      (x: number) => x * x,
      0,
      1,
      100000,
      42
    )
    results.push({
      name: 'monteCarloIntegration',
      result: Math.abs(estimate - 1 / 3) < 0.01,
    })
  }

  return results
}
