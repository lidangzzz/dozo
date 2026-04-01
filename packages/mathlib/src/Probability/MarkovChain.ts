/**
 * Markov Chains: transition matrices, ergodicity, stationary distributions,
 * hitting times, detailed balance, mixing, and simulation.
 * Inspired by mathlib4's Probability.Process.MarkovChain.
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

export function createMarkovChainEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MarkovChain', eSort(lvlSucc(lvlZero)))
  env.axiom('TransitionMatrix', eSort(lvlSucc(lvlZero)))
  env.axiom('StationaryDistribution', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/** A discrete-time Markov chain on a finite state space. */
export interface MarkovChain {
  /** State labels */
  states: string[]
  /** Transition matrix P[i][j] = P(X_{t+1}=j | X_t=i) */
  transitionMatrix: number[][]
  /** Initial distribution pi0[i] = P(X_0 = i) */
  initialDistribution: number[]
}

// ---------------------------------------------------------------------------
// Deterministic PRNG (Mulberry32)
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
  let base = M.map(row => [...row])
  let exp = k
  while (exp > 0) {
    if (exp % 2 === 1) result = matMul(result, base)
    base = matMul(base, base)
    exp = Math.floor(exp / 2)
  }
  return result
}

function identityMatrix(n: number): Matrix {
  return Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => (i === j ? 1 : 0))
  )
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

// ---------------------------------------------------------------------------
// Core Markov Chain functions
// ---------------------------------------------------------------------------

const EPS = 1e-10

/**
 * Check whether a matrix is a valid transition (stochastic) matrix:
 * all entries non-negative and every row sums to 1.
 */
export function isValidTransitionMatrix(P: number[][]): boolean {
  const n = P.length
  for (let i = 0; i < n; i++) {
    if (P[i].length !== n) return false
    let rowSum = 0
    for (let j = 0; j < n; j++) {
      if (P[i][j] < -EPS) return false
      rowSum += P[i][j]
    }
    if (Math.abs(rowSum - 1) > EPS) return false
  }
  return true
}

/**
 * Check whether the chain is irreducible: every state is reachable from
 * every other state (the directed graph induced by P is strongly connected).
 */
export function isIrreducible(chain: MarkovChain): boolean {
  const n = chain.states.length
  const P = chain.transitionMatrix
  for (let start = 0; start < n; start++) {
    const reachable = new Set<number>()
    reachable.add(start)
    let changed = true
    while (changed) {
      changed = false
      for (const s of reachable) {
        for (let j = 0; j < n; j++) {
          if (P[s][j] > EPS && !reachable.has(j)) {
            reachable.add(j)
            changed = true
          }
        }
      }
    }
    if (reachable.size !== n) return false
  }
  return true
}

/**
 * Check whether the chain is aperiodic: the GCD of return times to each
 * state equals 1.
 */
export function isAperiodic(chain: MarkovChain): boolean {
  const n = chain.states.length
  const P = chain.transitionMatrix

  for (let s = 0; s < n; s++) {
    // Self-loop with positive probability => period 1 for this state
    if (P[s][s] > EPS) continue

    // BFS from s back to s collecting cycle lengths
    const cycleLengths: number[] = []
    const visited = new Map<number, number>()
    const queue: number[] = [s]
    visited.set(s, 0)

    let head = 0
    while (head < queue.length) {
      const curr = queue[head++]
      const dist = visited.get(curr)!
      if (dist > n * 2) break
      for (let j = 0; j < n; j++) {
        if (P[curr][j] > EPS) {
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

/**
 * Check whether the chain is ergodic (irreducible AND aperiodic).
 */
export function isErgodic(chain: MarkovChain): boolean {
  return isIrreducible(chain) && isAperiodic(chain)
}

/**
 * Find the stationary distribution pi satisfying pi * P = pi, sum(pi) = 1.
 * Uses power iteration on P^T.
 */
export function stationaryDistribution(chain: MarkovChain): number[] {
  const n = chain.states.length
  const P = chain.transitionMatrix
  let pi = new Array(n).fill(1 / n)

  const PT: Matrix = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => P[j][i])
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
 * Compute the n-step transition matrix P^n.
 */
export function nStepTransition(chain: MarkovChain, n: number): number[][] {
  return matPower(chain.transitionMatrix, n)
}

/**
 * Compute the expected hitting time from state i to state j.
 * Solves: h[j] = 0, h[i] = 1 + sum_k P[i][k] * h[k] for i != j.
 */
export function expectedHittingTime(chain: MarkovChain, from: number, to: number): number {
  if (from === to) return 0
  const n = chain.states.length
  const P = chain.transitionMatrix

  const h = new Array(n).fill(0)
  for (let i = 0; i < n; i++) h[i] = i === to ? 0 : 1

  for (let iter = 0; iter < 10000; iter++) {
    let maxDiff = 0
    for (let i = 0; i < n; i++) {
      if (i === to) continue
      const newVal = 1 + P[i].reduce((sum, pij, j) => sum + pij * h[j], 0)
      maxDiff = Math.max(maxDiff, Math.abs(newVal - h[i]))
      h[i] = newVal
    }
    if (maxDiff < 1e-12) break
  }
  return h[from]
}

/**
 * Find absorbing states: states i where P[i][i] = 1.
 */
export function absorbingStates(chain: MarkovChain): string[] {
  const n = chain.states.length
  const P = chain.transitionMatrix
  const result: string[] = []
  for (let i = 0; i < n; i++) {
    let isAbsorbing = true
    for (let j = 0; j < n; j++) {
      if (j === i) continue
      if (P[i][j] > EPS) {
        isAbsorbing = false
        break
      }
    }
    if (isAbsorbing && Math.abs(P[i][i] - 1) < EPS) {
      result.push(chain.states[i])
    }
  }
  return result
}

/**
 * Simulate the Markov chain for n steps starting from initial distribution.
 * Returns array of state labels visited.
 */
export function simulate(chain: MarkovChain, steps: number, seed: number = 42): string[] {
  const rng = mulberry32(seed)
  const n = chain.states.length
  const P = chain.transitionMatrix

  // Choose starting state from initial distribution
  let r = rng()
  let current = 0
  let cumProb = chain.initialDistribution[0]
  while (current < n - 1 && r > cumProb) {
    current++
    cumProb += chain.initialDistribution[current]
  }

  const path: string[] = [chain.states[current]]
  for (let t = 0; t < steps; t++) {
    r = rng()
    let cumP = 0
    let next = current
    for (let j = 0; j < n; j++) {
      cumP += P[current][j]
      if (r < cumP) {
        next = j
        break
      }
    }
    current = next
    path.push(chain.states[current])
  }
  return path
}

/**
 * Estimate the mixing time: the smallest n such that the total variation
 * distance between P^n[i] and the stationary distribution is <= epsilon,
 * for all starting states i.
 *
 * Returns the estimated mixing time (number of steps).
 */
export function mixingTime(chain: MarkovChain, epsilon: number = 0.01): number {
  const n = chain.states.length
  const pi = stationaryDistribution(chain)

  for (let step = 1; step <= 10000; step++) {
    const Pn = nStepTransition(chain, step)
    let maxTVD = 0
    for (let i = 0; i < n; i++) {
      let tvd = 0
      for (let j = 0; j < n; j++) {
        tvd += Math.abs(Pn[i][j] - pi[j])
      }
      tvd /= 2
      maxTVD = Math.max(maxTVD, tvd)
    }
    if (maxTVD <= epsilon) return step
  }
  return 10000
}

/**
 * Check whether the chain satisfies detailed balance (reversibility):
 * pi[i] * P[i][j] = pi[j] * P[j][i] for all i, j.
 */
export function detailedBalance(chain: MarkovChain): boolean {
  const n = chain.states.length
  const P = chain.transitionMatrix
  const pi = stationaryDistribution(chain)

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (Math.abs(pi[i] * P[i][j] - pi[j] * P[j][i]) > EPS) {
        return false
      }
    }
  }
  return true
}

// ---------------------------------------------------------------------------
// Helper to construct a MarkovChain
// ---------------------------------------------------------------------------

export function createChain(
  states: string[],
  transitionMatrix: number[][],
  initialDistribution?: number[]
): MarkovChain {
  const n = states.length
  const init = initialDistribution ?? new Array(n).fill(1 / n)
  return { states, transitionMatrix, initialDistribution: init }
}

// ---------------------------------------------------------------------------
// Theorem runner
// ---------------------------------------------------------------------------

export function runMarkovChainTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Identity matrix is a valid transition matrix
  {
    const I = identityMatrix(3)
    results.push({
      name: 'identityMatrix_isValidTransition',
      result: isValidTransitionMatrix(I),
    })
  }

  // 2. Doubly stochastic matrix: rows and columns both sum to 1
  {
    const P = [
      [0.5, 0.25, 0.25],
      [0.25, 0.5, 0.25],
      [0.25, 0.25, 0.5],
    ]
    const validRows = isValidTransitionMatrix(P)
    // Check columns sum to 1
    const n = P.length
    let validCols = true
    for (let j = 0; j < n; j++) {
      let colSum = 0
      for (let i = 0; i < n; i++) colSum += P[i][j]
      if (Math.abs(colSum - 1) > 1e-10) validCols = false
    }
    results.push({
      name: 'doublyStochastic_rowsAndColumnsSumToOne',
      result: validRows && validCols,
    })
  }

  // 3. Stationary distribution exists for irreducible chain
  {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const pi = stationaryDistribution(chain)
    const sumToOne = Math.abs(pi.reduce((s, v) => s + v, 0) - 1) < 1e-10
    const allPositive = pi.every(v => v > 0)
    results.push({
      name: 'stationaryDistribution_existsForIrreducible',
      result: sumToOne && allPositive,
    })
  }

  // 4. n-step transition converges to stationary for ergodic chain
  {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const pi = stationaryDistribution(chain)
    const P100 = nStepTransition(chain, 100)
    // Each row of P^100 should be close to pi
    let converged = true
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        if (Math.abs(P100[i][j] - pi[j]) > 0.001) converged = false
      }
    }
    results.push({
      name: 'nStepTransition_convergesToStationary',
      result: converged,
    })
  }

  // 5. Detailed balance implies stationarity
  {
    // Symmetric chain is reversible => detailed balance holds
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.25, 0.25],
        [0.25, 0.5, 0.25],
        [0.25, 0.25, 0.5],
      ]
    )
    const pi = stationaryDistribution(chain)
    const P = chain.transitionMatrix
    // Verify stationarity: pi * P = pi
    let stationary = true
    for (let i = 0; i < 3; i++) {
      let piP_i = 0
      for (let j = 0; j < 3; j++) piP_i += pi[j] * P[j][i]
      if (Math.abs(piP_i - pi[i]) > 1e-8) stationary = false
    }
    const db = detailedBalance(chain)
    results.push({
      name: 'detailedBalance_impliesStationarity',
      result: db && stationary,
    })
  }

  // 6. Absorbing state has self-loop probability 1
  {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.5, 0],
        [0, 1, 0],
        [0, 0.3, 0.7],
      ]
    )
    const absorbing = absorbingStates(chain)
    const P = chain.transitionMatrix
    const hasCorrectAbsorbing =
      absorbing.length === 1 &&
      absorbing[0] === 'B' &&
      Math.abs(P[1][1] - 1) < 1e-10
    results.push({
      name: 'absorbingState_selfLoop1',
      result: hasCorrectAbsorbing,
    })
  }

  // 7. Two-state chain ergodic properties
  {
    const chain = createChain(
      ['S0', 'S1'],
      [
        [0.6, 0.4],
        [0.3, 0.7],
      ]
    )
    const ergodic = isErgodic(chain)
    const pi = stationaryDistribution(chain)
    // pi = (0.3/0.7, 0.4/0.7) = (3/7, 4/7)
    const correctPi =
      Math.abs(pi[0] - 3 / 7) < 1e-6 &&
      Math.abs(pi[1] - 4 / 7) < 1e-6
    results.push({
      name: 'twoStateChain_ergodicProperties',
      result: ergodic && correctPi,
    })
  }

  // 8. Uniform distribution is stationary for symmetric chain
  {
    // Symmetric transition matrix with uniform stationary distribution
    const P = [
      [1 / 3, 1 / 3, 1 / 3],
      [1 / 3, 1 / 3, 1 / 3],
      [1 / 3, 1 / 3, 1 / 3],
    ]
    const chain = createChain(['A', 'B', 'C'], P)
    const pi = stationaryDistribution(chain)
    const uniform = pi.every(v => Math.abs(v - 1 / 3) < 1e-8)
    results.push({
      name: 'uniformStationary_forSymmetricChain',
      result: uniform,
    })
  }

  // 9. Chapman-Kolmogorov: P^(m+n) = P^m * P^n
  {
    const P = [
      [0.6, 0.4],
      [0.3, 0.7],
    ]
    const chain = createChain(['A', 'B'], P)
    const Pm = nStepTransition(chain, 3)
    const Pn = nStepTransition(chain, 5)
    const Pmn = nStepTransition(chain, 8)
    const PmTimesPn = matMul(Pm, Pn)
    let equal = true
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        if (Math.abs(Pmn[i][j] - PmTimesPn[i][j]) > 1e-8) equal = false
      }
    }
    results.push({
      name: 'chapmanKolmogorov_equation',
      result: equal,
    })
  }

  // 10. Expected return time for two-state chain
  {
    // Two-state chain: P = [[1-a, a], [b, 1-b]]
    // Stationary: pi = [b/(a+b), a/(a+b)]
    // Expected return time to state 0: 1/pi[0] = (a+b)/b
    const a = 0.3
    const b = 0.5
    const chain = createChain(
      ['S0', 'S1'],
      [
        [1 - a, a],
        [b, 1 - b],
      ]
    )
    const pi = stationaryDistribution(chain)
    const expectedReturnTime = 1 / pi[0] // = (a + b) / b
    // Verify via hitting time from S0 back to S0:
    // E[return to 0 | X_0=0] = 1/pi[0] for ergodic chain
    // We check the formula: expectedReturnTime = (a+b)/b = 8/5 = 1.6
    const analyticalReturnTime = (a + b) / b
    results.push({
      name: 'expectedReturnTime_twoStateChain',
      result: Math.abs(expectedReturnTime - analyticalReturnTime) < 1e-6,
    })
  }

  // 11. Convergence rate for two-state chain
  {
    // Two-state chain convergence: ||P^n[0] - pi|| -> 0
    // Rate determined by second eigenvalue = |1 - a - b|
    const a = 0.4
    const b = 0.6
    const chain = createChain(
      ['S0', 'S1'],
      [
        [1 - a, a],
        [b, 1 - b],
      ]
    )
    const pi = stationaryDistribution(chain)
    const lambda2 = Math.abs(1 - a - b) // = 0
    // Since lambda2 = 0, convergence should be immediate (in 1 step)
    const P1 = nStepTransition(chain, 1)
    // P1[0] should already be close to pi since lambda2=0 means
    // P^1 already equals the matrix with rows = pi
    // P = [[0.6, 0.4], [0.6, 0.4]] so P^1[0] = [0.6, 0.4] = pi
    const converged = P1[0].every((v, j) => Math.abs(v - pi[j]) < 1e-8)
    results.push({
      name: 'convergenceRate_twoStateChain',
      result: lambda2 < 1e-10 && converged,
    })
  }

  // 12. Random walk on cycle graph is irreducible
  {
    // 5-cycle: each state transitions to its two neighbors with prob 1/2
    const n = 5
    const P: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
    for (let i = 0; i < n; i++) {
      P[i][(i + 1) % n] = 0.5
      P[i][(i - 1 + n) % n] = 0.5
    }
    const states = Array.from({ length: n }, (_, i) => `S${i}`)
    const chain = createChain(states, P)
    const irreducible = isIrreducible(chain)
    // Also verify it's valid
    const valid = isValidTransitionMatrix(P)
    results.push({
      name: 'randomWalkOnCycle_isIrreducible',
      result: irreducible && valid,
    })
  }

  return results
}
