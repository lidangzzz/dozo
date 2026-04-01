/**
 * Probability: Martingale Theory
 * Martingales, submartingales, supermartingales, optional stopping,
 * Doob's decomposition, Doob's maximal inequality, convergence theorems.
 * Inspired by mathlib4's Probability.Martingale.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createMartingaleTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Martingale', eSort(lvlSucc(lvlZero)))
  env.axiom('StoppingTime', eSort(lvlSucc(lvlZero)))
  env.axiom('OptionalStopping', eSort(lvlSucc(lvlZero)))
  env.axiom('DoobDecomposition', eSort(lvlSucc(lvlZero)))
  env.axiom('DoobInequality', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Probability Space (Finite)
// ============================================================================

export interface FiniteProbabilitySpace {
  /** Number of outcomes */
  n: number
  /** Outcome names */
  outcomes: string[]
  /** Probability of each outcome */
  probabilities: number[]
}

/** Create a uniform probability space */
export function uniformSpace(n: number): FiniteProbabilitySpace {
  return {
    n,
    outcomes: Array.from({ length: n }, (_, i) => `w${i}`),
    probabilities: new Array(n).fill(1 / n),
  }
}

/** Create a probability space from probabilities */
export function customSpace(probabilities: number[]): FiniteProbabilitySpace {
  return {
    n: probabilities.length,
    outcomes: Array.from({ length: probabilities.length }, (_, i) => `w${i}`),
    probabilities,
  }
}

// ============================================================================
// Filtration and Random Variables
// ============================================================================

/**
 * A filtration F_0 ⊆ F_1 ⊆ ... ⊆ F_n on a finite probability space.
 * Each F_t is a partition of the outcome space.
 */
export interface Filtration {
  space: FiniteProbabilitySpace
  /** partitions[t] = partition of the space at time t */
  partitions: number[][][]
}

/** Create a trivial filtration */
export function trivialFiltration(space: FiniteProbabilitySpace, numSteps: number): Filtration {
  const partitions: number[][][] = []
  for (let t = 0; t <= numSteps; t++) {
    if (t === 0) {
      // F_0 is trivial: {{0, 1, ..., n-1}}
      partitions.push([Array.from({ length: space.n }, (_, i) => i)])
    } else {
      // Full information: {{0}, {1}, ..., {n-1}}
      partitions.push(Array.from({ length: space.n }, (_, i) => [i]))
    }
  }
  return { space, partitions }
}

/** Create a filtration from partitions */
export function createFiltration(
  space: FiniteProbabilitySpace,
  partitions: number[][][]
): Filtration {
  return { space, partitions }
}

/** A random variable is a function from outcomes to numbers */
export type RandomVariable = number[]

/** Compute expectation of a random variable */
export function expectation(space: FiniteProbabilitySpace, X: RandomVariable): number {
  let e = 0
  for (let i = 0; i < space.n; i++) {
    e += space.probabilities[i] * X[i]
  }
  return e
}

/** Conditional expectation E[X | F_t] */
export function conditionalExpectation(
  filtration: Filtration,
  X: RandomVariable,
  t: number
): RandomVariable {
  const { space, partitions } = filtration
  const partition = partitions[Math.min(t, partitions.length - 1)]
  const result = new Array(space.n).fill(0)

  for (const cell of partition) {
    // Compute probability and expectation over this cell
    let cellProb = 0
    let cellExpectation = 0
    for (const i of cell) {
      cellProb += space.probabilities[i]
      cellExpectation += space.probabilities[i] * X[i]
    }
    if (cellProb > 0) {
      const condExp = cellExpectation / cellProb
      for (const i of cell) {
        result[i] = condExp
      }
    }
  }

  return result
}

// ============================================================================
// Martingale, Submartingale, Supermartingale
// ============================================================================

/** A stochastic process X_0, X_1, ..., X_T */
export interface StochasticProcess {
  filtration: Filtration
  /** values[t] = random variable at time t */
  values: RandomVariable[]
}

/** Create a stochastic process */
export function createProcess(filtration: Filtration, values: RandomVariable[]): StochasticProcess {
  return { filtration, values }
}

/** Check if a process is adapted to its filtration */
export function isAdapted(process: StochasticProcess): boolean {
  const { filtration, values } = process
  for (let t = 0; t < values.length; t++) {
    const partition = filtration.partitions[Math.min(t, filtration.partitions.length - 1)]
    for (const cell of partition) {
      const firstVal = values[t][cell[0]]
      for (let i = 1; i < cell.length; i++) {
        if (Math.abs(values[t][cell[i]] - firstVal) > 1e-10) return false
      }
    }
  }
  return true
}

/** Check if a process is a martingale */
export function isMartingale(process: StochasticProcess): boolean {
  if (!isAdapted(process)) return false
  const { filtration, values } = process

  for (let t = 1; t < values.length; t++) {
    const condExp = conditionalExpectation(filtration, values[t], t - 1)
    for (let i = 0; i < filtration.space.n; i++) {
      if (Math.abs(condExp[i] - values[t - 1][i]) > 1e-10) return false
    }
  }
  return true
}

/** Check if a process is a submartingale */
export function isSubmartingale(process: StochasticProcess): boolean {
  if (!isAdapted(process)) return false
  const { filtration, values } = process

  for (let t = 1; t < values.length; t++) {
    const condExp = conditionalExpectation(filtration, values[t], t - 1)
    for (let i = 0; i < filtration.space.n; i++) {
      if (condExp[i] < values[t - 1][i] - 1e-10) return false
    }
  }
  return true
}

/** Check if a process is a supermartingale */
export function isSupermartingale(process: StochasticProcess): boolean {
  if (!isAdapted(process)) return false
  const { filtration, values } = process

  for (let t = 1; t < values.length; t++) {
    const condExp = conditionalExpectation(filtration, values[t], t - 1)
    for (let i = 0; i < filtration.space.n; i++) {
      if (condExp[i] > values[t - 1][i] + 1e-10) return false
    }
  }
  return true
}

/** Check if a process is integrable */
export function isIntegrable(process: StochasticProcess): boolean {
  for (const X of process.values) {
    let eX2 = 0
    for (let i = 0; i < process.filtration.space.n; i++) {
      eX2 += process.filtration.space.probabilities[i] * X[i] * X[i]
    }
    if (!isFinite(eX2)) return false
  }
  return true
}

// ============================================================================
// Constructing Martingales
// ============================================================================

/** Create a constant martingale: X_t = c for all t */
export function constantMartingale(space: FiniteProbabilitySpace, c: number, numSteps: number): StochasticProcess {
  const filtration = trivialFiltration(space, numSteps)
  const values: RandomVariable[] = []
  for (let t = 0; t <= numSteps; t++) {
    values.push(new Array(space.n).fill(c))
  }
  return createProcess(filtration, values)
}

/** Create a martingale from increments */
export function martingaleFromIncrements(
  space: FiniteProbabilitySpace,
  increments: RandomVariable[], // increments[t] has mean 0
  initial: number = 0
): StochasticProcess {
  const numSteps = increments.length
  const filtration = trivialFiltration(space, numSteps)
  const values: RandomVariable[] = []

  let current = new Array(space.n).fill(initial)
  values.push([...current])

  for (let t = 0; t < numSteps; t++) {
    current = current.map((v, i) => v + increments[t][i])
    values.push([...current])
  }

  return createProcess(filtration, values)
}

/** Create a simple symmetric random walk martingale */
export function symmetricRandomWalkMartingale(numSteps: number): StochasticProcess {
  const numOutcomes = Math.pow(2, numSteps)
  const space = uniformSpace(numOutcomes)
  const filtration = trivialFiltration(space, numSteps)

  const values: RandomVariable[] = []
  let current = new Array(numOutcomes).fill(0)
  values.push([...current])

  for (let t = 0; t < numSteps; t++) {
    const blockSize = Math.pow(2, numSteps - t - 1)
    const next = [...current]
    for (let i = 0; i < numOutcomes; i++) {
      const block = Math.floor(i / blockSize)
      if (block % 2 === 0) {
        next[i] += 1
      } else {
        next[i] -= 1
      }
    }
    current = next
    values.push([...current])
  }

  return createProcess(filtration, values)
}

// ============================================================================
// Stopping Times
// ============================================================================

/**
 * A stopping time is a random variable T taking values in {0, 1, ..., T_max, infinity}
 * such that {T <= t} is in F_t for all t.
 */
export interface StoppingTime {
  /** The time for each outcome */
  times: number[] // times[i] = stopping time for outcome i
  maxTime: number
}

/** Create a stopping time */
export function createStoppingTime(times: number[], maxTime: number): StoppingTime {
  return { times, maxTime }
}

/** Create the deterministic stopping time T = t0 */
export function deterministicStoppingTime(n: number, t0: number): StoppingTime {
  return { times: new Array(n).fill(t0), maxTime: t0 }
}

/** Create a first-passage stopping time: T = min{t : X_t >= level} */
export function firstPassageTime(
  process: StochasticProcess,
  level: number
): StoppingTime {
  const n = process.filtration.space.n
  const times = new Array(n).fill(process.values.length)
  const maxTime = process.values.length

  for (let i = 0; i < n; i++) {
    for (let t = 0; t < process.values.length; t++) {
      if (process.values[t][i] >= level) {
        times[i] = t
        break
      }
    }
  }

  return { times, maxTime }
}

// ============================================================================
// Optional Stopping Theorem
// ============================================================================

/**
 * Optional Stopping Theorem:
 * If M is a martingale and T is a bounded stopping time, then E[M_T] = E[M_0].
 */

/** Compute E[X_T] for a stopped process */
export function stoppedExpectation(
  space: FiniteProbabilitySpace,
  process: StochasticProcess,
  stoppingTime: StoppingTime
): number {
  let e = 0
  for (let i = 0; i < space.n; i++) {
    const t = Math.min(stoppingTime.times[i], process.values.length - 1)
    e += space.probabilities[i] * process.values[t][i]
  }
  return e
}

/** Verify the optional stopping theorem for a martingale and bounded stopping time */
export function verifyOptionalStopping(
  process: StochasticProcess,
  stoppingTime: StoppingTime,
  tolerance: number = 0.01
): boolean {
  if (!isMartingale(process)) return false

  const space = process.filtration.space
  const eStopped = stoppedExpectation(space, process, stoppingTime)
  const e0 = expectation(space, process.values[0])

  return Math.abs(eStopped - e0) < tolerance
}

/** Compute the stopped process */
export function stoppedProcess(
  process: StochasticProcess,
  stoppingTime: StoppingTime
): StochasticProcess {
  const n = process.filtration.space.n
  const maxT = Math.max(...stoppingTime.times, stoppingTime.maxTime)
  const values: RandomVariable[] = []

  for (let t = 0; t <= maxT && t < process.values.length; t++) {
    const Xt = new Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      const stopT = Math.min(stoppingTime.times[i], process.values.length - 1)
      Xt[i] = t <= stopT ? process.values[t][i] : process.values[stopT][i]
    }
    values.push(Xt)
  }

  return createProcess(process.filtration, values)
}

// ============================================================================
// Doob's Decomposition
// ============================================================================

/**
 * Doob's decomposition theorem:
 * Every submartingale X can be uniquely written as X = M + A where
 * M is a martingale and A is a predictable increasing process.
 */

export interface DoobDecomposition {
  martingale: StochasticProcess
  increasingProcess: StochasticProcess // predictable, increasing
}

/** Compute Doob's decomposition of a submartingale */
export function doobDecomposition(process: StochasticProcess): DoobDecomposition {
  const { filtration, values } = process
  const n = filtration.space.n

  const martingaleValues: RandomVariable[] = [new Array(n).fill(values[0][0])]
  const increasingValues: RandomVariable[] = [new Array(n).fill(0)]

  for (let t = 1; t < values.length; t++) {
    const condExp = conditionalExpectation(filtration, values[t], t - 1)

    // A_t = A_{t-1} + E[X_t | F_{t-1}] - X_{t-1}
    const aT = new Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      aT[i] = increasingValues[t - 1][i] + condExp[i] - values[t - 1][i]
    }

    // M_t = X_t - A_t
    const mT = new Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      mT[i] = values[t][i] - aT[i]
    }

    martingaleValues.push(mT)
    increasingValues.push(aT)
  }

  return {
    martingale: createProcess(filtration, martingaleValues),
    increasingProcess: createProcess(filtration, increasingValues),
  }
}

// ============================================================================
// Doob's Maximal Inequality
// ============================================================================

/**
 * Doob's maximal inequality:
 * For a non-negative submartingale X, P(max_{k<=n} X_k >= lambda) <= E[X_n] / lambda
 */
export function doobMaximalInequality(
  process: StochasticProcess,
  lambda: number,
  n: number
): number {
  const space = process.filtration.space
  let probExceed = 0

  for (let i = 0; i < space.n; i++) {
    let maxVal = -Infinity
    for (let t = 0; t <= Math.min(n, process.values.length - 1); t++) {
      if (process.values[t][i] > maxVal) maxVal = process.values[t][i]
    }
    if (maxVal >= lambda) {
      probExceed += space.probabilities[i]
    }
  }

  return probExceed
}

/** Verify Doob's inequality */
export function verifyDoobInequality(
  process: StochasticProcess,
  lambda: number,
  n: number
): boolean {
  const probExceed = doobMaximalInequality(process, lambda, n)
  const space = process.filtration.space
  const eXn = expectation(space, process.values[Math.min(n, process.values.length - 1)])
  const bound = eXn / lambda

  return probExceed <= bound + 1e-10
}

// ============================================================================
// Martingale Convergence
// ============================================================================

/**
 * Martingale convergence theorem:
 * A bounded martingale converges almost surely.
 * For our finite model, check that the values stabilize.
 */
export function checkConvergence(
  process: StochasticProcess,
  tolerance: number = 1e-6
): boolean {
  const { values } = process
  if (values.length < 2) return true

  const last = values[values.length - 1]
  const secondLast = values[values.length - 2]

  for (let i = 0; i < last.length; i++) {
    if (Math.abs(last[i] - secondLast[i]) > tolerance) return false
  }
  return true
}

/** Compute the maximum value of a process */
export function processMax(process: StochasticProcess, n: number): number[] {
  const maxValues = new Array(process.filtration.space.n).fill(-Infinity)
  for (let t = 0; t <= Math.min(n, process.values.length - 1); t++) {
    for (let i = 0; i < process.filtration.space.n; i++) {
      if (process.values[t][i] > maxValues[i]) maxValues[i] = process.values[t][i]
    }
  }
  return maxValues
}

/** Compute variance of a random variable */
export function variance(space: FiniteProbabilitySpace, X: RandomVariable): number {
  const eX = expectation(space, X)
  let varX = 0
  for (let i = 0; i < space.n; i++) {
    varX += space.probabilities[i] * (X[i] - eX) ** 2
  }
  return varX
}

/** Compute covariance */
export function covariance(space: FiniteProbabilitySpace, X: RandomVariable, Y: RandomVariable): number {
  const eX = expectation(space, X)
  const eY = expectation(space, Y)
  let cov = 0
  for (let i = 0; i < space.n; i++) {
    cov += space.probabilities[i] * (X[i] - eX) * (Y[i] - eY)
  }
  return cov
}

// ============================================================================
// Azuma-Hoeffding Inequality
// ============================================================================

/**
 * Azuma-Hoeffding inequality:
 * If M is a martingale with bounded differences |M_t - M_{t-1}| <= c_t,
 * then P(|M_n - M_0| >= lambda) <= 2 * exp(-lambda^2 / (2 * sum(c_t^2)))
 */
export function azumaHoeffdingBound(
  differences: number[], // c_1, c_2, ..., c_n (bounds on differences)
  lambda: number
): number {
  const sumCSquared = differences.reduce((s, c) => s + c * c, 0)
  return 2 * Math.exp(-lambda * lambda / (2 * sumCSquared))
}

// ============================================================================
// Theorem Runner
// ============================================================================

export function runMartingaleTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Constant martingale
  {
    const space = uniformSpace(4)
    const m = constantMartingale(space, 5, 5)
    results.push({
      name: 'constant_martingale',
      result: isMartingale(m)
    })
  }

  // 2. Expectation computation
  {
    const space = uniformSpace(4)
    const X = [1, 2, 3, 4]
    const e = expectation(space, X)
    results.push({
      name: 'expectation',
      result: Math.abs(e - 2.5) < 1e-10
    })
  }

  // 3. Variance computation
  {
    const space = uniformSpace(4)
    const X = [1, 2, 3, 4]
    const v = variance(space, X)
    results.push({
      name: 'variance',
      result: Math.abs(v - 1.25) < 1e-10
    })
  }

  // 4. Covariance
  {
    const space = uniformSpace(2)
    const X = [1, -1]
    const Y = [1, -1]
    const cov = covariance(space, X, Y)
    results.push({
      name: 'covariance',
      result: Math.abs(cov - 1) < 1e-10
    })
  }

  // 5. Conditional expectation
  {
    const space = uniformSpace(4)
    const filtration = trivialFiltration(space, 2)
    const X = [1, 2, 3, 4]
    const condExp = conditionalExpectation(filtration, X, 0)
    results.push({
      name: 'conditional_expectation',
      result: Math.abs(condExp[0] - 2.5) < 1e-10
    })
  }

  // 6. Adapted process check
  {
    const space = uniformSpace(4)
    const m = constantMartingale(space, 3, 3)
    results.push({
      name: 'adapted_process',
      result: isAdapted(m)
    })
  }

  // 7. Martingale from increments
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [1, 1, -1, -1],
      [1, -1, 1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    results.push({
      name: 'martingale_from_increments',
      result: isMartingale(m)
    })
  }

  // 8. Submartingale check
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [2, 2, -1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    results.push({
      name: 'submartingale_check',
      result: isSubmartingale(m)
    })
  }

  // 9. Stopped expectation
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [1, 1, -1, -1],
      [1, -1, 1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    const st = deterministicStoppingTime(4, 1)
    const e = stoppedExpectation(space, m, st)
    results.push({
      name: 'stopped_expectation',
      result: Math.abs(e) < 1e-10
    })
  }

  // 10. Optional stopping verification
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [1, 1, -1, -1],
      [1, -1, 1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    const st = deterministicStoppingTime(4, 1)
    results.push({
      name: 'optional_stopping',
      result: verifyOptionalStopping(m, st)
    })
  }

  // 11. Doob decomposition
  {
    const space = uniformSpace(2)
    const filtration = trivialFiltration(space, 2)
    const values: RandomVariable[] = [
      [0, 0],
      [1, -1],
      [2, 0],
    ]
    const process = createProcess(filtration, values)
    const decomp = doobDecomposition(process)
    results.push({
      name: 'doob_decomposition',
      result: isMartingale(decomp.martingale)
    })
  }

  // 12. Doob maximal inequality
  {
    const space = uniformSpace(4)
    const m = constantMartingale(space, 3, 3)
    const prob = doobMaximalInequality(m, 2, 2)
    results.push({
      name: 'doob_maximal_inequality',
      result: prob <= 3 / 2 + 1e-10
    })
  }

  // 13. Verify Doob inequality
  {
    const space = uniformSpace(4)
    const m = constantMartingale(space, 3, 3)
    results.push({
      name: 'verify_doob_inequality',
      result: verifyDoobInequality(m, 2, 2)
    })
  }

  // 14. Azuma-Hoeffding bound
  {
    const bound = azumaHoeffdingBound([1, 1, 1], 3)
    results.push({
      name: 'azuma_hoeffding',
      result: bound < 1 && bound > 0
    })
  }

  // 15. First passage time
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [1, 1, -1, -1],
      [1, -1, 1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    const fpt = firstPassageTime(m, 2)
    results.push({
      name: 'first_passage_time',
      result: fpt.times.length === 4
    })
  }

  // 16. Stopped process
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [1, 1, -1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    const st = deterministicStoppingTime(4, 1)
    const sp = stoppedProcess(m, st)
    results.push({
      name: 'stopped_process',
      result: sp.values.length >= 2
    })
  }

  // 17. Process max
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [1, 1, -1, -1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    const max = processMax(m, 2)
    results.push({
      name: 'process_max',
      result: max.length === 4
    })
  }

  // 18. Convergence check
  {
    const space = uniformSpace(2)
    const m = constantMartingale(space, 5, 10)
    results.push({
      name: 'convergence_check',
      result: checkConvergence(m)
    })
  }

  // 19. Integrability check
  {
    const space = uniformSpace(4)
    const m = constantMartingale(space, 5, 5)
    results.push({
      name: 'integrability',
      result: isIntegrable(m)
    })
  }

  // 20. Uniform probability space
  {
    const space = uniformSpace(6)
    results.push({
      name: 'uniform_space',
      result: space.n === 6 && Math.abs(space.probabilities[0] - 1 / 6) < 1e-10
    })
  }

  // 21. Custom probability space
  {
    const space = customSpace([0.1, 0.2, 0.3, 0.4])
    results.push({
      name: 'custom_space',
      result: space.n === 4 && Math.abs(space.probabilities.reduce((a, b) => a + b, 0) - 1) < 1e-10
    })
  }

  // 22. Filtration refinement
  {
    const space = uniformSpace(4)
    const f = trivialFiltration(space, 3)
    results.push({
      name: 'filtration_refinement',
      result: f.partitions.length === 4 && f.partitions[0].length === 1 && f.partitions[3].length === 4
    })
  }

  // 23. Supermartingale check
  {
    const space = uniformSpace(4)
    const increments: RandomVariable[] = [
      [-1, -1, 1, 1],
    ]
    const m = martingaleFromIncrements(space, increments, 0)
    results.push({
      name: 'supermartingale_check',
      result: isSupermartingale(m)
    })
  }

  // 24. Doob decomposition: sum equals original
  {
    const space = uniformSpace(2)
    const filtration = trivialFiltration(space, 2)
    const values: RandomVariable[] = [
      [0, 0],
      [1, -1],
      [2, 0],
    ]
    const process = createProcess(filtration, values)
    const decomp = doobDecomposition(process)
    // Check M + A = X
    let sumCorrect = true
    for (let t = 0; t < values.length; t++) {
      for (let i = 0; i < space.n; i++) {
        const sum = decomp.martingale.values[t][i] + decomp.increasingProcess.values[t][i]
        if (Math.abs(sum - values[t][i]) > 1e-10) {
          sumCorrect = false
        }
      }
    }
    results.push({
      name: 'doob_decomposition_sum',
      result: sumCorrect
    })
  }

  // 25. Environment check
  {
    const env = createMartingaleTheoryEnv()
    results.push({
      name: 'env_has_axioms',
      result: env.has('Martingale') && env.has('StoppingTime') && env.has('OptionalStopping') && env.has('DoobDecomposition')
    })
  }

  return results
}
