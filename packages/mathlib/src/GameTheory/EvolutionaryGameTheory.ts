/**
 * Evolutionary Game Theory: replicator dynamics, evolutionarily stable strategies (ESS),
 * hawk-dove game, fitness computation, Nash equilibrium vs ESS, population dynamics simulation.
 * Inspired by Maynard Smith & Price and mathlib4's treatment of game theory.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createEvolutionaryGameTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Population', eSort(lvlSucc(lvlZero)))
  env.axiom('Strategy', eSort(lvlSucc(lvlZero)))
  env.axiom('Fitness', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Core Types
// ============================================================================

/** A payoff matrix for a 2-strategy game: payoffMatrix[i][j] = payoff to row player */
export type PayoffMatrix = number[][]

/** Population state: proportions of each strategy */
export type PopulationState = number[]

/** Fitness function: computes expected payoff of strategy i against population */
export function computeFitness(
  payoffMatrix: PayoffMatrix,
  population: PopulationState,
  strategyIndex: number
): number {
  let fitness = 0
  for (let j = 0; j < population.length; j++) {
    fitness += payoffMatrix[strategyIndex][j] * population[j]
  }
  return fitness
}

/** Average fitness of the population */
export function averageFitness(
  payoffMatrix: PayoffMatrix,
  population: PopulationState
): number {
  let avg = 0
  for (let i = 0; i < population.length; i++) {
    avg += population[i] * computeFitness(payoffMatrix, population, i)
  }
  return avg
}

// ============================================================================
// Replicator Dynamics
// ============================================================================

/**
 * Replicator equation: dx_i/dt = x_i * (f_i - f_avg)
 * where f_i is fitness of strategy i and f_avg is average fitness.
 * Returns the derivatives (growth rates) for each strategy.
 */
export function replicatorDynamics(
  payoffMatrix: PayoffMatrix,
  population: PopulationState
): number[] {
  const avgFit = averageFitness(payoffMatrix, population)
  return population.map((xi, i) => {
    const fi = computeFitness(payoffMatrix, population, i)
    return xi * (fi - avgFit)
  })
}

/**
 * Simulate replicator dynamics over discrete time steps using Euler method.
 */
export function simulateReplicatorDynamics(
  payoffMatrix: PayoffMatrix,
  initialPopulation: PopulationState,
  steps: number,
  dt: number = 0.01
): PopulationState[] {
  const history: PopulationState[] = []
  let pop = [...initialPopulation]

  for (let t = 0; t <= steps; t++) {
    history.push([...pop])
    const derivatives = replicatorDynamics(payoffMatrix, pop)
    pop = pop.map((xi, i) => {
      const next = xi + dt * derivatives[i]
      // Clamp to [0, 1] to prevent numerical drift
      return Math.max(0, Math.min(1, next))
    })
    // Renormalize to sum to 1
    const total = pop.reduce((s, x) => s + x, 0)
    if (total > 0) {
      pop = pop.map(x => x / total)
    }
  }

  return history
}

// ============================================================================
// Evolutionarily Stable Strategies (ESS)
// ============================================================================

/**
 * Check if strategy p is an ESS against mutant strategy q with invasion barrier.
 * A strategy p is ESS if for all q != p:
 *   (1) u(p, p) > u(q, p), or
 *   (2) u(p, p) = u(q, p) and u(p, q) > u(q, q)
 * For mixed strategies with 2x2 payoff matrix.
 */
export function isESS(
  payoffMatrix: PayoffMatrix,
  strategy: PopulationState,
  mutant: PopulationState
): boolean {
  const n = strategy.length

  // Compute u(p, p), u(q, p), u(p, q), u(q, q) for mixed strategies
  const u_pp = mixedPayoff(payoffMatrix, strategy, strategy)
  const u_qp = mixedPayoff(payoffMatrix, mutant, strategy)
  const u_pq = mixedPayoff(payoffMatrix, strategy, mutant)
  const u_qq = mixedPayoff(payoffMatrix, mutant, mutant)

  // Check if strategies are effectively the same
  let same = true
  for (let i = 0; i < n; i++) {
    if (Math.abs(strategy[i] - mutant[i]) > 1e-10) {
      same = false
      break
    }
  }
  if (same) return true

  // ESS condition
  if (u_pp > u_qp + 1e-10) return true
  if (Math.abs(u_pp - u_qp) < 1e-10 && u_pq > u_qq + 1e-10) return true
  return false
}

/** Compute payoff of mixed strategy a against mixed strategy b */
export function mixedPayoff(
  payoffMatrix: PayoffMatrix,
  strategyA: PopulationState,
  strategyB: PopulationState
): number {
  let payoff = 0
  for (let i = 0; i < strategyA.length; i++) {
    for (let j = 0; j < strategyB.length; j++) {
      payoff += strategyA[i] * payoffMatrix[i][j] * strategyB[j]
    }
  }
  return payoff
}

/**
 * Check if a pure strategy is ESS by testing against all pure strategy mutants.
 */
export function isPureStrategyESS(
  payoffMatrix: PayoffMatrix,
  strategyIndex: number
): boolean {
  const n = payoffMatrix.length
  const strategy: PopulationState = Array(n).fill(0)
  strategy[strategyIndex] = 1

  for (let j = 0; j < n; j++) {
    if (j === strategyIndex) continue
    const mutant: PopulationState = Array(n).fill(0)
    mutant[j] = 1
    if (!isESS(payoffMatrix, strategy, mutant)) return false
  }
  return true
}

// ============================================================================
// Classic Games
// ============================================================================

/**
 * Hawk-Dove game payoff matrix.
 * V = value of resource, C = cost of fighting.
 *         Hawk    Dove
 * Hawk    (V-C)/2  V
 * Dove     0       V/2
 */
export function hawkDoveGame(V: number, C: number): PayoffMatrix {
  return [
    [(V - C) / 2, V],
    [0, V / 2],
  ]
}

/**
 * Find the mixed ESS of the Hawk-Dove game.
 * ESS: play Hawk with probability V/C, Dove with probability 1 - V/C.
 */
export function hawkDoveESS(V: number, C: number): PopulationState {
  const pHawk = V / C
  return [pHawk, 1 - pHawk]
}

/**
 * Prisoner's Dilemma payoff matrix.
 *           Cooperate  Defect
 * Cooperate    R         S
 * Defect       T         P
 * Where T > R > P > S and 2R > T + S.
 */
export function prisonersDilemma(
  T: number = 5,
  R: number = 3,
  P: number = 1,
  S: number = 0
): PayoffMatrix {
  return [
    [R, S],
    [T, P],
  ]
}

/**
 * Coordination game payoff matrix.
 */
export function coordinationGame(a: number, b: number): PayoffMatrix {
  return [
    [a, 0],
    [0, b],
  ]
}

// ============================================================================
// Nash Equilibrium vs ESS
// ============================================================================

/**
 * Find pure Nash equilibria of a 2x2 symmetric game.
 * Returns indices of pure NE strategies.
 */
export function findPureNashEquilibria(payoffMatrix: PayoffMatrix): number[] {
  const nash: number[] = []
  const n = payoffMatrix.length

  for (let i = 0; i < n; i++) {
    // Strategy i is a NE if A[i][i] >= A[j][i] for all j
    let isNE = true
    for (let j = 0; j < n; j++) {
      if (j !== i && payoffMatrix[j][i] > payoffMatrix[i][i] + 1e-10) {
        isNE = false
        break
      }
    }
    if (isNE) nash.push(i)
  }

  return nash
}

/**
 * Every ESS is a Nash equilibrium, but not vice versa.
 * Check if a Nash equilibrium is also an ESS.
 */
export function nashIsAlsoESS(
  payoffMatrix: PayoffMatrix,
  nashStrategyIndex: number
): boolean {
  return isPureStrategyESS(payoffMatrix, nashStrategyIndex)
}

// ============================================================================
// Population Dynamics Analysis
// ============================================================================

/** Check if population has converged (derivatives near zero) */
export function hasConverged(population: PopulationState, tolerance: number = 1e-6): boolean {
  return population.every(x => x < tolerance || x > 1 - tolerance)
}

/** Find the dominant strategy in a population */
export function dominantStrategy(population: PopulationState): number {
  let maxIdx = 0
  for (let i = 1; i < population.length; i++) {
    if (population[i] > population[maxIdx]) maxIdx = i
  }
  return maxIdx
}

/** Compute evolutionary stability of a mixed equilibrium */
export function verifyMixedESS(
  payoffMatrix: PayoffMatrix,
  mixedStrategy: PopulationState,
  testMutants: PopulationState[]
): boolean {
  return testMutants.every(mutant => isESS(payoffMatrix, mixedStrategy, mutant))
}

// ============================================================================
// Theorems
// ============================================================================

export function runEvolutionaryGameTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Fitness Computation ---
  const hdGame = hawkDoveGame(4, 8)
  results.push({
    name: 'hawk_dove_fitness_hawk_vs_uniform',
    result: Math.abs(computeFitness(hdGame, [0.5, 0.5], 0) - ((-2) * 0.5 + 4 * 0.5)) < 1e-10,
  })

  results.push({
    name: 'hawk_dove_fitness_dove_vs_uniform',
    result: Math.abs(computeFitness(hdGame, [0.5, 0.5], 1) - (0 * 0.5 + 2 * 0.5)) < 1e-10,
  })

  // --- Average Fitness ---
  results.push({
    name: 'average_fitness_uniform_hawk_dove',
    result: (() => {
      const avg = averageFitness(hdGame, [0.5, 0.5])
      const expected = 0.5 * 1 + 0.5 * 1 // avg of hawk=1 and dove=1 fitness
      return Math.abs(avg - expected) < 1e-10
    })(),
  })

  // --- Replicator Dynamics ---
  results.push({
    name: 'replicator_sum_to_zero',
    result: (() => {
      const derivs = replicatorDynamics(hdGame, [0.3, 0.7])
      const sum = derivs.reduce((s, d) => s + d, 0)
      return Math.abs(sum) < 1e-10
    })(),
  })

  // --- Hawk-Dove ESS ---
  results.push({
    name: 'hawk_dove_ess_mixed',
    result: (() => {
      const ess = hawkDoveESS(4, 8)
      // ESS should be [0.5, 0.5] since V/C = 4/8 = 0.5
      return Math.abs(ess[0] - 0.5) < 1e-10 && Math.abs(ess[1] - 0.5) < 1e-10
    })(),
  })

  results.push({
    name: 'hawk_dove_ess_stable',
    result: (() => {
      const ess = hawkDoveESS(4, 8)
      const hawkMutant: PopulationState = [1, 0]
      return isESS(hdGame, ess, hawkMutant)
    })(),
  })

  results.push({
    name: 'hawk_dove_ess_stable_vs_dove',
    result: (() => {
      const ess = hawkDoveESS(4, 8)
      const doveMutant: PopulationState = [0, 1]
      return isESS(hdGame, ess, doveMutant)
    })(),
  })

  // --- Prisoner's Dilemma: Defect is dominant and ESS ---
  const pd = prisonersDilemma()
  results.push({
    name: 'pd_defect_is_ess',
    result: isPureStrategyESS(pd, 1),
  })

  results.push({
    name: 'pd_cooperate_is_not_ess',
    result: !isPureStrategyESS(pd, 0),
  })

  // --- Nash Equilibrium vs ESS ---
  results.push({
    name: 'pd_defect_is_nash',
    result: findPureNashEquilibria(pd).includes(1),
  })

  results.push({
    name: 'pd_cooperate_is_not_nash',
    result: !findPureNashEquilibria(pd).includes(0),
  })

  // --- Coordination Game ---
  const coord = coordinationGame(3, 2)
  results.push({
    name: 'coordination_both_nash',
    result: findPureNashEquilibria(coord).length === 2,
  })

  results.push({
    name: 'coordination_strategy_a_is_ess',
    result: isPureStrategyESS(coord, 0),
  })

  results.push({
    name: 'coordination_strategy_b_is_ess',
    result: isPureStrategyESS(coord, 1),
  })

  // --- Replicator Dynamics Convergence ---
  results.push({
    name: 'replicator_converges_to_dominant',
    result: (() => {
      const pd2 = prisonersDilemma()
      const history = simulateReplicatorDynamics(pd2, [0.5, 0.5], 500, 0.01)
      const final = history[history.length - 1]
      // Should converge to all-defect
      return final[1] > 0.99
    })(),
  })

  // --- Mixed Payoff ---
  results.push({
    name: 'mixed_payoff_identity',
    result: (() => {
      const game = hawkDoveGame(6, 12)
      const p: PopulationState = [0.5, 0.5]
      const payoff = mixedPayoff(game, p, p)
      const expected = 0.5 * 0.5 * (-3) + 0.5 * 0.5 * 6 + 0.5 * 0.5 * 0 + 0.5 * 0.5 * 3
      return Math.abs(payoff - expected) < 1e-10
    })(),
  })

  return results
}
