/**
 * Game Theory: Bargaining Theory
 * Nash bargaining solution, cooperative bargaining, Kalai-Smorodinsky solution
 * Inspired by mathlib4's GameTheory.*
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

export function createBargainingTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('BargainingProblem', eSort(lvlSucc(lvlZero)))
  env.axiom('NashSolution', eSort(lvlSucc(lvlZero)))
  env.axiom('ParetoFrontier', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

/** A bargaining problem defined by a feasible set and disagreement point */
export interface BargainingProblem {
  /** The feasible set: pairs of utilities (u1, u2) */
  feasibleSet: [number, number][]
  /** The disagreement point (d1, d2): what happens if no agreement */
  disagreementPoint: [number, number]
}

/** A bargaining solution */
export interface BargainingSolution {
  /** The agreed utility pair */
  utilities: [number, number]
  /** Whether the solution is Pareto optimal */
  isParetoOptimal: boolean
  /** Whether the solution is individually rational */
  isIndividuallyRational: boolean
  /** The Nash product value */
  nashProduct: number
}

// ============================================================================
// Nash Bargaining Solution
// ============================================================================

/**
 * Compute the Nash bargaining solution.
 * Maximizes the Nash product: (u1 - d1) * (u2 - d2)
 * over all (u1, u2) in the feasible set with u1 >= d1 and u2 >= d2.
 */
export function nashBargainingSolution(problem: BargainingProblem): BargainingSolution {
  const [d1, d2] = problem.disagreementPoint
  let bestUtil: [number, number] = [d1, d2]
  let bestProduct = 0

  for (const [u1, u2] of problem.feasibleSet) {
    // Must be individually rational
    if (u1 < d1 || u2 < d2) continue

    const product = (u1 - d1) * (u2 - d2)
    if (product > bestProduct) {
      bestProduct = product
      bestUtil = [u1, u2]
    }
  }

  // Check Pareto optimality
  const isPO = isParetoOptimal(bestUtil, problem)

  return {
    utilities: bestUtil,
    isParetoOptimal: isPO,
    isIndividuallyRational: bestUtil[0] >= d1 && bestUtil[1] >= d2,
    nashProduct: bestProduct,
  }
}

// ============================================================================
// Pareto Optimality
// ============================================================================

/** Check if a utility pair is Pareto optimal in the feasible set */
export function isParetoOptimal(util: [number, number], problem: BargainingProblem): boolean {
  for (const [u1, u2] of problem.feasibleSet) {
    // (u1, u2) strictly dominates util: both >= and at least one >
    if (u1 >= util[0] && u2 >= util[1] && (u1 > util[0] || u2 > util[1])) {
      return false
    }
  }
  return true
}

/** Compute the Pareto frontier of a feasible set */
export function paretoFrontier(feasibleSet: [number, number][]): [number, number][] {
  return feasibleSet.filter(point => isParetoOptimal(point, {
    feasibleSet,
    disagreementPoint: [0, 0],
  }))
}

// ============================================================================
// Kalai-Smorodinsky Solution
// ============================================================================

/**
 * Compute the Kalai-Smorodinsky bargaining solution.
 * This solution preserves the ratio of maximum gains.
 * The ideal point is (max_u1, max_u2) where max_ui = max utility player i can get.
 * The solution is on the line from the disagreement point to the ideal point.
 */
export function kalaiSmorodinskySolution(problem: BargainingProblem): BargainingSolution {
  const [d1, d2] = problem.disagreementPoint

  // Find ideal point: maximum each player can achieve
  let maxU1 = d1
  let maxU2 = d2

  for (const [u1, u2] of problem.feasibleSet) {
    if (u1 >= d1 && u2 >= d2) {
      maxU1 = Math.max(maxU1, u1)
      maxU2 = Math.max(maxU2, u2)
    }
  }

  // Find the point on the line from (d1, d2) to (maxU1, maxU2)
  // that is on the Pareto frontier
  const gain1 = maxU1 - d1
  const gain2 = maxU2 - d2

  if (gain1 === 0 || gain2 === 0) {
    return {
      utilities: [d1, d2],
      isParetoOptimal: false,
      isIndividuallyRational: true,
      nashProduct: 0,
    }
  }

  let bestUtil: [number, number] = [d1, d2]
  let bestRatio = -Infinity

  for (const [u1, u2] of problem.feasibleSet) {
    if (u1 < d1 || u2 < d2) continue

    // Ratio of gains
    const r1 = gain1 > 0 ? (u1 - d1) / gain1 : 0
    const r2 = gain2 > 0 ? (u2 - d2) / gain2 : 0

    // The KS solution equalizes r1 and r2
    const minRatio = Math.min(r1, r2)
    if (minRatio > bestRatio) {
      bestRatio = minRatio
      bestUtil = [u1, u2]
    }
  }

  const nashProduct = (bestUtil[0] - d1) * (bestUtil[1] - d2)

  return {
    utilities: bestUtil,
    isParetoOptimal: isParetoOptimal(bestUtil, problem),
    isIndividuallyRational: bestUtil[0] >= d1 && bestUtil[1] >= d2,
    nashProduct,
  }
}

// ============================================================================
// Egalitarian Solution
// ============================================================================

/**
 * Compute the egalitarian (maximin) bargaining solution.
 * Maximizes min(u1 - d1, u2 - d2).
 */
export function egalitarianSolution(problem: BargainingProblem): BargainingSolution {
  const [d1, d2] = problem.disagreementPoint
  let bestUtil: [number, number] = [d1, d2]
  let bestMinGain = 0

  for (const [u1, u2] of problem.feasibleSet) {
    if (u1 < d1 || u2 < d2) continue

    const minGain = Math.min(u1 - d1, u2 - d2)
    if (minGain > bestMinGain) {
      bestMinGain = minGain
      bestUtil = [u1, u2]
    }
  }

  const nashProduct = (bestUtil[0] - d1) * (bestUtil[1] - d2)

  return {
    utilities: bestUtil,
    isParetoOptimal: isParetoOptimal(bestUtil, problem),
    isIndividuallyRational: bestUtil[0] >= d1 && bestUtil[1] >= d2,
    nashProduct,
  }
}

// ============================================================================
// Nash Axioms Verification
// ============================================================================

/** Verify Pareto optimality axiom */
export function verifyParetoAxiom(solutions: BargainingSolution[]): boolean {
  return solutions.every(s => s.isParetoOptimal || s.nashProduct === 0)
}

/** Verify individual rationality axiom */
export function verifyIndividualRationality(solutions: BargainingSolution[]): boolean {
  return solutions.every(s => s.isIndividuallyRational)
}

/** Verify symmetry axiom: if the problem is symmetric, the solution is symmetric */
export function verifySymmetryAxiom(
  problem: BargainingProblem,
  solution: BargainingSolution
): boolean {
  // Check if the feasible set is symmetric (swapping players gives the same set)
  const symmetric = problem.feasibleSet.every(([u1, u2]) =>
    problem.feasibleSet.some(([v1, v2]) => v1 === u2 && v2 === u1)
  )

  if (!symmetric) return true // Axiom only applies to symmetric problems

  const [d1, d2] = problem.disagreementPoint
  if (d1 !== d2) return true

  // Solution should be symmetric
  return Math.abs(solution.utilities[0] - solution.utilities[1]) < 1e-10
}

/** Verify scale invariance: multiplying utilities by constants preserves the solution structure */
export function verifyScaleInvariance(
  problem: BargainingProblem,
  s1: number,
  s2: number
): boolean {
  const sol1 = nashBargainingSolution(problem)

  const scaledSet: [number, number][] = problem.feasibleSet.map(([u1, u2]) =>
    [u1 * s1, u2 * s2] as [number, number]
  )
  const scaledDisagreement: [number, number] = [
    problem.disagreementPoint[0] * s1,
    problem.disagreementPoint[1] * s2,
  ]

  const scaledProblem: BargainingProblem = {
    feasibleSet: scaledSet,
    disagreementPoint: scaledDisagreement,
  }

  const sol2 = nashBargainingSolution(scaledProblem)

  // Scale invariance: the scaled solution, when un-scaled, should match the original
  const unscaledSol: [number, number] = [
    sol2.utilities[0] / s1,
    sol2.utilities[1] / s2,
  ]

  return Math.abs(unscaledSol[0] - sol1.utilities[0]) < 1e-6
    && Math.abs(unscaledSol[1] - sol1.utilities[1]) < 1e-6
}

// ============================================================================
// Cooperative Game Theory
// ============================================================================

/** A cooperative game: characteristic function v maps coalitions to values */
export interface CooperativeGame {
  players: number[]
  /** Characteristic function: v(S) for each subset S */
  characteristicFunction: Map<string, number>
}

/** Convert a coalition to a key */
function coalitionKey(players: number[]): string {
  return [...players].sort((a, b) => a - b).join(',')
}

/** Create a cooperative game from a characteristic function */
export function createCooperativeGame(
  players: number[],
  v: (coalition: number[]) => number
): CooperativeGame {
  const characteristicFunction = new Map<string, number>()
  const n = players.length

  // Enumerate all subsets
  for (let mask = 0; mask < (1 << n); mask++) {
    const coalition: number[] = []
    for (let i = 0; i < n; i++) {
      if (mask & (1 << i)) coalition.push(players[i])
    }
    characteristicFunction.set(coalitionKey(coalition), v(coalition))
  }

  return { players, characteristicFunction }
}

/** Compute the Shapley value for each player */
export function shapleyValue(game: CooperativeGame): number[] {
  const n = game.players.length
  const values = new Array(n).fill(0)

  for (let i = 0; i < n; i++) {
    const player = game.players[i]
    const others = game.players.filter(p => p !== i)

    // Sum over all permutations of other players
    const permutations = generatePermutations(others)
    let total = 0

    for (const perm of permutations) {
      // Insert player at each position and compute marginal contribution
      for (let pos = 0; pos <= others.length; pos++) {
        const before = perm.slice(0, pos)
        const coalitionWithPlayer = [...before, player]

        const vWithout = game.characteristicFunction.get(coalitionKey(before)) ?? 0
        const vWith = game.characteristicFunction.get(coalitionKey(coalitionWithPlayer)) ?? 0
        total += vWith - vWithout
      }
    }

    values[i] = total / (permutations.length * (others.length + 1))
  }

  return values
}

/** Generate permutations */
function generatePermutations<T>(arr: T[]): T[][] {
  if (arr.length <= 1) return [arr]
  const result: T[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of generatePermutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

/** Compute the core of a cooperative game */
export function computeCore(game: CooperativeGame): number[][] {
  const n = game.players.length
  const v = (coalition: number[]) =>
    game.characteristicFunction.get(coalitionKey(coalition)) ?? 0

  const grandCoalition = v(game.players)
  const core: number[][] = []

  // Check all possible allocations (discretized for finite computation)
  const steps = 20
  const step = grandCoalition / steps

  // Generate all allocations
  function generateAllocations(remaining: number, playersLeft: number): number[][] {
    if (playersLeft === 1) return [[remaining]]
    const allocs: number[][] = []
    for (let x = 0; x <= remaining + step / 2; x += step) {
      const rest = generateAllocations(remaining - x, playersLeft - 1)
      for (const r of rest) {
        allocs.push([x, ...r])
      }
    }
    return allocs
  }

  const allocs = generateAllocations(grandCoalition, n)

  for (const allocation of allocs) {
    // Check: sum = v(N)
    if (Math.abs(allocation.reduce((a, b) => a + b, 0) - grandCoalition) > step) continue

    // Check: for every coalition S, sum of x_i for i in S >= v(S)
    let valid = true
    for (let mask = 0; mask < (1 << n) && valid; mask++) {
      const coalition: number[] = []
      let allocSum = 0
      for (let i = 0; i < n; i++) {
        if (mask & (1 << i)) {
          coalition.push(game.players[i])
          allocSum += allocation[i]
        }
      }
      if (coalition.length === 0) continue
      if (allocSum < v(coalition) - step) {
        valid = false
      }
    }

    if (valid) core.push(allocation)
  }

  return core
}

/** Check if the core is non-empty */
export function coreExists(game: CooperativeGame): boolean {
  return computeCore(game).length > 0
}

// ============================================================================
// Bargaining Power
// ============================================================================

/**
 * Compute the Nash bargaining power index.
 * Player 1's power = (u1* - d1) / ((u1* - d1) + (u2* - d2))
 */
export function bargainingPower(solution: BargainingSolution, problem: BargainingProblem): [number, number] {
  const [d1, d2] = problem.disagreementPoint
  const [u1, u2] = solution.utilities
  const gain1 = u1 - d1
  const gain2 = u2 - d2
  const total = gain1 + gain2

  if (total === 0) return [0.5, 0.5]
  return [gain1 / total, gain2 / total]
}

// ============================================================================
// Theorems
// ============================================================================

export function runBargainingTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Simple bargaining problem: divide $10 between two players
  const simpleProblem: BargainingProblem = {
    feasibleSet: [
      [0, 10], [1, 9], [2, 8], [3, 7], [4, 6], [5, 5],
      [6, 4], [7, 3], [8, 2], [9, 1], [10, 0],
    ],
    disagreementPoint: [0, 0],
  }

  // Nash bargaining solution
  const nash = nashBargainingSolution(simpleProblem)
  results.push({
    name: 'nash_solution_individually_rational',
    result: nash.isIndividuallyRational
  })
  results.push({
    name: 'nash_solution_symmetric',
    result: Math.abs(nash.utilities[0] - nash.utilities[1]) < 1e-10
      && nash.utilities[0] === 5
  })
  results.push({
    name: 'nash_product_maximized',
    result: nash.nashProduct === 25 // 5 * 5
  })

  // KS solution
  const ks = kalaiSmorodinskySolution(simpleProblem)
  results.push({
    name: 'ks_solution_individually_rational',
    result: ks.isIndividuallyRational
  })

  // Egalitarian solution
  const egal = egalitarianSolution(simpleProblem)
  results.push({
    name: 'egalitarian_equal_gains',
    result: Math.abs(egal.utilities[0] - egal.utilities[1]) < 1e-10
  })

  // Asymmetric problem
  const asymProblem: BargainingProblem = {
    feasibleSet: [
      [2, 2], [4, 1], [1, 4], [3, 3], [5, 0], [0, 5],
    ],
    disagreementPoint: [1, 1],
  }

  const asymNash = nashBargainingSolution(asymProblem)
  results.push({
    name: 'asymmetric_nash_individually_rational',
    result: asymNash.isIndividuallyRational
  })

  // Pareto frontier
  const frontier = paretoFrontier(simpleProblem.feasibleSet)
  results.push({
    name: 'pareto_frontier_nonempty',
    result: frontier.length > 0
  })
  results.push({
    name: 'pareto_frontier_contains_nash',
    result: frontier.some(([u1, u2]) => u1 === nash.utilities[0] && u2 === nash.utilities[1])
  })

  // Nash axioms
  results.push({
    name: 'verify_pareto_axiom',
    result: verifyParetoAxiom([nash])
  })
  results.push({
    name: 'verify_individual_rationality',
    result: verifyIndividualRationality([nash, ks, egal])
  })
  results.push({
    name: 'verify_symmetry_axiom',
    result: verifySymmetryAxiom(simpleProblem, nash)
  })

  // Scale invariance
  results.push({
    name: 'verify_scale_invariance',
    result: verifyScaleInvariance(simpleProblem, 2, 3)
  })

  // Bargaining power
  const power = bargainingPower(nash, simpleProblem)
  results.push({
    name: 'bargaining_power_symmetric',
    result: Math.abs(power[0] - 0.5) < 1e-10 && Math.abs(power[1] - 0.5) < 1e-10
  })

  // Cooperative game - simple example
  const simpleGame = createCooperativeGame([0, 1], (coalition) => {
    if (coalition.length === 0) return 0
    if (coalition.length === 2) return 10
    return 0 // Individual players can't generate value
  })

  const core = computeCore(simpleGame)
  results.push({
    name: 'core_nonempty_simple',
    result: core.length > 0
  })

  // Shapley value
  const sv = shapleyValue(simpleGame)
  results.push({
    name: 'shapley_value_efficient',
    result: Math.abs(sv[0] + sv[1] - 10) < 1e-10
  })
  results.push({
    name: 'shapley_value_symmetric',
    result: Math.abs(sv[0] - sv[1]) < 1e-10
  })

  // Three-player game
  const threePlayerGame = createCooperativeGame([0, 1, 2], (coalition) => {
    if (coalition.length === 0) return 0
    if (coalition.length === 1) return 0
    if (coalition.length === 3) return 12
    return 6 // Any two players can generate 6
  })

  const sv3 = shapleyValue(threePlayerGame)
  results.push({
    name: 'shapley_value_3player_efficient',
    result: Math.abs(sv3[0] + sv3[1] + sv3[2] - 12) < 1e-10
  })
  results.push({
    name: 'shapley_value_3player_symmetric',
    result: Math.abs(sv3[0] - sv3[1]) < 1e-10 && Math.abs(sv3[1] - sv3[2]) < 1e-10
  })

  return results
}
