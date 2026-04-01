/**
 * Optimal Transport: Wasserstein distances, transport plans, Kantorovich duality,
 * Sinkhorn algorithm, Monge problem.
 *
 * Inspired by mathlib4's MeasureTheory.* and Optimization.* hierarchies.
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

export function createOptimalTransportEnv(): Environment {
  const env = Environment.empty()
  env.axiom('WassersteinDistance', eSort(lvlSucc(lvlZero)))
  env.axiom('TransportPlan', eSort(lvlSucc(lvlZero)))
  env.axiom('KantorovichDuality', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Discrete distributions
// ---------------------------------------------------------------------------

export interface DiscreteDistribution {
  /** Support points (positions in R^d, but here we use 1D) */
  points: number[]
  /** Probabilities (must sum to 1, same length as points) */
  weights: number[]
}

/** Create a discrete distribution from points and weights. Normalizes weights. */
export function makeDistribution(points: number[], weights: number[]): DiscreteDistribution {
  const total = weights.reduce((s, w) => s + w, 0)
  return {
    points,
    weights: weights.map(w => w / total),
  }
}

/** Uniform distribution over given points. */
export function uniformDistribution(points: number[]): DiscreteDistribution {
  const n = points.length
  return { points, weights: new Array(n).fill(1 / n) }
}

// ---------------------------------------------------------------------------
// Cost functions
// ---------------------------------------------------------------------------

export type CostFunction = (x: number, y: number) => number

/** Squared Euclidean distance (for W_2). */
export const squaredCost: CostFunction = (x, y) => (x - y) ** 2

/** Absolute distance (for W_1). */
export const absoluteCost: CostFunction = (x, y) => Math.abs(x - y)

// ---------------------------------------------------------------------------
// Transport plan
// ---------------------------------------------------------------------------

/**
 * A transport plan is a matrix gamma where gamma[i][j] represents
 * the amount of mass transported from source[i] to target[j].
 * It must satisfy: row sums = source weights, col sums = target weights.
 */
export interface TransportPlan {
  gamma: number[][]
  source: DiscreteDistribution
  target: DiscreteDistribution
}

/**
 * Compute the cost of a transport plan.
 */
export function transportCost(plan: TransportPlan, cost: CostFunction): number {
  let total = 0
  for (let i = 0; i < plan.source.points.length; i++) {
    for (let j = 0; j < plan.target.points.length; j++) {
      total += plan.gamma[i][j] * cost(plan.source.points[i], plan.target.points[j])
    }
  }
  return total
}

/**
 * Check if a transport plan is valid: non-negative entries,
 * row sums match source, column sums match target.
 */
export function isValidTransportPlan(
  plan: TransportPlan,
  tolerance: number = 1e-10
): boolean {
  const m = plan.source.points.length
  const n = plan.target.points.length

  // Check non-negative
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      if (plan.gamma[i][j] < -tolerance) return false
    }
  }

  // Check row sums
  for (let i = 0; i < m; i++) {
    const rowSum = plan.gamma[i].reduce((s, v) => s + v, 0)
    if (Math.abs(rowSum - plan.source.weights[i]) > tolerance) return false
  }

  // Check column sums
  for (let j = 0; j < n; j++) {
    let colSum = 0
    for (let i = 0; i < m; i++) colSum += plan.gamma[i][j]
    if (Math.abs(colSum - plan.target.weights[j]) > tolerance) return false
  }

  return true
}

// ---------------------------------------------------------------------------
// Wasserstein distance (W1) via exact computation for 1D
// ---------------------------------------------------------------------------

/**
 * Compute the W1 (Earth Mover's) distance between two 1D discrete distributions.
 * For 1D distributions, this can be computed exactly using the CDF:
 * W1(mu, nu) = integral |F(x) - G(x)| dx
 * where F, G are the CDFs.
 */
export function wasserstein1D(
  source: DiscreteDistribution,
  target: DiscreteDistribution,
  p: number = 1
): number {
  // Merge and sort all support points
  const allPoints = new Set([...source.points, ...target.points])
  const sorted = Array.from(allPoints).sort((a, b) => a - b)

  // Compute CDFs
  const sourceCDF = (x: number): number => {
    let sum = 0
    for (let i = 0; i < source.points.length; i++) {
      if (source.points[i] <= x) sum += source.weights[i]
    }
    return sum
  }

  const targetCDF = (x: number): number => {
    let sum = 0
    for (let i = 0; i < target.points.length; i++) {
      if (target.points[i] <= x) sum += target.weights[i]
    }
    return sum
  }

  // Numerical integration
  let result = 0
  for (let k = 0; k < sorted.length - 1; k++) {
    const x0 = sorted[k]
    const x1 = sorted[k + 1]
    const mid = (x0 + x1) / 2
    const diff = Math.abs(sourceCDF(mid) - targetCDF(mid))
    result += Math.pow(diff, p) * (x1 - x0)
  }

  return Math.pow(result, 1 / p)
}

// ---------------------------------------------------------------------------
// Wasserstein distance via linear programming (network simplex idea)
// ---------------------------------------------------------------------------

/**
 * Compute the Wasserstein-p distance between two discrete distributions
 * using a simple iterative algorithm (brief approximations for small problems).
 *
 * For the general case, we use a simple iterative proportional fitting
 * followed by cost minimization.
 */
export function wassersteinDistance(
  source: DiscreteDistribution,
  target: DiscreteDistribution,
  cost: CostFunction = absoluteCost,
  p: number = 1
): number {
  const m = source.points.length
  const n = target.points.length

  // Build cost matrix
  const costMatrix: number[][] = []
  for (let i = 0; i < m; i++) {
    costMatrix[i] = []
    for (let j = 0; j < n; j++) {
      costMatrix[i][j] = Math.pow(cost(source.points[i], target.points[j]), p)
    }
  }

  // Solve the optimal transport via the Hungarian-like method for small problems
  // Use the north-west corner method as initialization, then improve
  const gamma = solveOT(source.weights, target.weights, costMatrix, m, n)

  // Compute total cost
  let totalCost = 0
  for (let i = 0; i < m; i++) {
    for (let j = 0; j < n; j++) {
      totalCost += gamma[i][j] * costMatrix[i][j]
    }
  }

  return Math.pow(totalCost, 1 / p)
}

/**
 * Solve discrete OT using iterative row/column scaling and improvement.
 * This is a simplified transportation simplex.
 */
function solveOT(
  supply: number[],
  demand: number[],
  cost: number[][],
  m: number,
  n: number
): number[][] {
  // Initialize with north-west corner method
  const gamma: number[][] = Array.from({ length: m }, () => new Array(n).fill(0))
  const s = supply.slice()
  const d = demand.slice()
  let i = 0
  let j = 0
  while (i < m && j < n) {
    const alloc = Math.min(s[i], d[j])
    gamma[i][j] = alloc
    s[i] -= alloc
    d[j] -= alloc
    if (s[i] < 1e-15) i++
    if (d[j] < 1e-15) j++
  }

  // Improve via local swaps (stepping stone method simplified)
  for (let iter = 0; iter < 200; iter++) {
    let improved = false
    // Compute dual variables (u, v) for basic cells
    const u = new Array(m).fill(NaN)
    const v = new Array(n).fill(NaN)
    u[0] = 0
    // BFS to determine u, v
    let changed = true
    while (changed) {
      changed = false
      for (let ii = 0; ii < m; ii++) {
        for (let jj = 0; jj < n; jj++) {
          if (gamma[ii][jj] > 1e-15) {
            if (!isNaN(u[ii]) && isNaN(v[jj])) {
              v[jj] = cost[ii][jj] - u[ii]
              changed = true
            } else if (isNaN(u[ii]) && !isNaN(v[jj])) {
              u[ii] = cost[ii][jj] - v[jj]
              changed = true
            }
          }
        }
      }
    }

    // Find the most negative reduced cost
    let bestDelta = 0
    let bestI = -1
    let bestJ = -1
    for (let ii = 0; ii < m; ii++) {
      for (let jj = 0; jj < n; jj++) {
        if (gamma[ii][jj] < 1e-15) {
          const ui = isNaN(u[ii]) ? 0 : u[ii]
          const vj = isNaN(v[jj]) ? 0 : v[jj]
          const reducedCost = cost[ii][jj] - ui - vj
          if (reducedCost < bestDelta - 1e-10) {
            bestDelta = reducedCost
            bestI = ii
            bestJ = jj
          }
        }
      }
    }

    if (bestI === -1) break // optimal

    // Add (bestI, bestJ) to basis and find a cycle to adjust
    // Simplified: just do a direct swap if possible
    // Find a basic cell in the same row or column to swap
    let swapCol = -1
    for (let jj = 0; jj < n; jj++) {
      if (jj !== bestJ && gamma[bestI][jj] > 1e-15) {
        swapCol = jj
        break
      }
    }

    if (swapCol !== -1) {
      // Find basic cell in bestJ column
      let swapRow = -1
      for (let ii = 0; ii < m; ii++) {
        if (ii !== bestI && gamma[ii][bestJ] > 1e-15) {
          swapRow = ii
          break
        }
      }

      if (swapRow !== -1) {
        // We have a cycle: (bestI, bestJ) -> (bestI, swapCol) -> (swapRow, swapCol) -> (swapRow, bestJ)
        const theta = Math.min(gamma[bestI][swapCol], gamma[swapRow][bestJ])
        gamma[bestI][bestJ] += theta
        gamma[bestI][swapCol] -= theta
        gamma[swapRow][bestJ] -= theta
        gamma[swapRow][swapCol] += theta
        improved = true
      }
    }

    if (!improved) break
  }

  return gamma
}

// ---------------------------------------------------------------------------
// Sinkhorn algorithm (entropic regularization)
// ---------------------------------------------------------------------------

/**
 * Compute the optimal transport plan using the Sinkhorn algorithm
 * with entropic regularization.
 *
 * Solves: min_{gamma} sum c_{ij} * gamma_{ij} + epsilon * sum gamma_{ij} * log(gamma_{ij})
 * s.t. gamma * 1 = a, gamma^T * 1 = b, gamma >= 0
 */
export function sinkhornTransport(
  source: DiscreteDistribution,
  target: DiscreteDistribution,
  cost: CostFunction = absoluteCost,
  epsilon: number = 0.1,
  maxIter: number = 1000,
  tolerance: number = 1e-8
): TransportPlan {
  const m = source.points.length
  const n = target.points.length

  // Build kernel matrix K_{ij} = exp(-C_{ij} / epsilon)
  const K: number[][] = []
  for (let i = 0; i < m; i++) {
    K[i] = []
    for (let j = 0; j < n; j++) {
      K[i][j] = Math.exp(-cost(source.points[i], target.points[j]) / epsilon)
    }
  }

  // Initialize u = ones(m), v = ones(n)
  let u = new Array(m).fill(1)
  let v = new Array(n).fill(1)

  // Sinkhorn iterations
  for (let iter = 0; iter < maxIter; iter++) {
    // u = a ./ (K * v)
    const newU = new Array(m)
    for (let i = 0; i < m; i++) {
      let sum = 0
      for (let j = 0; j < n; j++) sum += K[i][j] * v[j]
      newU[i] = source.weights[i] / (sum + 1e-300)
    }

    // v = b ./ (K^T * u)
    const newV = new Array(n)
    for (let j = 0; j < n; j++) {
      let sum = 0
      for (let i = 0; i < m; i++) sum += K[i][j] * newU[i]
      newV[j] = target.weights[j] / (sum + 1e-300)
    }

    // Check convergence
    let maxDiff = 0
    for (let i = 0; i < m; i++) maxDiff = Math.max(maxDiff, Math.abs(newU[i] - u[i]))
    for (let j = 0; j < n; j++) maxDiff = Math.max(maxDiff, Math.abs(newV[j] - v[j]))

    u = newU
    v = newV

    if (maxDiff < tolerance) break
  }

  // Compute gamma = diag(u) * K * diag(v)
  const gamma: number[][] = []
  for (let i = 0; i < m; i++) {
    gamma[i] = []
    for (let j = 0; j < n; j++) {
      gamma[i][j] = u[i] * K[i][j] * v[j]
    }
  }

  return { gamma, source, target }
}

// ---------------------------------------------------------------------------
// Kantorovich duality
// ---------------------------------------------------------------------------

/**
 * Compute the Kantorovich dual potentials.
 *
 * The dual of the OT problem is:
 * max_{phi, psi} sum_i a_i * phi_i + sum_j b_j * psi_j
 * s.t. phi_i + psi_j <= c_{ij}
 *
 * Returns the dual objective value (lower bound on optimal transport).
 */
export function kantorovichDual(
  source: DiscreteDistribution,
  target: DiscreteDistribution,
  cost: CostFunction = absoluteCost,
  p: number = 1
): { phi: number[]; psi: number[]; dualValue: number } {
  const m = source.points.length
  const n = target.points.length

  // Initialize dual potentials via c-transform
  const phi = new Array(m).fill(0)
  const psi = new Array(n).fill(0)

  // Iterative c-transform: phi_i = min_j (c_{ij} - psi_j), then psi_j = min_i (c_{ij} - phi_i)
  for (let iter = 0; iter < 200; iter++) {
    // Update phi
    for (let i = 0; i < m; i++) {
      let minVal = Infinity
      for (let j = 0; j < n; j++) {
        const cij = Math.pow(cost(source.points[i], target.points[j]), p)
        minVal = Math.min(minVal, cij - psi[j])
      }
      phi[i] = minVal
    }

    // Update psi
    for (let j = 0; j < n; j++) {
      let minVal = Infinity
      for (let i = 0; i < m; i++) {
        const cij = Math.pow(cost(source.points[i], target.points[j]), p)
        minVal = Math.min(minVal, cij - phi[i])
      }
      psi[j] = minVal
    }
  }

  // Dual value
  let dualValue = 0
  for (let i = 0; i < m; i++) dualValue += source.weights[i] * phi[i]
  for (let j = 0; j < n; j++) dualValue += target.weights[j] * psi[j]

  return { phi, psi, dualValue }
}

// ---------------------------------------------------------------------------
// Monge problem
// ---------------------------------------------------------------------------

/**
 * Solve the Monge problem for 1D distributions.
 * For 1D distributions, the optimal Monge map is the monotone transport:
 * T(x) = G^{-1}(F(x)) where F is source CDF and G is target CDF.
 */
export function mongeMap1D(
  source: DiscreteDistribution,
  target: DiscreteDistribution
): Map<number, number> {
  // Sort both distributions by point values
  const sortedSource = source.points
    .map((p, i) => ({ point: p, weight: source.weights[i] }))
    .sort((a, b) => a.point - b.point)
  const sortedTarget = target.points
    .map((p, i) => ({ point: p, weight: target.weights[i] }))
    .sort((a, b) => a.point - b.point)

  const result = new Map<number, number>()

  // Compute cumulative distributions and map
  let sourceCDF = 0
  let targetIdx = 0
  let targetCDF = 0

  for (let i = 0; i < sortedSource.length; i++) {
    sourceCDF += sortedSource[i].weight
    // Find the target point whose CDF matches
    while (targetIdx < sortedTarget.length - 1 && targetCDF + sortedTarget[targetIdx].weight < sourceCDF) {
      targetCDF += sortedTarget[targetIdx].weight
      targetIdx++
    }
    result.set(sortedSource[i].point, sortedTarget[targetIdx].point)
  }

  return result
}

// ---------------------------------------------------------------------------
// Theorem runner
// ---------------------------------------------------------------------------

export function runOptimalTransportTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. W1 distance is symmetric
  {
    const mu = uniformDistribution([0, 1, 2])
    const nu = uniformDistribution([1, 2, 3])
    const d1 = wasserstein1D(mu, nu)
    const d2 = wasserstein1D(nu, mu)
    results.push({
      name: 'Wasserstein distance is symmetric',
      result: Math.abs(d1 - d2) < 1e-10,
    })
  }

  // 2. W distance satisfies triangle inequality
  {
    const mu = uniformDistribution([0])
    const nu = uniformDistribution([3])
    const sigma = uniformDistribution([1])
    const d12 = wasserstein1D(mu, nu)
    const d13 = wasserstein1D(mu, sigma)
    const d23 = wasserstein1D(sigma, nu)
    results.push({
      name: 'Wasserstein distance satisfies triangle inequality',
      result: d12 <= d13 + d23 + 1e-10,
    })
  }

  // 3. W distance is zero iff distributions are identical
  {
    const mu = uniformDistribution([1, 2, 3])
    const sameMu = uniformDistribution([1, 2, 3])
    const different = uniformDistribution([1, 2, 4])
    const dSame = wasserstein1D(mu, sameMu)
    const dDiff = wasserstein1D(mu, different)
    results.push({
      name: 'Wasserstein distance zero for identical distributions',
      result: dSame < 1e-10 && dDiff > 1e-10,
    })
  }

  // 4. Transport plan validity for Sinkhorn
  {
    const mu = makeDistribution([0, 1], [0.4, 0.6])
    const nu = makeDistribution([0.5, 1.5], [0.5, 0.5])
    const plan = sinkhornTransport(mu, nu, absoluteCost, 0.05, 500)
    results.push({
      name: 'Sinkhorn transport plan is valid',
      result: isValidTransportPlan(plan, 1e-4),
    })
  }

  // 5. Kantorovich duality: dual value <= primal value
  {
    const mu = makeDistribution([0, 1, 2], [0.3, 0.4, 0.3])
    const nu = makeDistribution([1, 2, 3], [0.5, 0.3, 0.2])
    const primal = wassersteinDistance(mu, nu, absoluteCost, 1)
    const { dualValue } = kantorovichDual(mu, nu, absoluteCost, 1)
    results.push({
      name: 'Kantorovich duality: dual <= primal',
      result: dualValue <= primal + 1e-4,
    })
  }

  // 6. Sinkhorn converges to approximately the same cost as direct OT
  {
    const mu = makeDistribution([0, 2], [0.5, 0.5])
    const nu = makeDistribution([1, 3], [0.5, 0.5])
    const directDist = wassersteinDistance(mu, nu, absoluteCost, 1)
    // Use moderate epsilon for better convergence
    const plan = sinkhornTransport(mu, nu, absoluteCost, 0.1, 2000)
    const sinkhornCost = transportCost(plan, absoluteCost)
    results.push({
      name: 'Sinkhorn approximates direct OT (moderate epsilon)',
      result: Math.abs(sinkhornCost - directDist) / (directDist + 1e-10) < 0.5,
    })
  }

  // 7. Monge map correctness for shifted distributions
  {
    const mu = uniformDistribution([0, 1, 2, 3, 4])
    const nu = uniformDistribution([5, 6, 7, 8, 9])
    const mongeMap = mongeMap1D(mu, nu)
    // Every source point should map to a target point shifted by 5
    let correct = true
    for (const [x, y] of mongeMap) {
      if (Math.abs(y - (x + 5)) > 1e-10) {
        correct = false
        break
      }
    }
    results.push({
      name: 'Monge map for shifted distributions',
      result: correct,
    })
  }

  // 8. W2 distance for known distributions
  {
    // Two point masses: W2(delta_0, delta_1) = 1
    const mu = makeDistribution([0], [1])
    const nu = makeDistribution([1], [1])
    const d = wassersteinDistance(mu, nu, squaredCost, 2)
    results.push({
      name: 'W2 distance for point masses',
      result: Math.abs(d - 1) < 1e-10,
    })
  }

  // 9. W1 distance between uniform and shifted uniform
  {
    const mu = uniformDistribution([0, 1, 2, 3, 4])
    const nu = uniformDistribution([1, 2, 3, 4, 5])
    const d = wasserstein1D(mu, nu)
    // Each point shifted by 1, so W1 = 1
    results.push({
      name: 'W1 distance for shifted uniform',
      result: Math.abs(d - 1) < 1e-10,
    })
  }

  // 10. Sinkhorn plan entries are non-negative
  {
    const mu = makeDistribution([0, 1, 2], [0.3, 0.3, 0.4])
    const nu = makeDistribution([0.5, 1.5, 2.5], [0.25, 0.5, 0.25])
    const plan = sinkhornTransport(mu, nu, squaredCost, 0.01, 1000)
    let nonNeg = true
    for (let i = 0; i < plan.gamma.length; i++) {
      for (let j = 0; j < plan.gamma[0].length; j++) {
        if (plan.gamma[i][j] < -1e-8) {
          nonNeg = false
          break
        }
      }
    }
    results.push({
      name: 'Sinkhorn plan entries are non-negative',
      result: nonNeg,
    })
  }

  // 11. Make distribution normalizes weights
  {
    const d = makeDistribution([0, 1], [3, 7])
    const sum = d.weights.reduce((s, w) => s + w, 0)
    results.push({
      name: 'makeDistribution normalizes weights to sum to 1',
      result: Math.abs(sum - 1) < 1e-10,
    })
  }

  // 12. W1 between delta and delta = 0
  {
    const mu = makeDistribution([5], [1])
    const nu = makeDistribution([5], [1])
    const d = wasserstein1D(mu, nu)
    results.push({
      name: 'W1 distance zero for identical point masses',
      result: Math.abs(d) < 1e-10,
    })
  }

  return results
}
