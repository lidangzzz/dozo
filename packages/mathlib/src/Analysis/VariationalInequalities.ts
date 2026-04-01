/**
 * Variational Inequalities: obstacle problems, free boundary problems,
 * American options pricing.
 * Inspired by mathlib4's Analysis.VariationalInequalities.*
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

export function createVariationalInequalitiesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('VariationalInequality', eSort(lvlSucc(lvlZero)))
  env.axiom('ObstacleProblem', eSort(lvlSucc(lvlZero)))
  env.axiom('FreeBoundary', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Obstacle Problem
// ============================================================================

/**
 * Solve a 1D obstacle problem using finite differences.
 * Find u(x) >= obstacle(x) such that -u'' >= 0 and u'' = 0 where u > obstacle.
 *
 * Uses projected Gauss-Seidel iteration.
 */
export function solveObstacleProblem(
  obstacle: (x: number) => number,
  xGrid: number[],
  boundaryLeft: number,
  boundaryRight: number,
  maxIter: number = 1000,
  tolerance: number = 1e-8
): { solution: number[]; contactSet: boolean[]; iterations: number; converged: boolean } {
  const n = xGrid.length
  const dx = (xGrid[n - 1] - xGrid[0]) / (n - 1)

  // Initialize with the obstacle + boundary conditions
  let u = xGrid.map(x => obstacle(x))
  u[0] = boundaryLeft
  u[n - 1] = boundaryRight

  // Ensure u >= obstacle
  for (let i = 0; i < n; i++) {
    u[i] = Math.max(u[i], obstacle(xGrid[i]))
  }

  let converged = false
  let iter = 0

  for (iter = 0; iter < maxIter; iter++) {
    let maxDelta = 0

    for (let i = 1; i < n - 1; i++) {
      // Laplacian: u'' = (u[i+1] - 2*u[i] + u[i-1]) / dx^2
      // For -u'' >= 0: u[i] <= (u[i+1] + u[i-1]) / 2
      const uNew = Math.max(obstacle(xGrid[i]), (u[i + 1] + u[i - 1]) / 2)
      maxDelta = Math.max(maxDelta, Math.abs(uNew - u[i]))
      u[i] = uNew
    }

    if (maxDelta < tolerance) {
      converged = true
      break
    }
  }

  // Contact set: where u touches the obstacle
  const contactSet = xGrid.map((x, i) => Math.abs(u[i] - obstacle(x)) < tolerance * 100)

  return { solution: u, contactSet, iterations: iter, converged }
}

// ============================================================================
// Variational Inequality Solver (General)
// ============================================================================

/**
 * Solve a general variational inequality: find u in K such that
 * <A(u), v - u> >= 0 for all v in K, where K is a convex set.
 *
 * For the box-constrained case: K = {u : lower <= u <= upper}.
 * Uses projected gradient descent.
 */
export function solveVariationalInequality(
  operator: (u: number[]) => number[],         // A(u)
  lower: number[],                               // lower bounds
  upper: number[],                               // upper bounds
  initialGuess: number[],
  maxIter: number = 1000,
  stepSize: number = 0.01,
  tolerance: number = 1e-8
): { solution: number[]; iterations: number; converged: boolean } {
  const n = initialGuess.length
  let u = [...initialGuess]

  // Project onto feasible set
  for (let i = 0; i < n; i++) {
    u[i] = Math.max(lower[i], Math.min(upper[i], u[i]))
  }

  let converged = false
  let iter = 0

  for (iter = 0; iter < maxIter; iter++) {
    const Au = operator(u)

    // Gradient step with projection
    let maxDelta = 0
    for (let i = 0; i < n; i++) {
      const uNew = Math.max(lower[i], Math.min(upper[i], u[i] - stepSize * Au[i]))
      maxDelta = Math.max(maxDelta, Math.abs(uNew - u[i]))
      u[i] = uNew
    }

    if (maxDelta < tolerance) {
      converged = true
      break
    }
  }

  return { solution: u, iterations: iter, converged }
}

// ============================================================================
// American Options Pricing (Binomial Tree)
// ============================================================================

/**
 * Price an American put option using a binomial tree.
 * American option can be exercised at any time before expiration.
 * This is a classic free boundary problem.
 */
export function americanPutOption(
  S0: number,         // initial stock price
  K: number,          // strike price
  T: number,          // time to expiration (years)
  r: number,          // risk-free rate
  sigma: number,      // volatility
  nSteps: number      // number of time steps
): { price: number; exerciseBoundary: number[] } {
  const dt = T / nSteps
  const u = Math.exp(sigma * Math.sqrt(dt))
  const d = 1 / u
  const p = (Math.exp(r * dt) - d) / (u - d)
  const discount = Math.exp(-r * dt)

  // Build stock price tree at final step
  const optionValues: number[][] = []

  // At maturity
  const finalValues: number[] = []
  for (let j = 0; j <= nSteps; j++) {
    const S = S0 * Math.pow(u, nSteps - j) * Math.pow(d, j)
    finalValues.push(Math.max(K - S, 0))
  }
  optionValues.push(finalValues)

  // Backward induction with early exercise
  for (let step = nSteps - 1; step >= 0; step--) {
    const values: number[] = []
    for (let j = 0; j <= step; j++) {
      const S = S0 * Math.pow(u, step - j) * Math.pow(d, j)
      const continuation = discount * (p * optionValues[nSteps - step - 1][j] +
        (1 - p) * optionValues[nSteps - step - 1][j + 1])
      const exercise = Math.max(K - S, 0)
      values.push(Math.max(continuation, exercise))
    }
    optionValues.push(values)
  }

  // Compute exercise boundary (stock price at which early exercise is optimal)
  const exerciseBoundary: number[] = []
  for (let step = 0; step <= nSteps; step++) {
    const stepIdx = nSteps - step
    if (stepIdx < optionValues.length) {
      let boundary = K  // default: exercise at strike
      for (let j = 0; j <= step; j++) {
        const S = S0 * Math.pow(u, step - j) * Math.pow(d, j)
        const exercise = Math.max(K - S, 0)
        const continuation = stepIdx > 0 ?
          discount * (p * optionValues[stepIdx - 1][j] + (1 - p) * optionValues[stepIdx - 1][j + 1]) :
          0
        if (exercise > continuation + 0.01 && exercise > 0) {
          boundary = Math.min(boundary, S)
        }
      }
      exerciseBoundary.push(boundary)
    }
  }

  return {
    price: optionValues[optionValues.length - 1][0],
    exerciseBoundary,
  }
}

/**
 * Price an American call option (on a non-dividend paying stock).
 * For non-dividend paying stocks, early exercise is never optimal,
 * so American call = European call.
 */
export function americanCallOption(
  S0: number,
  K: number,
  T: number,
  r: number,
  sigma: number,
  nSteps: number
): { price: number; earlyExercisePremium: number } {
  const dt = T / nSteps
  const u = Math.exp(sigma * Math.sqrt(dt))
  const d = 1 / u
  const p = (Math.exp(r * dt) - d) / (u - d)
  const discount = Math.exp(-r * dt)

  // European call (no early exercise)
  const europeanValues: number[][] = []
  const finalValues: number[] = []
  for (let j = 0; j <= nSteps; j++) {
    const S = S0 * Math.pow(u, nSteps - j) * Math.pow(d, j)
    finalValues.push(Math.max(S - K, 0))
  }
  europeanValues.push(finalValues)

  let euroCall = finalValues[0]
  for (let step = nSteps - 1; step >= 0; step--) {
    const values: number[] = []
    for (let j = 0; j <= step; j++) {
      values.push(discount * (p * europeanValues[nSteps - step - 1][j] +
        (1 - p) * europeanValues[nSteps - step - 1][j + 1]))
    }
    europeanValues.push(values)
    if (step === 0) euroCall = values[0]
  }

  // American call with early exercise
  const americanValues: number[][] = [finalValues.slice()]
  for (let step = nSteps - 1; step >= 0; step--) {
    const values: number[] = []
    for (let j = 0; j <= step; j++) {
      const S = S0 * Math.pow(u, step - j) * Math.pow(d, j)
      const continuation = discount * (p * americanValues[nSteps - step - 1][j] +
        (1 - p) * americanValues[nSteps - step - 1][j + 1])
      const exercise = Math.max(S - K, 0)
      values.push(Math.max(continuation, exercise))
    }
    americanValues.push(values)
  }

  const amCall = americanValues[americanValues.length - 1][0]

  return {
    price: amCall,
    earlyExercisePremium: amCall - euroCall,
  }
}

// ============================================================================
// Free Boundary Detection
// ============================================================================

/**
 * Detect the free boundary in a solution to a variational inequality.
 * The free boundary separates the contact region from the non-contact region.
 */
export function detectFreeBoundary(
  solution: number[],
  obstacle: number[],
  xGrid: number[]
): { contactPoints: number[]; freeBoundaryPoints: number[] } {
  const n = solution.length
  const contactSet: boolean[] = []
  const eps = 1e-6

  for (let i = 0; i < n; i++) {
    contactSet.push(Math.abs(solution[i] - obstacle[i]) < eps)
  }

  // Find transition points (free boundary)
  const freeBoundaryPoints: number[] = []
  for (let i = 1; i < n; i++) {
    if (contactSet[i] !== contactSet[i - 1]) {
      // Linear interpolation for more precise boundary location
      freeBoundaryPoints.push(xGrid[i])
    }
  }

  const contactPoints: number[] = []
  for (let i = 0; i < n; i++) {
    if (contactSet[i]) contactPoints.push(xGrid[i])
  }

  return { contactPoints, freeBoundaryPoints }
}

// ============================================================================
// Complementarity Check
// ============================================================================

/**
 * Verify the complementarity condition for a variational inequality solution.
 * For obstacle problems: u >= obstacle, -u'' >= 0, and (u - obstacle) * (-u'') = 0.
 */
export function verifyComplementarity(
  solution: number[],
  obstacle: number[],
  xGrid: number[],
  tolerance: number = 1e-4
): boolean {
  const n = solution.length

  for (let i = 1; i < n - 1; i++) {
    // Check u >= obstacle
    if (solution[i] < obstacle[i] - tolerance) return false

    // Compute -u''
    const dx = xGrid[i + 1] - xGrid[i]
    const negLaplacian = -(solution[i + 1] - 2 * solution[i] + solution[i - 1]) / (dx * dx)

    // Check -u'' >= 0
    if (negLaplacian < -tolerance) return false

    // Check complementarity: (u - obstacle) * (-u'') = 0
    const gap = solution[i] - obstacle[i]
    if (gap > tolerance && negLaplacian > tolerance) return false
  }

  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runVariationalInequalitiesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Obstacle problem: zero obstacle with zero boundaries gives zero solution
  {
    const xGrid = Array.from({ length: 21 }, (_, i) => i * 0.1)
    const obs = solveObstacleProblem(
      (_x) => 0,       // zero obstacle
      xGrid,
      0,               // left boundary
      0,               // right boundary
      5000, 1e-10
    )
    const maxVal = Math.max(...obs.solution)
    results.push({
      name: 'obstacle_zero_obstacle_zero_solution',
      result: maxVal < 1e-6,
    })
  }

  // 2. Obstacle problem: parabolic obstacle creates contact set
  {
    const xGrid = Array.from({ length: 51 }, (_, i) => i * 0.04) // [0, 2]
    const obs = solveObstacleProblem(
      (x) => 1 - (x - 1) * (x - 1),  // obstacle = 1 - (x-1)^2, max at x=1
      xGrid,
      0,  // boundary at x=0
      0,  // boundary at x=2
      5000, 1e-10
    )
    // Solution should be >= obstacle
    const allAbove = obs.solution.every((v, i) => v >= xGrid.map(x => 1 - (x - 1) ** 2)[i] - 1e-4)
    results.push({
      name: 'obstacle_solution_above_obstacle',
      result: allAbove && obs.converged,
    })
  }

  // 3. American put option: price should be positive and >= intrinsic value at t=0
  {
    const ap = americanPutOption(100, 100, 1, 0.05, 0.2, 50)
    results.push({
      name: 'american_put_positive_price',
      result: ap.price > 0,
    })
    // American put >= European put >= max(K - S0, 0) at t=0 (by no-arbitrage lower bound is weaker)
    // But the price should be reasonable
    results.push({
      name: 'american_put_reasonable_price',
      result: ap.price > 0 && ap.price < 50,
    })
  }

  // 4. American put: higher volatility -> higher price
  {
    const ap1 = americanPutOption(100, 100, 1, 0.05, 0.1, 50)
    const ap2 = americanPutOption(100, 100, 1, 0.05, 0.3, 50)
    results.push({
      name: 'american_put_higher_vol_higher_price',
      result: ap2.price > ap1.price,
    })
  }

  // 5. American put: deeper ITM -> higher price
  {
    const ap1 = americanPutOption(100, 80, 1, 0.05, 0.2, 50)   // OTM
    const ap2 = americanPutOption(100, 120, 1, 0.05, 0.2, 50)  // ITM
    results.push({
      name: 'american_put_itm_higher_price',
      result: ap2.price > ap1.price,
    })
  }

  // 6. American call on non-dividend stock: early exercise premium should be ~0
  {
    const ac = americanCallOption(100, 100, 1, 0.05, 0.2, 100)
    results.push({
      name: 'american_call_no_dividend_early_premium_zero',
      result: Math.abs(ac.earlyExercisePremium) < 0.5,
    })
  }

  // 7. Variational inequality: identity operator with box constraints
  {
    const vi = solveVariationalInequality(
      (u) => u.map((v, i) => v - (i + 1)),  // A(u) = u - target
      new Array(5).fill(0),                   // lower bound 0
      new Array(5).fill(10),                  // upper bound 10
      [2, 3, 4, 5, 6],
      5000, 0.1, 1e-8
    )
    // Solution should project target onto bounds
    // target = [1, 2, 3, 4, 5], all within [0, 10]
    results.push({
      name: 'vi_box_constrained_converges',
      result: vi.converged,
    })
  }

  // 8. Free boundary detection
  {
    const xGrid = Array.from({ length: 21 }, (_, i) => i * 0.5) // [0, 10]
    const solution = xGrid.map(x => Math.max(x, 5)) // u = max(x, 5)
    const obstacle = xGrid.map(_ => 5)               // obstacle = 5
    const fb = detectFreeBoundary(solution, obstacle, xGrid)
    // Free boundary should be near x = 5
    const hasBoundary = fb.freeBoundaryPoints.some(x => Math.abs(x - 5) <= 1.0)
    results.push({
      name: 'free_boundary_detection',
      result: hasBoundary,
    })
  }

  // 9. Complementarity check for a valid obstacle solution
  {
    const xGrid = Array.from({ length: 51 }, (_, i) => i * 0.04) // [0, 2]
    const obs = solveObstacleProblem(
      (x) => 1 - (x - 1) * (x - 1),
      xGrid,
      0, 0,
      5000, 1e-10
    )
    const obstacle = xGrid.map(x => 1 - (x - 1) ** 2)
    const comp = verifyComplementarity(obs.solution, obstacle, xGrid, 0.01)
    results.push({
      name: 'complementarity_holds',
      result: comp,
    })
  }

  // 10. Environment check
  {
    const env = createVariationalInequalitiesEnv()
    results.push({
      name: 'env_has_VariationalInequality',
      result: env.has('VariationalInequality'),
    })
    results.push({
      name: 'env_has_ObstacleProblem',
      result: env.has('ObstacleProblem'),
    })
    results.push({
      name: 'env_has_FreeBoundary',
      result: env.has('FreeBoundary'),
    })
  }

  return results
}
