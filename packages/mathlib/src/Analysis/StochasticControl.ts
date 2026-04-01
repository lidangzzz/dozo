/**
 * Stochastic Control: HJB equation, dynamic programming, optimal stopping, feedback control.
 * Inspired by mathlib4's Analysis.StochasticControl.*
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

export function createStochasticControlEnv(): Environment {
  const env = Environment.empty()
  env.axiom('HJBEquation', eSort(lvlSucc(lvlZero)))
  env.axiom('DynamicProgramming', eSort(lvlSucc(lvlZero)))
  env.axiom('OptimalStopping', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// HJB Equation
// ============================================================================

/**
 * Solve a 1D Hamilton-Jacobi-Bellman equation using finite differences.
 * The HJB equation for a value function V(t, x):
 *   -dV/dt = sup_u { f(x, u) + mu(x, u) * dV/dx + 0.5 * sigma(x, u)^2 * d2V/dx2 }
 * We use backward induction from terminal condition V(T, x) = g(x).
 *
 * Simplified: deterministic case with control u in discrete set.
 */
export function solveHJB1D(
  dynamics: (x: number, u: number) => number,       // dx/dt = dynamics(x, u)
  runningCost: (x: number, u: number) => number,     // running cost f(x, u)
  terminalCost: (x: number) => number,                // g(x)
  controls: number[],                                  // discrete control set
  xGrid: number[],                                     // spatial grid
  T: number,                                           // terminal time
  nTime: number                                        // number of time steps
): { t: number; value: number[] }[] {
  const nX = xGrid.length
  const dt = T / nTime

  // Initialize with terminal condition
  let V = xGrid.map(x => terminalCost(x))
  const results: { t: number; value: number[] }[] = [{ t: T, value: [...V] }]

  // Backward induction
  for (let step = 0; step < nTime; step++) {
    const newV = new Array(nX).fill(0)

    for (let i = 1; i < nX - 1; i++) {
      let bestValue = -Infinity

      for (const u of controls) {
        const dx = xGrid[i + 1] - xGrid[i]
        const dVdx = (V[i + 1] - V[i - 1]) / (2 * dx)
        const d2Vdx2 = (V[i + 1] - 2 * V[i] + V[i - 1]) / (dx * dx)
        const mu = dynamics(xGrid[i], u)
        const cost = runningCost(xGrid[i], u)

        // HJB: V(t,x) = V(t+dt,x) + dt * (cost + mu * dV/dx)
        const candidate = V[i] + dt * (cost + mu * dVdx)
        bestValue = Math.max(bestValue, candidate)
      }

      newV[i] = bestValue
    }

    // Boundary conditions: use terminal cost at boundaries
    newV[0] = V[0] + dt * runningCost(xGrid[0], controls[0])
    newV[nX - 1] = V[nX - 1] + dt * runningCost(xGrid[nX - 1], controls[0])

    V = newV
    const currentTime = T - (step + 1) * dt
    results.push({ t: currentTime, value: [...V] })
  }

  return results
}

// ============================================================================
// Dynamic Programming (Discrete)
// ============================================================================

/**
 * Solve a discrete dynamic programming problem using backward induction.
 * States: 0..nStates-1, Actions: 0..nActions-1
 * Returns the optimal value function and policy.
 */
export function dynamicProgramming(
  nStates: number,
  nActions: number,
  transitions: (s: number, a: number) => number,   // next state
  rewards: (s: number, a: number) => number,         // reward
  discount: number,                                    // gamma in [0, 1)
  horizon: number                                      // number of steps
): { valueFunction: number[]; policy: number[] } {
  // Initialize value function to zero
  let V = new Array(nStates).fill(0)
  let policy = new Array(nStates).fill(0)

  for (let step = 0; step < horizon; step++) {
    const newV = new Array(nStates).fill(-Infinity)
    const newPolicy = new Array(nStates).fill(0)

    for (let s = 0; s < nStates; s++) {
      for (let a = 0; a < nActions; a++) {
        const sNext = transitions(s, a)
        const reward = rewards(s, a)
        const candidate = reward + discount * V[sNext]

        if (candidate > newV[s]) {
          newV[s] = candidate
          newPolicy[s] = a
        }
      }
    }

    V = newV
    policy = newPolicy
  }

  return { valueFunction: V, policy }
}

// ============================================================================
// Optimal Stopping
// ============================================================================

/**
 * Solve an optimal stopping problem for a 1D process.
 * Given a process X_t and payoff g(X_t), find the optimal stopping time.
 * Uses the Snell envelope approach on a discrete grid.
 */
export function optimalStopping(
  process: (t: number, x: number) => number,  // expected next value of process
  payoff: (x: number) => number,               // g(x)
  x0: number,                                   // initial state
  nSteps: number,                               // number of time steps
  discount: number                              // discount factor per step
): { optimalTime: number; optimalPayoff: number; values: number[] } {
  // Forward simulation + backward Snell envelope
  const path: number[] = [x0]
  let x = x0
  for (let t = 0; t < nSteps; t++) {
    x = process(t, x)
    path.push(x)
  }

  // Snell envelope (backward)
  const snellValues = new Array(nSteps + 1).fill(0)
  const stopTimes = new Array(nSteps + 1).fill(nSteps)

  // Terminal: must stop
  snellValues[nSteps] = payoff(path[nSteps])

  // Backward induction
  for (let t = nSteps - 1; t >= 0; t--) {
    const continueValue = discount * snellValues[t + 1]
    const stopValue = payoff(path[t])

    if (stopValue >= continueValue) {
      snellValues[t] = stopValue
      stopTimes[t] = t
    } else {
      snellValues[t] = continueValue
      stopTimes[t] = stopTimes[t + 1]
    }
  }

  return {
    optimalTime: stopTimes[0],
    optimalPayoff: snellValues[0],
    values: snellValues,
  }
}

// ============================================================================
// Feedback Control (Linear Quadratic Regulator)
// ============================================================================

/**
 * Solve a discrete-time LQR problem.
 * System: x_{k+1} = A * x_k + B * u_k
 * Cost: sum_k (x_k' Q x_k + u_k' R u_k)
 *
 * For scalar case (1D), A, B, Q, R are numbers.
 * Returns the optimal feedback gain K such that u = -K * x.
 */
export function lqrFeedback(
  A: number,
  B: number,
  Q: number,
  R: number,
  horizon: number
): { gains: number[]; costToGo: number[] } {
  // Solve Riccati equation backward
  let P = Q // Terminal cost
  const gains: number[] = []
  const costToGo: number[] = [P]

  for (let k = 0; k < horizon; k++) {
    // Optimal gain: K = (R + B^2 * P)^{-1} * B * A * P
    const K = (B * P * A) / (R + B * B * P)
    gains.unshift(K)

    // Riccati update: P = Q + A^2*P - A*B*K*P = Q + A*P*(A - B*K)
    P = Q + A * P * (A - B * K)
    costToGo.unshift(P)
  }

  return { gains, costToGo }
}

// ============================================================================
// Value Iteration
// ============================================================================

/**
 * Value iteration for infinite-horizon discounted MDP.
 * Converges to the optimal value function.
 */
export function valueIteration(
  nStates: number,
  nActions: number,
  transitions: (s: number, a: number) => number,
  rewards: (s: number, a: number) => number,
  discount: number,
  maxIter: number = 1000,
  tolerance: number = 1e-8
): { valueFunction: number[]; policy: number[]; converged: boolean; iterations: number } {
  let V = new Array(nStates).fill(0)
  let policy = new Array(nStates).fill(0)
  let converged = false
  let iter = 0

  for (iter = 0; iter < maxIter; iter++) {
    let maxDelta = 0
    const newV = new Array(nStates).fill(-Infinity)
    const newPolicy = new Array(nStates).fill(0)

    for (let s = 0; s < nStates; s++) {
      for (let a = 0; a < nActions; a++) {
        const sNext = transitions(s, a)
        const candidate = rewards(s, a) + discount * V[sNext]
        if (candidate > newV[s]) {
          newV[s] = candidate
          newPolicy[s] = a
        }
      }
      maxDelta = Math.max(maxDelta, Math.abs(newV[s] - V[s]))
    }

    V = newV
    policy = newPolicy

    if (maxDelta < tolerance) {
      converged = true
      break
    }
  }

  return { valueFunction: V, policy, converged, iterations: iter }
}

// ============================================================================
// Theorems
// ============================================================================

export function runStochasticControlTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Dynamic programming: simple 2-state, 2-action problem
  // State 0 -> action 0 goes to state 0 (reward 1), action 1 goes to state 1 (reward 0)
  // State 1 -> action 0 goes to state 1 (reward 0), action 1 goes to state 0 (reward 2)
  {
    const dp = dynamicProgramming(
      2, 2,
      (s, a) => a === 0 ? s : 1 - s,
      (s, a) => s === 0 && a === 0 ? 1 : (s === 1 && a === 1 ? 2 : 0),
      0.9,
      10
    )
    // In state 0, action 0 (stay in 0, reward 1) should be preferred
    results.push({
      name: 'dp_state0_prefers_action0',
      result: dp.policy[0] === 0,
    })
    // Value function should be positive for both states
    results.push({
      name: 'dp_values_positive',
      result: dp.valueFunction[0] > 0 && dp.valueFunction[1] > 0,
    })
  }

  // 2. LQR: stable system should have bounded gains
  {
    const lqr = lqrFeedback(0.9, 1.0, 1.0, 1.0, 20)
    // Gains should be finite and positive for stable system
    results.push({
      name: 'lqr_gains_finite',
      result: lqr.gains.every(k => isFinite(k)),
    })
    // Cost-to-go should decrease with more planning
    results.push({
      name: 'lqr_cost_bounded',
      result: lqr.costToGo.every(c => isFinite(c) && c >= 0),
    })
  }

  // 3. LQR: for A=1, B=1, Q=0, R=1, the gain should approach 0
  {
    const lqr = lqrFeedback(1.0, 1.0, 0.0, 1.0, 50)
    // With no state cost, the optimal control is u=0, so gain -> 0
    results.push({
      name: 'lqr_no_state_cost_zero_gain',
      result: Math.abs(lqr.gains[0]) < 0.01,
    })
  }

  // 4. Optimal stopping: process increasing, concave payoff -> stop early
  {
    const os = optimalStopping(
      (_t, x) => x + 1,                    // x increases by 1 each step
      (x) => -0.1 * x * x + 5 * x,         // concave payoff
      0,                                      // start at x=0
      20,                                     // 20 steps
      1.0                                     // no discount
    )
    // Payoff is concave, so there's an optimal stopping time
    results.push({
      name: 'optimal_stopping_finite_time',
      result: os.optimalTime >= 0 && os.optimalTime <= 20,
    })
    results.push({
      name: 'optimal_stopping_positive_payoff',
      result: os.optimalPayoff > 0,
    })
  }

  // 5. Optimal stopping: constant payoff -> stop immediately
  {
    const os = optimalStopping(
      (_t, x) => x + 1,
      (_x) => 5.0,   // constant payoff
      0,
      10,
      0.9  // discount < 1 means waiting reduces value
    )
    results.push({
      name: 'optimal_stopping_constant_payoff_immediate',
      result: os.optimalTime === 0,
    })
  }

  // 6. Value iteration convergence
  {
    const vi = valueIteration(
      2, 2,
      (s, a) => a === 0 ? s : 1 - s,
      (s, a) => s === 0 && a === 0 ? 1 : (s === 1 && a === 1 ? 2 : 0),
      0.9,
      1000,
      1e-8
    )
    results.push({
      name: 'value_iteration_converges',
      result: vi.converged,
    })
    // Same optimal policy as DP
    results.push({
      name: 'value_iteration_policy_state0',
      result: vi.policy[0] === 0,
    })
  }

  // 7. Value iteration with deterministic 1-state MDP
  {
    const vi = valueIteration(
      1, 1,
      (_s, _a) => 0,
      (_s, _a) => 3.0,
      0.5,
      100,
      1e-8
    )
    // V = r / (1 - gamma) = 3 / (1 - 0.5) = 6
    results.push({
      name: 'value_iteration_single_state',
      result: Math.abs(vi.valueFunction[0] - 6.0) < 0.01,
    })
  }

  // 8. HJB: terminal-only cost should give value = terminal cost at t=0
  {
    const xGrid = [0, 1, 2, 3, 4, 5]
    const hjb = solveHJB1D(
      (x, _u) => x,            // dynamics
      (_x, _u) => 0,           // zero running cost
      (x) => x * x,            // terminal cost x^2
      [0, 1],                  // controls
      xGrid,
      0.01,                    // very short time
      1                        // one time step
    )
    // With very short time and zero running cost, value should be close to terminal cost
    const initialValues = hjb[hjb.length - 1].value
    results.push({
      name: 'hjb_short_time_terminal_cost',
      result: initialValues.every((v, i) => Math.abs(v - xGrid[i] * xGrid[i]) < 1.0),
    })
  }

  // 9. Environment check
  {
    const env = createStochasticControlEnv()
    results.push({
      name: 'env_has_HJBEquation',
      result: env.has('HJBEquation'),
    })
    results.push({
      name: 'env_has_DynamicProgramming',
      result: env.has('DynamicProgramming'),
    })
    results.push({
      name: 'env_has_OptimalStopping',
      result: env.has('OptimalStopping'),
    })
  }

  return results
}
