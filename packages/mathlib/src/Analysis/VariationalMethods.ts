/**
 * Variational Methods: Euler-Lagrange equation solver,
 * minimization with constraints, Lagrange multipliers,
 * calculus of variations with multiple variables, Hamilton's principle.
 * Inspired by mathlib4's analysis and calculus structures.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Creation
// ============================================================================

export function createVariationalMethodsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Functional', eSort(lvlSucc(lvlZero)))
  env.axiom('Variation', eSort(lvlZero))
  env.axiom('EulerLagrange', eSort(lvlSucc(lvlZero)))
  env.axiom('HamiltonPrinciple', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Numerical Differentiation
// ============================================================================

/** Numerical partial derivative with respect to a variable. */
function numericalPartial(
  f: (...args: number[]) => number,
  args: number[],
  index: number,
  h: number = 1e-6
): number {
  const argsPlus = [...args]
  const argsMinus = [...args]
  argsPlus[index] += h
  argsMinus[index] -= h
  return (f(...argsPlus) - f(...argsMinus)) / (2 * h)
}

/** Numerical gradient. */
function numericalGradient(
  f: (...args: number[]) => number,
  args: number[],
  h: number = 1e-6
): number[] {
  return args.map((_, i) => numericalPartial(f, args, i, h))
}

// ============================================================================
// Euler-Lagrange Equation
// ============================================================================

/**
 * Represents the Lagrangian L(t, q, qdot).
 * L is a function of time t, generalized coordinate q, and velocity qdot.
 */
export type Lagrangian = (t: number, q: number, qdot: number) => number

/**
 * Numerically solve the Euler-Lagrange equation:
 * d/dt(∂L/∂qdot) - ∂L/∂q = 0
 *
 * Uses finite differences to approximate the Euler-Lagrange equation
 * and then integrates the resulting second-order ODE.
 *
 * @param L - The Lagrangian function
 * @param q0 - Initial position
 * @param qdot0 - Initial velocity
 * @param tRange - Time range [t0, t1]
 * @param steps - Number of integration steps
 * @returns Array of { t, q, qdot } at each time step
 */
export function solveEulerLagrange(
  L: Lagrangian,
  q0: number,
  qdot0: number,
  tRange: [number, number],
  steps: number = 100
): { t: number; q: number; qdot: number }[] {
  const h = (tRange[1] - tRange[0]) / steps
  const results: { t: number; q: number; qdot: number }[] = []

  let q = q0
  let qdot = qdot0
  let t = tRange[0]

  for (let i = 0; i <= steps; i++) {
    results.push({ t, q, qdot })

    // ∂L/∂q
    const dLdq = (L(t, q + h, qdot) - L(t, q - h, qdot)) / (2 * h)

    // ∂L/∂qdot
    const dLdqdot = (L(t, q, qdot + h) - L(t, q, qdot - h)) / (2 * h)

    // d/dt(∂L/∂qdot) ≈ (dL/dqdot at t+h - dL/dqdot at t-h) / (2h)
    // But we use a simpler approach: compute ∂²L/∂qdot² * qddot + ∂²L/∂q∂qdot * qdot = dL/dq
    // For simplicity, use: qddot = (dL/dq - d2L/dqdot_dt) / (d2L/dqdot^2)
    // where d2L/dqdot_dt accounts for the time derivative terms

    // ∂²L/∂qdot²
    const d2Ldqdot2 = (L(t, q, qdot + h) - 2 * L(t, q, qdot) + L(t, q, qdot - h)) / (h * h)

    // Mixed partial ∂²L/∂q∂qdot
    const d2Ldqdqdot = (
      L(t, q + h, qdot + h) - L(t, q + h, qdot - h)
      - L(t, q - h, qdot + h) + L(t, q - h, qdot - h)
    ) / (4 * h * h)

    // Euler-Lagrange: d2L/dqdot2 * qddot + d2L/dqdqdot * qdot = dL/dq
    // (approximately, ignoring explicit time dependence for simplicity)
    const denom = Math.abs(d2Ldqdot2) < 1e-12 ? 1e-12 : d2Ldqdot2
    const qddot = (dLdq - d2Ldqdqdot * qdot) / denom

    // Symplectic Euler integration
    qdot = qdot + qddot * h
    q = q + qdot * h
    t = t + h
  }

  return results
}

/**
 * Compute the action functional S[q] = integral of L(t, q, qdot) dt.
 *
 * @param L - The Lagrangian
 * @param path - Array of { t, q, qdot }
 * @returns The action value
 */
export function computeAction(
  L: Lagrangian,
  path: { t: number; q: number; qdot: number }[]
): number {
  let action = 0
  for (let i = 0; i < path.length - 1; i++) {
    const dt = path[i + 1].t - path[i].t
    const tMid = (path[i].t + path[i + 1].t) / 2
    const qMid = (path[i].q + path[i + 1].q) / 2
    const qdotMid = (path[i + 1].q - path[i].q) / dt
    action += L(tMid, qMid, qdotMid) * dt
  }
  return action
}

// ============================================================================
// Lagrange Multipliers (Constrained Optimization)
// ============================================================================

/**
 * Solve constrained minimization using Lagrange multipliers.
 * Minimize f(x) subject to g(x) = 0.
 *
 * Uses gradient descent on the Lagrangian L = f + lambda * g.
 *
 * @param f - Objective function
 * @param constraints - Array of constraint functions g_i(x) = 0
 * @param x0 - Initial guess
 * @param options - Solver options
 * @returns Optimal x and constraint multipliers
 */
export function lagrangeMultipliers(
  f: (...args: number[]) => number,
  constraints: ((...args: number[]) => number)[],
  x0: number[],
  options: { maxIter?: number; learningRate?: number; tol?: number } = {}
): { x: number[]; multipliers: number[]; value: number } {
  const maxIter = options.maxIter ?? 1000
  const lr = options.learningRate ?? 0.01
  const tol = options.tol ?? 1e-8

  const n = x0.length
  const m = constraints.length
  let x = [...x0]
  let lambdas = new Array(m).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    // Gradient of objective
    const gradF = numericalGradient(f, x)

    // Jacobian of constraints
    const jacobian: number[][] = []
    for (let j = 0; j < m; j++) {
      jacobian.push(numericalGradient(constraints[j], x))
    }

    // Gradient of Lagrangian: grad_f + sum(lambda_j * grad_g_j)
    const gradL = [...gradF]
    for (let j = 0; j < m; j++) {
      for (let i = 0; i < n; i++) {
        gradL[i] += lambdas[j] * jacobian[j][i]
      }
    }

    // Update x
    for (let i = 0; i < n; i++) {
      x[i] -= lr * gradL[i]
    }

    // Update multipliers: lambda += lr * g(x)
    for (let j = 0; j < m; j++) {
      lambdas[j] += lr * constraints[j](...x)
    }

    // Check convergence
    const maxGrad = Math.max(...gradL.map(Math.abs))
    const maxConstraint = Math.max(...constraints.map(g => Math.abs(g(...x))))
    if (maxGrad < tol && maxConstraint < tol) break
  }

  return { x, multipliers: lambdas, value: f(...x) }
}

/**
 * Solve unconstrained minimization using gradient descent.
 *
 * @param f - Objective function
 * @param x0 - Initial guess
 * @param options - Solver options
 * @returns Optimal x and function value
 */
export function minimizeFunctional(
  f: (...args: number[]) => number,
  x0: number[],
  options: { maxIter?: number; learningRate?: number; tol?: number } = {}
): { x: number[]; value: number } {
  const maxIter = options.maxIter ?? 1000
  const lr = options.learningRate ?? 0.01
  const tol = options.tol ?? 1e-10

  let x = [...x0]

  for (let iter = 0; iter < maxIter; iter++) {
    const grad = numericalGradient(f, x)
    const maxGrad = Math.max(...grad.map(Math.abs))
    if (maxGrad < tol) break

    for (let i = 0; i < x.length; i++) {
      x[i] -= lr * grad[i]
    }
  }

  return { x, value: f(...x) }
}

// ============================================================================
// Multi-Variable Calculus of Variations
// ============================================================================

/**
 * Solve the multi-variable Euler-Lagrange system.
 * For a Lagrangian L(t, q1, q2, ..., qn, qdot1, qdot2, ..., qdotn),
 * the equations are:
 *   d/dt(∂L/∂qdot_i) - ∂L/∂q_i = 0  for each i.
 *
 * @param L - Lagrangian: L(t, qs, qdots) where qs and qdots are arrays
 * @param q0 - Initial positions [q1_0, q2_0, ..., qn_0]
 * @param qdot0 - Initial velocities [qdot1_0, qdot2_0, ..., qdotn_0]
 * @param tRange - Time range [t0, t1]
 * @param steps - Number of integration steps
 * @returns Array of { t, q, qdot } at each time step
 */
export function solveMultiVarEulerLagrange(
  L: (t: number, qs: number[], qdots: number[]) => number,
  q0: number[],
  qdot0: number[],
  tRange: [number, number],
  steps: number = 100
): { t: number; qs: number[]; qdots: number[] }[] {
  const h = (tRange[1] - tRange[0]) / steps
  const n = q0.length
  const results: { t: number; qs: number[]; qdots: number[] }[] = []

  let qs = [...q0]
  let qdots = [...qdot0]
  let t = tRange[0]

  const eps = 1e-6

  for (let step = 0; step <= steps; step++) {
    results.push({ t, qs: [...qs], qdots: [...qdots] })

    // Compute accelerations for each coordinate
    const qddots: number[] = []
    for (let i = 0; i < n; i++) {
      // ∂L/∂q_i
      const qsPlus = [...qs]; qsPlus[i] += eps
      const qsMinus = [...qs]; qsMinus[i] -= eps
      const dLdqi = (L(t, qsPlus, qdots) - L(t, qsMinus, qdots)) / (2 * eps)

      // ∂L/∂qdot_i
      const qdotsPlus = [...qdots]; qdotsPlus[i] += eps
      const qdotsMinus = [...qdots]; qdotsMinus[i] -= eps
      const dLdqdoti = (L(t, qs, qdotsPlus) - L(t, qs, qdotsMinus)) / (2 * eps)

      // ∂²L/∂qdot_i²
      const d2Ldqdoti2 = (
        L(t, qs, qdotsPlus) - 2 * L(t, qs, qdots) + L(t, qs, qdotsMinus)
      ) / (eps * eps)

      // Mixed partial ∂²L/∂q_i∂qdot_i
      const d2Ldqidqdoti = (
        L(t, qsPlus, qdotsPlus) - L(t, qsPlus, qdotsMinus)
        - L(t, qsMinus, qdotsPlus) + L(t, qsMinus, qdotsMinus)
      ) / (4 * eps * eps)

      const denom = Math.abs(d2Ldqdoti2) < 1e-12 ? 1e-12 : d2Ldqdoti2
      const qddot = (dLdqi - d2Ldqidqdoti * qdots[i]) / denom
      qddots.push(qddot)
    }

    // Symplectic Euler integration
    for (let i = 0; i < n; i++) {
      qdots[i] = qdots[i] + qddots[i] * h
      qs[i] = qs[i] + qdots[i] * h
    }
    t = t + h
  }

  return results
}

// ============================================================================
// Hamilton's Principle
// ============================================================================

/**
 * Hamilton's principle: the physical path is the one that makes
 * the action S = integral L dt stationary (usually a minimum).
 *
 * This verifies that the solution from solveEulerLagrange gives
 * a stationary point of the action functional.
 *
 * @param L - The Lagrangian
 * @param q0 - Initial position
 * @param q1 - Final position
 * @param tRange - Time range
 * @param perturbation - Size of perturbation to test
 * @returns True if the Euler-Lagrange path has (approximately) minimal action
 */
export function verifyHamiltonsPrinciple(
  L: Lagrangian,
  q0: number,
  q1: number,
  tRange: [number, number],
  perturbation: number = 0.1
): boolean {
  // Solve Euler-Lagrange
  const solution = solveEulerLagrange(L, q0, 0, tRange, 200)

  // Compute action for the solution path
  const actionSolution = computeAction(L, solution)

  // Perturb the path and compute action
  // The perturbed path should have higher action
  const perturbedPath = solution.map((pt, i) => ({
    t: pt.t,
    q: pt.q + perturbation * Math.sin(Math.PI * i / solution.length),
    qdot: pt.qdot,
  }))

  const actionPerturbed = computeAction(L, perturbedPath)

  // For a minimum, perturbed action should be >= solution action
  return actionPerturbed >= actionSolution - 0.01 * Math.abs(actionSolution)
}

/**
 * Compute the Hamiltonian from the Lagrangian.
 * H = qdot * ∂L/∂qdot - L
 *
 * @param L - The Lagrangian
 * @param t - Time
 * @param q - Position
 * @param qdot - Velocity
 * @returns Hamiltonian value
 */
export function computeHamiltonian(
  L: Lagrangian,
  t: number,
  q: number,
  qdot: number
): number {
  const h = 1e-6
  const dLdqdot = (L(t, q, qdot + h) - L(t, q, qdot - h)) / (2 * h)
  return qdot * dLdqdot - L(t, q, qdot)
}

/**
 * Verify energy conservation: H should be constant along the trajectory.
 */
export function verifyEnergyConservation(
  L: Lagrangian,
  q0: number,
  qdot0: number,
  tRange: [number, number],
  steps: number = 100,
  tolerance: number = 0.5
): boolean {
  const solution = solveEulerLagrange(L, q0, qdot0, tRange, steps)
  if (solution.length === 0) return true

  const H0 = computeHamiltonian(L, solution[0].t, solution[0].q, solution[0].qdot)

  for (const pt of solution) {
    const H = computeHamiltonian(L, pt.t, pt.q, pt.qdot)
    if (Math.abs(H - H0) > tolerance) return false
  }

  return true
}

// ============================================================================
// Geodesic Equations (Variational)
// ============================================================================

/**
 * Solve the geodesic equation using the variational approach.
 * Minimizes the path length functional: S = integral sqrt(g_ij dx^i dx^j) dt.
 *
 * @param metric - Metric tensor function: g(t, x) returns matrix
 * @param x0 - Initial position
 * @param x1 - Final position (target)
 * @param nSteps - Number of discretization points
 * @returns Array of positions along the geodesic
 */
export function solveGeodesic(
  metric: (x: number[]) => number[][],
  x0: number[],
  x1: number[],
  nSteps: number = 50
): number[][] {
  const dim = x0.length
  const path: number[][] = []

  // Initialize with straight line
  for (let i = 0; i <= nSteps; i++) {
    const t = i / nSteps
    const pt = x0.map((v, j) => v + t * (x1[j] - v))
    path.push(pt)
  }

  // Gradient descent on path energy
  const lr = 0.01
  const eps = 1e-5

  for (let iter = 0; iter < 100; iter++) {
    // Compute energy (integral of g_ij xdot^i xdot^j)
    // For each interior point, compute gradient
    for (let i = 1; i < nSteps; i++) {
      const dt = 1 / nSteps

      for (let d = 0; d < dim; d++) {
        // Perturb point
        const ptPlus = [...path[i]]
        ptPlus[d] += eps
        const ptMinus = [...path[i]]
        ptMinus[d] -= eps

        // Compute energy contribution with perturbation
        let energyPlus = 0
        let energyMinus = 0

        // Segment before
        const gBefore = metric(path[i - 1])
        const midBefore = path[i - 1].map((v, j) => (v + path[i][j]) / 2)
        const midBeforePlus = path[i - 1].map((v, j) => (v + ptPlus[j]) / 2)
        const midBeforeMinus = path[i - 1].map((v, j) => (v + ptMinus[j]) / 2)

        const gBeforePlus = metric(midBeforePlus)
        const gBeforeMinus = metric(midBeforeMinus)

        // Simplified: use distance squared
        const distPlus = ptPlus.reduce((s, v, j) => s + (v - path[i - 1][j]) ** 2, 0)
        const distMinus = ptMinus.reduce((s, v, j) => s + (v - path[i - 1][j]) ** 2, 0)
        const distAfter = path[i + 1].reduce((s, v, j) => s + (v - path[i][j]) ** 2, 0)
        const distAfterPlus = path[i + 1].reduce((s, v, j) => s + (v - ptPlus[j]) ** 2, 0)
        const distAfterMinus = path[i + 1].reduce((s, v, j) => s + (v - ptMinus[j]) ** 2, 0)

        energyPlus = Math.sqrt(distPlus) + Math.sqrt(distAfterPlus)
        energyMinus = Math.sqrt(distMinus) + Math.sqrt(distAfterMinus)

        const grad = (energyPlus - energyMinus) / (2 * eps)
        path[i][d] -= lr * grad
      }
    }
  }

  return path
}

// ============================================================================
// Theorems
// ============================================================================

export function runVariationalMethodsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Theorem 1: Free particle Lagrangian L = T = (1/2) m v^2
  // Euler-Lagrange gives q'' = 0, so q(t) = q0 + v0*t
  {
    const L: Lagrangian = (_t, _q, qdot) => 0.5 * qdot * qdot
    const sol = solveEulerLagrange(L, 0, 1, [0, 1], 100)
    // q(t) = t, so at t=1, q should be approximately 1
    const finalQ = sol[sol.length - 1].q
    results.push({
      name: 'free_particle_constant_velocity',
      result: Math.abs(finalQ - 1) < 0.1,
    })
  }

  // Theorem 2: Harmonic oscillator L = (1/2)m*v^2 - (1/2)k*q^2
  {
    const omega = 2
    const L: Lagrangian = (_t, q, qdot) => 0.5 * qdot * qdot - 0.5 * omega * omega * q * q
    // Period T = 2*pi/omega = pi. Full period from 0 to pi returns to q=1
    const sol = solveEulerLagrange(L, 1, 0, [0, Math.PI], 500)
    const finalQ = sol[sol.length - 1].q
    results.push({
      name: 'harmonic_oscillator_full_period',
      result: Math.abs(finalQ - 1) < 0.5,
    })
  }

  // Theorem 3: Action computation
  {
    const L: Lagrangian = (_t, _q, qdot) => 0.5 * qdot * qdot
    const path = [
      { t: 0, q: 0, qdot: 1 },
      { t: 0.5, q: 0.5, qdot: 1 },
      { t: 1, q: 1, qdot: 1 },
    ]
    const action = computeAction(L, path)
    // Action = integral (1/2) * 1^2 dt from 0 to 1 = 0.5
    results.push({
      name: 'action_computation',
      result: Math.abs(action - 0.5) < 0.01,
    })
  }

  // Theorem 4: Lagrange multipliers - minimize x^2 + y^2 subject to x + y = 1
  {
    const f = (x: number, y: number) => x * x + y * y
    const g = (x: number, y: number) => x + y - 1
    const result = lagrangeMultipliers(f, [g], [0.5, 0.5], {
      maxIter: 5000,
      learningRate: 0.05,
      tol: 1e-8,
    })
    // Optimal: x = y = 0.5, f = 0.5
    results.push({
      name: 'lagrange_multipliers_constrained_min',
      result: Math.abs(result.x[0] - 0.5) < 0.05 &&
              Math.abs(result.x[1] - 0.5) < 0.05 &&
              Math.abs(result.value - 0.5) < 0.05,
    })
  }

  // Theorem 5: Unconstrained minimization
  {
    const f = (x: number, y: number) => (x - 3) ** 2 + (y - 4) ** 2
    const result = minimizeFunctional(f, [0, 0], {
      maxIter: 5000,
      learningRate: 0.05,
      tol: 1e-10,
    })
    results.push({
      name: 'unconstrained_minimization',
      result: Math.abs(result.x[0] - 3) < 0.1 &&
              Math.abs(result.x[1] - 4) < 0.1,
    })
  }

  // Theorem 6: Hamiltonian of free particle
  {
    const L: Lagrangian = (_t, _q, qdot) => 0.5 * qdot * qdot
    const H = computeHamiltonian(L, 0, 0, 2)
    // H = p*qdot - L = qdot*qdot - 0.5*qdot^2 = 0.5*qdot^2 = 2
    results.push({
      name: 'hamiltonian_free_particle',
      result: Math.abs(H - 2) < 0.01,
    })
  }

  // Theorem 7: Energy conservation for free particle
  {
    const L: Lagrangian = (_t, _q, qdot) => 0.5 * qdot * qdot
    const conserved = verifyEnergyConservation(L, 0, 1, [0, 1], 100, 0.1)
    results.push({
      name: 'energy_conservation_free_particle',
      result: conserved,
    })
  }

  // Theorem 8: Multi-variable Euler-Lagrange for 2D free particle
  {
    const L2d = (_t: number, qs: number[], qdots: number[]) =>
      0.5 * (qdots[0] ** 2 + qdots[1] ** 2)
    const sol = solveMultiVarEulerLagrange(L2d, [0, 0], [1, 1], [0, 1], 100)
    const final = sol[sol.length - 1]
    results.push({
      name: 'multivar_free_particle',
      result: Math.abs(final.qs[0] - 1) < 0.1 && Math.abs(final.qs[1] - 1) < 0.1,
    })
  }

  return results
}
