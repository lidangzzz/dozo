/**
 * Advanced PDE: Numerical PDE methods, finite differences, heat equation,
 * wave equation, Laplace equation, advection equation, stability analysis
 * Inspired by mathlib4's Analysis.PDE.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createPDEAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PDE', eSort(lvlSucc(lvlZero)))
  env.axiom('FiniteDifference', eSort(lvlSucc(lvlZero)))
  env.axiom('Stability', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Heat Equation 1D: u_t = alpha * u_xx
// Explicit Euler (forward in time, central in space):
// u^{n+1}_i = u^n_i + r * (u^n_{i+1} - 2*u^n_i + u^n_{i-1})
// where r = dt / dx^2
// ---------------------------------------------------------------------------

export function heatEquation1D(
  initial: number[],
  dx: number,
  dt: number,
  steps: number
): number[] {
  const n = initial.length
  const r = dt / (dx * dx)

  // Deep copy
  let u = [...initial]

  for (let step = 0; step < steps; step++) {
    const uNew = new Array(n).fill(0)
    // Boundary conditions: fixed at 0 (Dirichlet)
    uNew[0] = u[0]
    uNew[n - 1] = u[n - 1]

    for (let i = 1; i < n - 1; i++) {
      uNew[i] = u[i] + r * (u[i + 1] - 2 * u[i] + u[i - 1])
    }
    u = uNew
  }

  return u
}

// ---------------------------------------------------------------------------
// Wave Equation 1D: u_tt = c^2 * u_xx
// Finite difference (central in time and space):
// u^{n+1}_i = 2*u^n_i - u^{n-1}_i + C^2 * (u^n_{i+1} - 2*u^n_i + u^n_{i-1})
// where C = c * dt / dx (Courant number)
// ---------------------------------------------------------------------------

export function waveEquation1D(
  initial: number[],
  velocity: number[],
  dx: number,
  dt: number,
  steps: number
): number[] {
  const n = initial.length
  // Courant number squared (assume wave speed c = 1)
  const c2 = dt * dt / (dx * dx)

  // Previous time step: use initial displacement and velocity
  // u^{-1}_i = u^0_i - dt * velocity_i
  let uPrev = initial.map((u, i) => u - dt * velocity[i])
  let uCurr = [...initial]

  for (let step = 0; step < steps; step++) {
    const uNext = new Array(n).fill(0)
    // Boundary conditions: fixed at initial boundary values (Dirichlet)
    uNext[0] = initial[0]
    uNext[n - 1] = initial[n - 1]

    for (let i = 1; i < n - 1; i++) {
      uNext[i] = 2 * uCurr[i] - uPrev[i] + c2 * (uCurr[i + 1] - 2 * uCurr[i] + uCurr[i - 1])
    }

    uPrev = uCurr
    uCurr = uNext
  }

  return uCurr
}

// ---------------------------------------------------------------------------
// Laplace Equation 2D: u_xx + u_yy = 0
// Jacobi iteration:
// u^{n+1}_{i,j} = (u^n_{i+1,j} + u^n_{i-1,j} + u^n_{i,j+1} + u^n_{i,j-1}) / 4
// ---------------------------------------------------------------------------

export function laplaceEquation2D(
  boundary: number[][],
  iterations: number
): number[][] {
  const rows = boundary.length
  const cols = boundary[0].length

  // Initialize with boundary values
  let u = boundary.map(row => [...row])

  for (let iter = 0; iter < iterations; iter++) {
    const uNew = u.map(row => [...row])

    for (let i = 1; i < rows - 1; i++) {
      for (let j = 1; j < cols - 1; j++) {
        uNew[i][j] = (u[i + 1][j] + u[i - 1][j] + u[i][j + 1] + u[i][j - 1]) / 4
      }
    }

    u = uNew
  }

  return u
}

// ---------------------------------------------------------------------------
// Advection Equation 1D: u_t + a * u_x = 0
// Upwind scheme:
// u^{n+1}_i = u^n_i - C * (u^n_i - u^n_{i-1})  for a > 0
// where C = a * dt / dx (Courant number)
// ---------------------------------------------------------------------------

export function advectionEquation1D(
  initial: number[],
  velocity: number,
  dx: number,
  dt: number,
  steps: number
): number[] {
  const n = initial.length
  const C = velocity * dt / dx // Courant number

  let u = [...initial]

  for (let step = 0; step < steps; step++) {
    const uNew = new Array(n).fill(0)

    if (velocity >= 0) {
      // Upwind: use left neighbor
      uNew[0] = u[0] // boundary: keep fixed
      for (let i = 1; i < n; i++) {
        uNew[i] = u[i] - C * (u[i] - u[i - 1])
      }
    } else {
      // Upwind: use right neighbor
      uNew[n - 1] = u[n - 1] // boundary: keep fixed
      for (let i = 0; i < n - 1; i++) {
        uNew[i] = u[i] - C * (u[i + 1] - u[i])
      }
    }

    u = uNew
  }

  return u
}

// ---------------------------------------------------------------------------
// Stability check (CFL condition for diffusion):
// For the heat equation: r = dt * alpha / dx^2 <= 0.5
// Returns true if the scheme is stable
// ---------------------------------------------------------------------------

export function stabilityCheck(
  dx: number,
  dt: number,
  diffusionCoeff: number
): boolean {
  const r = dt * diffusionCoeff / (dx * dx)
  return r <= 0.5
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runPDEAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Heat equation: constant initial condition stays constant
  const heatConst = heatEquation1D([1, 1, 1, 1, 1], 0.1, 0.001, 10)
  results.push({
    name: 'heat_constant_preserved',
    result: heatConst.every(u => Math.abs(u - 1) < 1e-10),
  })

  // 2. Heat equation: diffusion smooths out a bump
  const heatBump = heatEquation1D([0, 0, 1, 0, 0], 0.1, 0.001, 100)
  const maxBump = Math.max(...heatBump)
  results.push({
    name: 'heat_diffusion_smooths',
    result: maxBump < 1, // peak has decreased
  })

  // 3. Heat equation: total heat decreases (or stays same) with Dirichlet boundaries
  const heatInit = [0, 0.5, 1, 0.5, 0]
  const heatFinal = heatEquation1D(heatInit, 0.1, 0.001, 100)
  // With fixed boundaries, heat dissipates but max temperature decreases
  const maxInit = Math.max(...heatInit)
  const maxFinal = Math.max(...heatFinal)
  results.push({
    name: 'heat_max_decreases',
    result: maxFinal <= maxInit + 1e-10,
  })

  // 4. Wave equation: constant initial condition stays constant
  const waveConst = waveEquation1D(
    [1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0],
    0.1, 0.01, 10
  )
  results.push({
    name: 'wave_constant_preserved',
    result: waveConst.every(u => Math.abs(u - 1) < 0.01),
  })

  // 5. Wave equation: initial velocity creates displacement
  const waveVel = waveEquation1D(
    [0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0],
    0.1, 0.01, 5
  )
  const maxWaveDisp = Math.max(...waveVel.map(Math.abs))
  results.push({
    name: 'wave_velocity_creates_displacement',
    result: maxWaveDisp > 0,
  })

  // 6. Laplace equation: uniform boundary stays uniform
  const laplaceUniform = laplaceEquation2D(
    [[1, 1, 1], [1, 1, 1], [1, 1, 1]],
    50
  )
  results.push({
    name: 'laplace_uniform_preserved',
    result: laplaceUniform.every(row => row.every(v => Math.abs(v - 1) < 1e-10)),
  })

  // 7. Laplace equation: converges to harmonic solution
  const laplaceBoundary = [
    [0, 1, 0],
    [0, 0, 0],
    [0, 1, 0],
  ]
  const laplaceResult = laplaceEquation2D(laplaceBoundary, 100)
  // Center should be average of neighbors
  const centerVal = laplaceResult[1][1]
  results.push({
    name: 'laplace_center_converges',
    result: Math.abs(centerVal - 0.5) < 0.1,
  })

  // 8. Advection equation: constant initial condition stays constant
  const advConst = advectionEquation1D(
    [1, 1, 1, 1, 1],
    1.0, 0.1, 0.01, 10
  )
  results.push({
    name: 'advection_constant_preserved',
    result: advConst.every(u => Math.abs(u - 1) < 1e-10),
  })

  // 9. Advection equation: pulse moves in the correct direction
  const advPulse = advectionEquation1D(
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    1.0, 0.1, 0.05, 5
  )
  // The pulse should move right
  const maxIdx = advPulse.indexOf(Math.max(...advPulse))
  results.push({
    name: 'advection_pulse_moves',
    result: maxIdx > 2, // pulse center moved right from index 2
  })

  // 10. Stability check: stable parameters
  results.push({
    name: 'stability_stable',
    result: stabilityCheck(0.1, 0.001, 1) === true,
  })

  // 11. Stability check: unstable parameters
  results.push({
    name: 'stability_unstable',
    result: stabilityCheck(0.1, 0.01, 1) === false,
  })

  // 12. Stability check: marginal case
  results.push({
    name: 'stability_marginal',
    result: stabilityCheck(0.1, 0.005, 1) === true, // r = 0.005/0.01 = 0.5
  })

  return results
}
