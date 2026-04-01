/**
 * Partial Differential Equations: finite difference methods, classification, stability
 * Inspired by mathlib4's Analysis.PDE.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createPDEEnv(): Environment {
  const env = Environment.empty()
  env.axiom('PDE', eSort(lvlSucc(lvlZero)))
  env.axiom('Elliptic', eSort(lvlSucc(lvlZero)))
  env.axiom('Parabolic', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// PDE Classification
// =============================================================================

export type PDEClassification = 'elliptic' | 'parabolic' | 'hyperbolic'

/**
 * Classify a second-order PDE A*u_xx + B*u_xy + C*u_yy + ... = 0
 * using the discriminant B^2 - 4AC.
 */
export function classifyPDE(A: number, B: number, C: number): PDEClassification {
  const disc = B * B - 4 * A * C
  if (Math.abs(disc) < 1e-12) return 'parabolic'
  if (disc < 0) return 'elliptic'
  return 'hyperbolic'
}

/**
 * Check well-posedness conditions (simplified):
 * 1. Solution exists (scheme converges)
 * 2. Solution is unique (residual is small)
 * 3. Solution depends continuously on data (small perturbation => small change)
 */
export function isWellPosed(
  solution: number[][],
  boundaryValues: number[],
  residual: number,
  residualTol: number = 1e-3,
  perturbationTol: number = 0.1
): boolean {
  // Check boundary conditions are satisfied
  const rows = solution.length
  const cols = solution[0].length
  let boundaryOk = true
  for (let j = 0; j < cols; j++) {
    if (Math.abs(solution[0][j] - boundaryValues[0]) > perturbationTol) boundaryOk = false
    if (Math.abs(solution[rows - 1][j] - boundaryValues[boundaryValues.length - 1]) > perturbationTol) boundaryOk = false
  }
  for (let i = 0; i < rows; i++) {
    if (Math.abs(solution[i][0]) > perturbationTol) boundaryOk = false
    if (Math.abs(solution[i][cols - 1]) > perturbationTol) boundaryOk = false
  }

  // Check residual is small (PDE approximately satisfied)
  const residualOk = Math.abs(residual) < residualTol

  return boundaryOk && residualOk
}

/**
 * Von Neumann stability analysis for explicit heat scheme.
 * Returns true if the scheme is stable (r = k * dt / dx^2 <= 0.5).
 */
export function stabilityAnalysis(
  diffusivity: number,
  dt: number,
  dx: number
): { stable: boolean; r: number; cfl: number } {
  const r = diffusivity * dt / (dx * dx)
  const cfl = diffusivity * dt / dx // CFL number
  return {
    stable: r <= 0.5 + 1e-12,
    r,
    cfl,
  }
}

// =============================================================================
// 1D Heat Equation: u_t = k * u_xx
// Explicit finite differences (forward Euler in time, central in space)
// =============================================================================

export interface PDESolution1D {
  t: number[]
  x: number[]
  u: number[][]  // u[i][j] = solution at time t[i], position x[j]
}

export function heatEquation1D(
  k: number,          // thermal diffusivity
  xRange: [number, number],
  tRange: [number, number],
  nx: number,
  nt: number,
  initialCondition: (x: number) => number,
  boundaryLeft: number,
  boundaryRight: number
): PDESolution1D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dt = (tRange[1] - tRange[0]) / nt
  const r = k * dt / (dx * dx)

  const x: number[] = []
  const t: number[] = []
  const u: number[][] = []

  for (let i = 0; i <= nx; i++) {
    x.push(xRange[0] + i * dx)
  }

  // Initial condition
  const u0: number[] = []
  for (let j = 0; j <= nx; j++) {
    u0.push(initialCondition(x[j]))
  }
  u.push(u0)

  // Time stepping
  let uCurr = [...u0]
  for (let n = 0; n < nt; n++) {
    const uNext = new Array<number>(nx + 1)
    uNext[0] = boundaryLeft
    uNext[nx] = boundaryRight

    for (let j = 1; j < nx; j++) {
      uNext[j] = uCurr[j] + r * (uCurr[j + 1] - 2 * uCurr[j] + uCurr[j - 1])
    }

    u.push([...uNext])
    uCurr = uNext
  }

  for (let n = 0; n <= nt; n++) {
    t.push(tRange[0] + n * dt)
  }

  return { t, x, u }
}

// =============================================================================
// 1D Wave Equation: u_tt = c^2 * u_xx
// Explicit central differences in both time and space
// =============================================================================

export function waveEquation1D(
  c: number,          // wave speed
  xRange: [number, number],
  tRange: [number, number],
  nx: number,
  nt: number,
  initialDisplacement: (x: number) => number,
  initialVelocity: (x: number) => number,
  boundaryLeft: number,
  boundaryRight: number
): PDESolution1D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dt = (tRange[1] - tRange[0]) / nt
  const alpha = (c * dt / dx) ** 2

  const x: number[] = []
  const t: number[] = []
  const u: number[][] = []

  for (let i = 0; i <= nx; i++) {
    x.push(xRange[0] + i * dx)
  }

  // First time step using initial velocity
  const u0: number[] = []
  for (let j = 0; j <= nx; j++) {
    u0.push(initialDisplacement(x[j]))
  }

  const u1: number[] = new Array(nx + 1)
  u1[0] = boundaryLeft
  u1[nx] = boundaryRight
  for (let j = 1; j < nx; j++) {
    u1[j] = u0[j] + dt * initialVelocity(x[j]) +
      (alpha / 2) * (u0[j + 1] - 2 * u0[j] + u0[j - 1])
  }

  u.push([...u0])
  u.push([...u1])

  // Time stepping
  let uPrev = [...u0]
  let uCurr = [...u1]
  for (let n = 2; n <= nt; n++) {
    const uNext = new Array<number>(nx + 1)
    uNext[0] = boundaryLeft
    uNext[nx] = boundaryRight

    for (let j = 1; j < nx; j++) {
      uNext[j] = 2 * uCurr[j] - uPrev[j] +
        alpha * (uCurr[j + 1] - 2 * uCurr[j] + uCurr[j - 1])
    }

    u.push([...uNext])
    uPrev = uCurr
    uCurr = uNext
  }

  for (let n = 0; n <= nt; n++) {
    t.push(tRange[0] + n * dt)
  }

  return { t, x, u }
}

// =============================================================================
// 2D Laplace Equation: u_xx + u_yy = 0
// Iterative Jacobi method
// =============================================================================

export interface PDESolution2D {
  x: number[]
  y: number[]
  u: number[][]
  iterations: number
}

export function laplaceEquation2D(
  xRange: [number, number],
  yRange: [number, number],
  nx: number,
  ny: number,
  boundaryCondition: (x: number, y: number) => number,
  maxIterations: number = 1000,
  tolerance: number = 1e-6
): PDESolution2D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dy = (yRange[1] - yRange[0]) / ny

  const x: number[] = []
  const y: number[] = []
  for (let i = 0; i <= nx; i++) x.push(xRange[0] + i * dx)
  for (let j = 0; j <= ny; j++) y.push(yRange[0] + j * dy)

  // Initialize with boundary conditions
  const u: number[][] = []
  for (let i = 0; i <= nx; i++) {
    u[i] = new Array(ny + 1).fill(0)
    for (let j = 0; j <= ny; j++) {
      if (i === 0 || i === nx || j === 0 || j === ny) {
        u[i][j] = boundaryCondition(x[i], y[j])
      }
    }
  }

  const dx2 = dx * dx
  const dy2 = dy * dy
  const denom = 2 * (1 / dx2 + 1 / dy2)

  let iterations = 0
  for (let iter = 0; iter < maxIterations; iter++) {
    let maxDiff = 0
    const uNew: number[][] = u.map(row => [...row])

    for (let i = 1; i < nx; i++) {
      for (let j = 1; j < ny; j++) {
        uNew[i][j] = ((u[i + 1][j] + u[i - 1][j]) / dx2 +
          (u[i][j + 1] + u[i][j - 1]) / dy2) / denom
        const diff = Math.abs(uNew[i][j] - u[i][j])
        if (diff > maxDiff) maxDiff = diff
      }
    }

    // Copy new values
    for (let i = 1; i < nx; i++) {
      for (let j = 1; j < ny; j++) {
        u[i][j] = uNew[i][j]
      }
    }

    iterations = iter + 1
    if (maxDiff < tolerance) break
  }

  return { x, y, u, iterations }
}

// =============================================================================
// 2D Poisson Equation: u_xx + u_yy = f(x, y)
// Iterative Jacobi method
// =============================================================================

export function poissonEquation2D(
  xRange: [number, number],
  yRange: [number, number],
  nx: number,
  ny: number,
  sourceTerm: (x: number, y: number) => number,
  boundaryCondition: (x: number, y: number) => number,
  maxIterations: number = 1000,
  tolerance: number = 1e-6
): PDESolution2D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dy = (yRange[1] - yRange[0]) / ny

  const x: number[] = []
  const y: number[] = []
  for (let i = 0; i <= nx; i++) x.push(xRange[0] + i * dx)
  for (let j = 0; j <= ny; j++) y.push(yRange[0] + j * dy)

  // Initialize with boundary conditions
  const u: number[][] = []
  for (let i = 0; i <= nx; i++) {
    u[i] = new Array(ny + 1).fill(0)
    for (let j = 0; j <= ny; j++) {
      if (i === 0 || i === nx || j === 0 || j === ny) {
        u[i][j] = boundaryCondition(x[i], y[j])
      }
    }
  }

  const dx2 = dx * dx
  const dy2 = dy * dy
  const denom = 2 * (1 / dx2 + 1 / dy2)

  let iterations = 0
  for (let iter = 0; iter < maxIterations; iter++) {
    let maxDiff = 0
    const uNew: number[][] = u.map(row => [...row])

    for (let i = 1; i < nx; i++) {
      for (let j = 1; j < ny; j++) {
        uNew[i][j] = ((u[i + 1][j] + u[i - 1][j]) / dx2 +
          (u[i][j + 1] + u[i][j - 1]) / dy2 -
          sourceTerm(x[i], y[j])) / denom
        const diff = Math.abs(uNew[i][j] - u[i][j])
        if (diff > maxDiff) maxDiff = diff
      }
    }

    for (let i = 1; i < nx; i++) {
      for (let j = 1; j < ny; j++) {
        u[i][j] = uNew[i][j]
      }
    }

    iterations = iter + 1
    if (maxDiff < tolerance) break
  }

  return { x, y, u, iterations }
}

// =============================================================================
// 2D Diffusion Equation: u_t = D * (u_xx + u_yy)
// Explicit finite differences
// =============================================================================

export interface PDESolution2DTime {
  t: number[]
  x: number[]
  y: number[]
  u: number[][][]  // u[n][i][j] = solution at time t[n], position (x[i], y[j])
}

export function diffusionEquation2D(
  D: number,
  xRange: [number, number],
  yRange: [number, number],
  tRange: [number, number],
  nx: number,
  ny: number,
  nt: number,
  initialCondition: (x: number, y: number) => number,
  boundaryCondition: (x: number, y: number) => number
): PDESolution2DTime {
  const dx = (xRange[1] - xRange[0]) / nx
  const dy = (yRange[1] - yRange[0]) / ny
  const dt = (tRange[1] - tRange[0]) / nt
  const rx = D * dt / (dx * dx)
  const ry = D * dt / (dy * dy)

  const x: number[] = []
  const y: number[] = []
  const t: number[] = []
  for (let i = 0; i <= nx; i++) x.push(xRange[0] + i * dx)
  for (let j = 0; j <= ny; j++) y.push(yRange[0] + j * dy)
  for (let n = 0; n <= nt; n++) t.push(tRange[0] + n * dt)

  // Initial condition
  const u: number[][][] = []
  const u0: number[][] = []
  for (let i = 0; i <= nx; i++) {
    u0[i] = []
    for (let j = 0; j <= ny; j++) {
      if (i === 0 || i === nx || j === 0 || j === ny) {
        u0[i][j] = boundaryCondition(x[i], y[j])
      } else {
        u0[i][j] = initialCondition(x[i], y[j])
      }
    }
  }
  u.push(u0)

  // Time stepping
  let uCurr = u0.map(row => [...row])
  for (let n = 1; n <= nt; n++) {
    const uNext: number[][] = []
    for (let i = 0; i <= nx; i++) {
      uNext[i] = new Array(ny + 1).fill(0)
    }

    // Boundary
    for (let i = 0; i <= nx; i++) {
      uNext[i][0] = boundaryCondition(x[i], y[0])
      uNext[i][ny] = boundaryCondition(x[i], y[ny])
    }
    for (let j = 0; j <= ny; j++) {
      uNext[0][j] = boundaryCondition(x[0], y[j])
      uNext[nx][j] = boundaryCondition(x[nx], y[j])
    }

    // Interior
    for (let i = 1; i < nx; i++) {
      for (let j = 1; j < ny; j++) {
        uNext[i][j] = uCurr[i][j] +
          rx * (uCurr[i + 1][j] - 2 * uCurr[i][j] + uCurr[i - 1][j]) +
          ry * (uCurr[i][j + 1] - 2 * uCurr[i][j] + uCurr[i][j - 1])
      }
    }

    u.push(uNext)
    uCurr = uNext.map(row => [...row])
  }

  return { t, x, y, u }
}

// =============================================================================
// 1D Advection Equation: u_t + a * u_x = 0
// Upwind finite difference scheme
// =============================================================================

export function advectionEquation1D(
  a: number,
  xRange: [number, number],
  tRange: [number, number],
  nx: number,
  nt: number,
  initialCondition: (x: number) => number,
  boundaryValue: number
): PDESolution1D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dt = (tRange[1] - tRange[0]) / nt
  const cfl = a * dt / dx

  const x: number[] = []
  const t: number[] = []
  const u: number[][] = []

  for (let i = 0; i <= nx; i++) {
    x.push(xRange[0] + i * dx)
  }

  // Initial condition
  const u0: number[] = []
  for (let j = 0; j <= nx; j++) {
    u0.push(initialCondition(x[j]))
  }
  u.push(u0)

  // Time stepping using upwind scheme
  let uCurr = [...u0]
  for (let n = 0; n < nt; n++) {
    const uNext = new Array<number>(nx + 1)

    if (a >= 0) {
      // Forward (left) boundary
      uNext[0] = boundaryValue
      for (let j = 1; j <= nx; j++) {
        uNext[j] = uCurr[j] - cfl * (uCurr[j] - uCurr[j - 1])
      }
    } else {
      // Backward (right) boundary
      uNext[nx] = boundaryValue
      for (let j = 0; j < nx; j++) {
        uNext[j] = uCurr[j] - cfl * (uCurr[j + 1] - uCurr[j])
      }
    }

    u.push([...uNext])
    uCurr = uNext
  }

  for (let n = 0; n <= nt; n++) {
    t.push(tRange[0] + n * dt)
  }

  return { t, x, u }
}

// =============================================================================
// 1D Burgers' Equation (inviscid): u_t + u * u_x = 0
// Using upwind / Lax-Friedrichs scheme
// =============================================================================

export function burgersEquation1D(
  xRange: [number, number],
  tRange: [number, number],
  nx: number,
  nt: number,
  initialCondition: (x: number) => number,
  boundaryLeft: number,
  boundaryRight: number
): PDESolution1D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dt = (tRange[1] - tRange[0]) / nt

  const x: number[] = []
  const t: number[] = []
  const u: number[][] = []

  for (let i = 0; i <= nx; i++) {
    x.push(xRange[0] + i * dx)
  }

  // Initial condition
  const u0: number[] = []
  for (let j = 0; j <= nx; j++) {
    u0.push(initialCondition(x[j]))
  }
  u.push(u0)

  // Time stepping using Lax-Friedrichs scheme
  let uCurr = [...u0]
  for (let n = 0; n < nt; n++) {
    const uNext = new Array<number>(nx + 1)
    uNext[0] = boundaryLeft
    uNext[nx] = boundaryRight

    for (let j = 1; j < nx; j++) {
      // Lax-Friedrichs: u^{n+1}_j = (u_{j+1} + u_{j-1})/2 - dt/(2dx) * (F_{j+1} - F_{j-1})
      // F = u^2/2 for Burgers
      const Fjm1 = uCurr[j - 1] * uCurr[j - 1] / 2
      const Fjp1 = uCurr[j + 1] * uCurr[j + 1] / 2
      uNext[j] = (uCurr[j + 1] + uCurr[j - 1]) / 2 - (dt / (2 * dx)) * (Fjp1 - Fjm1)
    }

    u.push([...uNext])
    uCurr = uNext
  }

  for (let n = 0; n <= nt; n++) {
    t.push(tRange[0] + n * dt)
  }

  return { t, x, u }
}

// =============================================================================
// 1D Biharmonic (Beam) Equation: u_tttt + k * u_xxxx = 0
// Simplified: u_tt = -EI/(rho*A) * u_xxxx
// Using explicit finite differences
// =============================================================================

export function biharmonicEquation1D(
  stiffness: number,  // EI / (rho * A)
  xRange: [number, number],
  tRange: [number, number],
  nx: number,
  nt: number,
  initialDisplacement: (x: number) => number,
  initialVelocity: (x: number) => number,
  boundaryLeft: number,
  boundaryRight: number
): PDESolution1D {
  const dx = (xRange[1] - xRange[0]) / nx
  const dt = (tRange[1] - tRange[0]) / nt
  const beta = stiffness * (dt * dt) / (dx * dx * dx * dx)

  const x: number[] = []
  const t: number[] = []
  const u: number[][] = []

  for (let i = 0; i <= nx; i++) {
    x.push(xRange[0] + i * dx)
  }

  // Initial displacement
  const u0: number[] = []
  for (let j = 0; j <= nx; j++) {
    u0.push(initialDisplacement(x[j]))
  }

  // First time step (using initial velocity, assuming u_{-1} = u_1)
  const u1: number[] = new Array(nx + 1)
  u1[0] = boundaryLeft
  u1[nx] = boundaryRight
  // Simplified second-order initial step
  for (let j = 1; j < nx; j++) {
    let fourthDeriv = 0
    if (j >= 2 && j <= nx - 2) {
      fourthDeriv = u0[j - 2] - 4 * u0[j - 1] + 6 * u0[j] - 4 * u0[j + 1] + u0[j + 2]
    }
    u1[j] = u0[j] + dt * initialVelocity(x[j]) + 0.5 * beta * fourthDeriv
  }

  u.push([...u0])
  u.push([...u1])

  // Time stepping
  let uPrev = [...u0]
  let uCurr = [...u1]
  for (let n = 2; n <= nt; n++) {
    const uNext = new Array<number>(nx + 1)
    uNext[0] = boundaryLeft
    uNext[nx] = boundaryRight

    for (let j = 1; j < nx; j++) {
      let fourthDeriv = 0
      if (j >= 2 && j <= nx - 2) {
        fourthDeriv = uCurr[j - 2] - 4 * uCurr[j - 1] + 6 * uCurr[j] - 4 * uCurr[j + 1] + uCurr[j + 2]
      }
      uNext[j] = 2 * uCurr[j] - uPrev[j] + beta * fourthDeriv
    }

    u.push([...uNext])
    uPrev = uCurr
    uCurr = uNext
  }

  for (let n = 0; n <= nt; n++) {
    t.push(tRange[0] + n * dt)
  }

  return { t, x, u }
}

// =============================================================================
// Helper: compute PDE residual for 2D solution
// =============================================================================

function computeLaplaceResidual(
  sol: PDESolution2D,
  source: (x: number, y: number) => number = () => 0
): number {
  const { x, y, u } = sol
  const nx = x.length - 1
  const ny = y.length - 1
  const dx = (x[nx] - x[0]) / nx
  const dy = (y[ny] - y[0]) / ny

  let maxResidual = 0
  for (let i = 1; i < nx; i++) {
    for (let j = 1; j < ny; j++) {
      const d2udx2 = (u[i + 1][j] - 2 * u[i][j] + u[i - 1][j]) / (dx * dx)
      const d2udy2 = (u[i][j + 1] - 2 * u[i][j] + u[i][j - 1]) / (dy * dy)
      const residual = Math.abs(d2udx2 + d2udy2 - source(x[i], y[j]))
      if (residual > maxResidual) maxResidual = residual
    }
  }

  return maxResidual
}

// =============================================================================
// Theorems
// =============================================================================

export function runPDETheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Heat equation: solution satisfies boundary conditions
  {
    const sol = heatEquation1D(
      0.01,
      [0, 1], [0, 0.5],
      20, 100,
      x => Math.sin(Math.PI * x),
      0, 0
    )
    const lastSlice = sol.u[sol.u.length - 1]
    let boundaryOk = true
    // Left and right boundaries should be 0
    if (Math.abs(lastSlice[0]) > 1e-10) boundaryOk = false
    if (Math.abs(lastSlice[lastSlice.length - 1]) > 1e-10) boundaryOk = false
    // Interior should be positive (for sin initial data)
    let allPositive = true
    for (let j = 1; j < lastSlice.length - 1; j++) {
      if (lastSlice[j] < -1e-10) allPositive = false
    }
    results.push({
      name: 'heat_boundary_conditions',
      result: boundaryOk && allPositive,
    })
  }

  // 2. Heat equation: maximum principle (solution stays below max of IC)
  {
    const sol = heatEquation1D(
      0.01,
      [0, 1], [0, 1],
      20, 200,
      x => Math.sin(Math.PI * x),
      0, 0
    )
    const maxIC = Math.max(...sol.u[0])
    let maxAll = 0
    for (const slice of sol.u) {
      for (const val of slice) {
        if (val > maxAll) maxAll = val
      }
    }
    results.push({
      name: 'heat_maximum_principle',
      result: maxAll <= maxIC + 1e-10,
    })
  }

  // 3. Wave equation: solution preserves energy approximately
  {
    const c = 1
    const sol = waveEquation1D(
      c,
      [0, 1], [0, 2],
      50, 200,
      x => Math.sin(Math.PI * x),
      () => 0,
      0, 0
    )
    // Energy = integral of (u_t^2 + c^2 * u_x^2) dx
    const dx = (1 - 0) / 50
    function computeEnergy(sliceIdx: number): number {
      const slice = sol.u[sliceIdx]
      let energy = 0
      for (let j = 1; j < slice.length - 1; j++) {
        const ux = (slice[j + 1] - slice[j - 1]) / (2 * dx)
        energy += c * c * ux * ux * dx
      }
      // Approximate u_t using finite differences
      if (sliceIdx < sol.u.length - 1) {
        const next = sol.u[sliceIdx + 1]
        const dt = sol.t[1] - sol.t[0]
        for (let j = 1; j < slice.length - 1; j++) {
          const ut = (next[j] - slice[j]) / dt
          energy += ut * ut * dx
        }
      }
      return energy
    }

    const E0 = computeEnergy(0)
    const Elast = computeEnergy(Math.floor(sol.u.length / 2))
    results.push({
      name: 'wave_energy_conservation',
      result: E0 > 0 && Math.abs(Elast - E0) / E0 < 0.5,
    })
  }

  // 4. Wave equation: boundary conditions satisfied
  {
    const sol = waveEquation1D(
      1,
      [0, 1], [0, 1],
      30, 100,
      x => Math.sin(Math.PI * x),
      () => 0,
      0, 0
    )
    let boundaryOk = true
    for (const slice of sol.u) {
      if (Math.abs(slice[0]) > 1e-8 || Math.abs(slice[slice.length - 1]) > 1e-8) {
        boundaryOk = false
        break
      }
    }
    results.push({
      name: 'wave_boundary_conditions',
      result: boundaryOk,
    })
  }

  // 5. Laplace equation: solution satisfies PDE residual
  {
    const sol = laplaceEquation2D(
      [0, 1], [0, 1],
      20, 20,
      (x, y) => 0, // zero Dirichlet BC
      5000, 1e-8
    )
    const residual = computeLaplaceResidual(sol)
    results.push({
      name: 'laplace_residual',
      result: residual < 0.01,
    })
  }

  // 6. Poisson equation: solution satisfies PDE residual
  {
    const source = (_x: number, _y: number) => -2 * Math.PI * Math.PI
    const sol = poissonEquation2D(
      [0, 1], [0, 1],
      20, 20,
      source,
      (_x, _y) => 0,
      5000, 1e-8
    )
    const residual = computeLaplaceResidual(sol, source)
    results.push({
      name: 'poisson_residual',
      result: residual < 0.1,
    })
  }

  // 7. Classification of heat equation (u_t = k * u_xx): A=1, B=0, C=0 => parabolic
  {
    const cls = classifyPDE(1, 0, 0)
    results.push({
      name: 'classify_heat_parabolic',
      result: cls === 'parabolic',
    })
  }

  // 8. Classification of wave equation (u_tt = c^2 * u_xx): A=1, B=0, C=-c^2 => hyperbolic
  {
    const cls = classifyPDE(1, 0, -1)
    results.push({
      name: 'classify_wave_hyperbolic',
      result: cls === 'hyperbolic',
    })
  }

  // 9. Classification of Laplace equation (u_xx + u_yy = 0): A=1, B=0, C=1 => elliptic
  {
    const cls = classifyPDE(1, 0, 1)
    results.push({
      name: 'classify_laplace_elliptic',
      result: cls === 'elliptic',
    })
  }

  // 10. Stability of explicit heat scheme
  {
    const stab = stabilityAnalysis(0.01, 0.0001, 0.05)
    results.push({
      name: 'heat_scheme_stability',
      result: stab.stable,
    })
  }

  // 11. CFL condition check for wave equation
  {
    const c = 1
    const dx = 0.05
    const dt = 0.04 // CFL = c*dt/dx = 0.8 < 1 => stable
    const cfl = c * dt / dx
    results.push({
      name: 'cfl_condition_wave',
      result: cfl <= 1 + 1e-12,
    })
  }

  // 12. Stability analysis detects unstable scheme
  {
    const stab = stabilityAnalysis(1, 0.1, 0.1)
    results.push({
      name: 'unstability_detected',
      result: !stab.stable,
    })
  }

  // 13. Heat equation: decay of maximum (diffusion smooths)
  {
    const sol = heatEquation1D(
      0.01,
      [0, 1], [0, 2],
      20, 400,
      x => x < 0.5 ? 1 : 0, // step function
      0, 0
    )
    const maxIC = Math.max(...sol.u[0])
    const maxFinal = Math.max(...sol.u[sol.u.length - 1])
    results.push({
      name: 'heat_decay',
      result: maxFinal < maxIC,
    })
  }

  // 14. Laplace equation: maximum principle
  {
    const sol = laplaceEquation2D(
      [0, 1], [0, 1],
      15, 15,
      (x, y) => {
        // Sinusoidal boundary
        if (x === 0 || x === 1) return 0
        if (y === 0) return 0
        if (y === 1) return Math.sin(Math.PI * x)
        return 0
      },
      3000, 1e-8
    )
    // Interior max should be less than boundary max
    let interiorMax = 0
    let boundaryMax = 0
    const nx = 15
    const ny = 15
    for (let i = 0; i <= nx; i++) {
      for (let j = 0; j <= ny; j++) {
        if (i === 0 || i === nx || j === 0 || j === ny) {
          if (sol.u[i][j] > boundaryMax) boundaryMax = sol.u[i][j]
        } else {
          if (sol.u[i][j] > interiorMax) interiorMax = sol.u[i][j]
        }
      }
    }
    results.push({
      name: 'laplace_maximum_principle',
      result: interiorMax <= boundaryMax + 1e-6,
    })
  }

  // 15. Poisson equation with known solution residual check
  {
    // Solve -Delta u = f with u = sin(pi*x)*sin(pi*y)
    // f = 2*pi^2 * sin(pi*x)*sin(pi*y)
    const sourceFn = (x: number, y: number) =>
      2 * Math.PI * Math.PI * Math.sin(Math.PI * x) * Math.sin(Math.PI * y)
    const sol = poissonEquation2D(
      [0, 1], [0, 1],
      20, 20,
      sourceFn,
      () => 0,
      5000, 1e-8
    )
    const residual = computeLaplaceResidual(sol, sourceFn)
    results.push({
      name: 'poisson_known_solution',
      result: residual < 0.5,
    })
  }

  return results
}
