/**
 * Ordinary Differential Equations: Euler method, numerical solving
 * Inspired by mathlib4's Analysis.ODE.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createODEEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ODE', eSort(lvlSucc(lvlZero)))
  env.axiom('Solution', eSort(lvlSucc(lvlZero)))
  return env
}

// First-order ODE: dy/dt = f(t, y)
export type FirstOrderODE = (t: number, y: number) => number

// Second-order ODE: d²y/dt² = f(t, y, dy/dt)
export type SecondOrderODE = (t: number, y: number, dy: number) => number

// System of first-order ODEs
export type SystemODE = (t: number, y: number[]) => number[]

// Euler's method for first-order ODE
export function eulerMethod(
  f: FirstOrderODE,
  y0: number,
  t0: number,
  t1: number,
  n: number
): { t: number; y: number }[] {
  const h = (t1 - t0) / n
  const results: { t: number; y: number }[] = []
  let y = y0
  let t = t0

  for (let i = 0; i <= n; i++) {
    results.push({ t, y })
    y = y + h * f(t, y)
    t = t + h
  }

  return results
}

// Improved Euler (Heun's method)
export function improvedEuler(
  f: FirstOrderODE,
  y0: number,
  t0: number,
  t1: number,
  n: number
): { t: number; y: number }[] {
  const h = (t1 - t0) / n
  const results: { t: number; y: number }[] = []
  let y = y0
  let t = t0

  for (let i = 0; i <= n; i++) {
    results.push({ t, y })
    const k1 = f(t, y)
    const k2 = f(t + h / 2, y + h * k1 / 2)
    y = y + h * k2
    t = t + h
  }

  return results
}

// Runge-Kutta 4th order method
export function rungeKutta4(
  f: FirstOrderODE,
  y0: number,
  t0: number,
  t1: number,
  n: number
): { t: number; y: number }[] {
  const h = (t1 - t0) / n
  const results: { t: number; y: number }[] = []
  let y = y0
  let t = t0

  for (let i = 0; i <= n; i++) {
    results.push({ t, y })
    const k1 = f(t, y)
    const k2 = f(t + h / 2, y + h * k1 / 2)
    const k3 = f(t + h / 2, y + h * k1 / 2)
    const k4 = f(t + h, y + h * k2)
    y = y + (h / 6) * (k1 + 2 * k2 + 2 * k3 + k4)
    t = t + h
  }

  return results
}

// Convert second-order ODE to system of first-order ODEs
export function secondOrderToSystem(
  f: SecondOrderODE,
  y: number,
  dy: number
): [number, number] {
  return [dy, f(0, y, dy)]
}

// Solve system using Euler method
export function solveSystemEuler(
  system: (y: number[], t: number) => number[],
  y0: number[],
  t0: number,
  t1: number,
  n: number
): { t: number; y: number[] }[] {
  const h = (t1 - t0) / n
  const results: { t: number; y: number[] }[] = []
  let y = [...y0]
  let t = t0

  for (let i = 0; i <= n; i++) {
    results.push({ t, y: [...y] })
    const dydt = system(y, t)
    for (let j = 0; j < y.length; j++) {
      y[j] = y[j] + h * dydt[j]
    }
    t = t + h
  }

  return results
}

// Analytical solutions for common ODEs

// Exponential decay: dy/dt = -ky
export function exponentialDecay(k: number, y0: number, t: number): number {
  return y0 * Math.exp(-k * t)
}

// Logistic growth: dy/dt = r*y*(1 - y/K)
export function logisticGrowth(r: number, K: number, y0: number, t: number): number {
  return K / (1 + ((K - y0) / y0) * Math.exp(-r * t))
}

// Harmonic oscillator: d²x/dt² + ω²x = 0
export function harmonicOscillator(omega: number, x0: number, v0: number, t: number): number {
  // x(t) = x0 * cos(ωt) + (v0/ω) * sin(ωt)
  return x0 * Math.cos(omega * t) + (v0 / omega) * Math.sin(omega * t)
}

// Simple pendulum (small angle approximation)
export function simplePendulum(g: number, L: number, theta0: number, omega0: number, t: number): number {
  const omega = Math.sqrt(g / L)
  return theta0 * Math.cos(omega * t) + (omega0 / omega) * Math.sin(omega * t)
}

// Verify ODE solution
export function verifyODESolution(
  f: FirstOrderODE,
  solution: (t: number) => number,
  tRange: [number, number],
  samples: number = 10
): boolean {
  const h = (tRange[1] - tRange[0]) / samples
  for (let i = 0; i <= samples; i++) {
    const t = tRange[0] + i * h
    const y = solution(t)
    // Numerical derivative
    const dy = (solution(t + h / 2) - solution(t - h / 2)) / h
    const expected = f(t, y)
    if (Math.abs(dy - expected) > 0e-4) return false
  }
  return true
}

// Stability analysis (Lyapunov)
export function isStable(
  dfdy: number, // ∂f/∂y
  threshold: number = 0
): boolean {
  // Linear stability: if ∂f/∂y < 0, the equilibrium is stable
  return dfdy < threshold
}

// Theorems
export function runODETheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Test Euler method on dy/dt = y
  const f1: FirstOrderODE = (_, y) => y
  const eulerSol = eulerMethod(f1, 1, 0, 1, 10)
  const exactSol1 = Math.exp(1) // y(1) = e^1
  const eulerFinal = eulerSol[eulerSol.length - 1].y
  results.push({
    name: 'euler_exp_growth',
    result: Math.abs(eulerFinal - exactSol1) < 0.2
  })

  // Test Runge-Kutta on dy/dt = -y
  const f2: FirstOrderODE = (_, y) => -y
  const rkSol = rungeKutta4(f2, 1, 0, 1, 10)
  const exactSol2 = Math.exp(-1)
  const rkFinal = rkSol[rkSol.length - 1].y
  results.push({
    name: 'rk_exp_decay',
    result: Math.abs(rkFinal - exactSol2) < 0.01
  })

  // Test harmonic oscillator
  const omega = 2
  const x0 = 1
  const v0 = 0
  const t = 2 * Math.PI / omega // full period
  const oscSol = harmonicOscillator(omega, x0, v0, t)
  results.push({
    name: 'harmonic_osc',
    result: Math.abs(oscSol - x0) < 0.001 // Should return to x0 after full period
  })

  // Test logistic growth
  const r = 0.5
  const K = 100
  const y0 = 10
  const logSol = logisticGrowth(r, K, y0, 1)
  results.push({
    name: 'logistic_growth',
    result: logSol > y0 && logSol < K // Should grow but stay below carrying capacity
  })

  // Test stability
  results.push({
    name: 'stability_exp_growth',
    result: !isStable(1) // dy/dt = y has df/dy = 1 > 0, NOT stable
  })

  results.push({
    name: 'stability_exp_decay',
    result: isStable(-1) // dy/dt = -y has df/dy = -1 < 0, stable
  })

  return results
}
