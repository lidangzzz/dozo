/**
 * Dynamical Systems: Stability, bifurcations, chaos, attractors
 * Inspired by mathlib4's Dynamics.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDynamicalSystemsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DynamicalSystem', eSort(lvlSucc(lvlZero)))
  env.axiom('Attractor', eSort(lvlSucc(lvlZero)))
  env.axiom('Bifurcation', eSort(lvlSucc(lvlZero)))
  return env
}

// Iterative map: x_{n+1} = f(x_n)
export function iterate(f: (x: number) => number, x0: number, n: number): number[] {
  const orbit: number[] = [x0]
  let x = x0
  for (let i = 0; i < n; i++) {
    x = f(x)
    if (!isFinite(x)) break
    orbit.push(x)
  }
  return orbit
}

// Find fixed points: f(x) = x
export function fixedPoints(f: (x: number) => number, lo: number, hi: number, n: number = 1000): number[] {
  const dx = (hi - lo) / n
  const points: number[] = []
  for (let i = 0; i < n; i++) {
    const x = lo + i * dx
    const diff1 = f(x) - x
    const diff2 = f(x + dx) - (x + dx)
    if (diff1 * diff2 <= 0) {
      // Bisection to find the root more precisely
      let a = x
      let b = x + dx
      for (let j = 0; j < 50; j++) {
        const mid = (a + b) / 2
        if ((f(mid) - mid) * (f(a) - a) <= 0) {
          b = mid
        } else {
          a = mid
        }
      }
      const fixedPt = (a + b) / 2
      // Avoid duplicates
      if (points.length === 0 || Math.abs(fixedPt - points[points.length - 1]) > 1e-6) {
        points.push(fixedPt)
      }
    }
  }
  return points
}

// Stability of a fixed point: |f'(x*)| < 1 => stable
export function isStableFixedPoint(
  f: (x: number) => number,
  xStar: number,
  h: number = 1e-8
): boolean {
  const derivative = (f(xStar + h) - f(xStar - h)) / (2 * h)
  return Math.abs(derivative) < 1
}

// Lyapunov exponent: measures chaos
export function lyapunovExponent(
  f: (x: number) => number,
  x0: number,
  n: number = 10000,
  h: number = 1e-10
): number {
  let sum = 0
  let x = x0
  for (let i = 0; i < n; i++) {
    const deriv = (f(x + h) - f(x - h)) / (2 * h)
    if (Math.abs(deriv) < 1e-30) return -Infinity
    sum += Math.log(Math.abs(deriv))
    x = f(x)
    if (!isFinite(x)) return -Infinity
  }
  return sum / n
}

// Check if a system is chaotic (positive Lyapunov exponent)
export function isChaotic(
  f: (x: number) => number,
  x0: number,
  n: number = 10000
): boolean {
  return lyapunovExponent(f, x0, n) > 0
}

// Logistic map: x_{n+1} = r * x_n * (1 - x_n)
export function logisticMap(r: number): (x: number) => number {
  return (x: number) => r * x * (1 - x)
}

// Bifurcation diagram data: for each r, find the attractor
export function bifurcationDiagram(
  rMin: number,
  rMax: number,
  rSteps: number,
  transient: number = 500,
  attractorLength: number = 100
): { r: number; attractor: number[] }[] {
  const result: { r: number; attractor: number[] }[] = []
  const dr = (rMax - rMin) / rSteps

  for (let i = 0; i <= rSteps; i++) {
    const r = rMin + i * dr
    const f = logisticMap(r)
    let x = 0.5

    // Transient
    for (let j = 0; j < transient; j++) {
      x = f(x)
      if (!isFinite(x) || x < 0 || x > 1) break
    }

    // Collect attractor
    const attractor: number[] = []
    if (isFinite(x) && x >= 0 && x <= 1) {
      for (let j = 0; j < attractorLength; j++) {
        x = f(x)
        if (!isFinite(x) || x < 0 || x > 1) break
        attractor.push(x)
      }
    }

    if (attractor.length > 0) {
      result.push({ r, attractor })
    }
  }

  return result
}

// Period of an orbit
export function findPeriod(
  f: (x: number) => number,
  x0: number,
  maxPeriod: number = 64,
  transient: number = 1000,
  tol: number = 1e-6
): number {
  let x = x0
  for (let i = 0; i < transient; i++) {
    x = f(x)
    if (!isFinite(x)) return -1
  }

  for (let period = 1; period <= maxPeriod; period++) {
    let y = x
    let matches = true
    for (let j = 0; j < period; j++) {
      y = f(y)
      if (!isFinite(y)) { matches = false; break }
    }
    if (matches && Math.abs(y - x) < tol) {
      return period
    }
  }
  return -1 // No period found (possibly chaotic or high period)
}

// Cobweb diagram data
export function cobwebData(
  f: (x: number) => number,
  x0: number,
  n: number
): { x: number[]; y: number[] } {
  const xCoords: number[] = []
  const yCoords: number[] = []
  let x = x0

  for (let i = 0; i < n; i++) {
    const y = f(x)
    // Vertical line to f(x)
    xCoords.push(x, x)
    yCoords.push(x, y)
    // Horizontal line to y = x
    xCoords.push(x, y)
    yCoords.push(y, y)
    x = y
    if (!isFinite(x)) break
  }

  return { x: xCoords, y: yCoords }
}

// Henon map: x_{n+1} = 1 - a*x_n^2 + y_n, y_{n+1} = b*x_n
export function henonMap(a: number, b: number): (state: [number, number]) => [number, number] {
  return ([x, y]: [number, number]) => [1 - a * x * x + y, b * x]
}

// Lorenz system (RK4 integration)
export function lorenzSystem(
  sigma: number,
  rho: number,
  beta: number,
  initialState: [number, number, number],
  dt: number = 0.01,
  steps: number = 10000
): [number, number, number][] {
  const trajectory: [number, number, number][] = [initialState]
  let [x, y, z] = initialState

  const dx = (x: number, y: number, z: number) => sigma * (y - x)
  const dy = (x: number, y: number, z: number) => x * (rho - z) - y
  const dz = (x: number, y: number, z: number) => x * y - beta * z

  for (let i = 0; i < steps; i++) {
    // RK4
    const k1x = dx(x, y, z), k1y = dy(x, y, z), k1z = dz(x, y, z)
    const k2x = dx(x + dt/2*k1x, y + dt/2*k1y, z + dt/2*k1z)
    const k2y = dy(x + dt/2*k1x, y + dt/2*k1y, z + dt/2*k1z)
    const k2z = dz(x + dt/2*k1x, y + dt/2*k1y, z + dt/2*k1z)
    const k3x = dx(x + dt/2*k2x, y + dt/2*k2y, z + dt/2*k2z)
    const k3y = dy(x + dt/2*k2x, y + dt/2*k2y, z + dt/2*k2z)
    const k3z = dz(x + dt/2*k2x, y + dt/2*k2y, z + dt/2*k2z)
    const k4x = dx(x + dt*k3x, y + dt*k3y, z + dt*k3z)
    const k4y = dy(x + dt*k3x, y + dt*k3y, z + dt*k3z)
    const k4z = dz(x + dt*k3x, y + dt*k3y, z + dt*k3z)

    x += dt / 6 * (k1x + 2*k2x + 2*k3x + k4x)
    y += dt / 6 * (k1y + 2*k2y + 2*k3y + k4y)
    z += dt / 6 * (k1z + 2*k2z + 2*k3z + k4z)

    trajectory.push([x, y, z])
  }

  return trajectory
}

// Check volume preservation (Liouville's theorem for Hamiltonian systems)
export function isVolumePreserving(
  f: (state: number[]) => number[],
  points: number[][],
  n: number = 100
): boolean {
  // Check if divergence is zero
  const h = 1e-6
  const dim = points[0].length

  for (const x of points) {
    let div = 0
    const fx = f(x)
    for (let i = 0; i < dim; i++) {
      const xp = [...x]; xp[i] += h
      const xm = [...x]; xm[i] -= h
      const dfxi = (f(xp)[i] - f(xm)[i]) / (2 * h)
      div += dfxi
    }
    if (Math.abs(div) > 0.01) return false
  }
  return true
}

// Poincare section: points where trajectory crosses a plane
export function poincareSection(
  trajectory: [number, number, number][],
  axis: number,
  value: number
): [number, number, number][] {
  const section: [number, number, number][] = []
  for (let i = 1; i < trajectory.length; i++) {
    const prev = trajectory[i - 1][axis]
    const curr = trajectory[i][axis]
    if ((prev < value && curr >= value) || (prev >= value && curr < value)) {
      // Linear interpolation
      const t = (value - prev) / (curr - prev)
      const point: [number, number, number] = [
        trajectory[i - 1][0] + t * (trajectory[i][0] - trajectory[i - 1][0]),
        trajectory[i - 1][1] + t * (trajectory[i][1] - trajectory[i - 1][1]),
        trajectory[i - 1][2] + t * (trajectory[i][2] - trajectory[i - 1][2])
      ]
      section.push(point)
    }
  }
  return section
}

// Theorems
export function runDynamicalSystemsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Logistic map fixed points at r=2.5: x* = 0 and x* = 1 - 1/r = 0.6
  const f25 = logisticMap(2.5)
  const fps = fixedPoints(f25, 0, 1)
  results.push({
    name: 'logistic_fixed_points',
    result: fps.length >= 1 && fps.some(p => Math.abs(p - 0.6) < 0.01)
  })

  // Fixed point at r=2 is stable
  const f2 = logisticMap(2)
  results.push({
    name: 'logistic_r2_stable',
    result: isStableFixedPoint(f2, 0.5)
  })

  // Period 1 at r=2.5
  results.push({
    name: 'logistic_r25_period1',
    result: findPeriod(f25, 0.3) === 1
  })

  // Period 2 at r=3.2
  const f32 = logisticMap(3.2)
  const period32 = findPeriod(f32, 0.3)
  results.push({
    name: 'logistic_r32_period2',
    result: period32 === 2
  })

  // Chaos at r=4
  results.push({
    name: 'logistic_r4_chaotic',
    result: isChaotic(logisticMap(4), 0.1)
  })

  // Lyapunov exponent negative for stable fixed point
  results.push({
    name: 'lyapunov_stable_negative',
    result: lyapunovExponent(f25, 0.3) < 0
  })

  // Lyapunov exponent positive for chaos
  results.push({
    name: 'lyapunov_chaos_positive',
    result: lyapunovExponent(logisticMap(4), 0.1) > 0
  })

  // Lorenz system stays bounded
  const lorenz = lorenzSystem(10, 28, 8/3, [1, 1, 1], 0.01, 5000)
  const bounded = lorenz.every(([x, y, z]) =>
    Math.abs(x) < 100 && Math.abs(y) < 100 && Math.abs(z) < 100
  )
  results.push({
    name: 'lorenz_bounded',
    result: bounded
  })

  // Lorenz has non-trivial trajectory
  const xRange = Math.max(...lorenz.map(p => p[0])) - Math.min(...lorenz.map(p => p[0]))
  results.push({
    name: 'lorenz_nontrivial',
    result: xRange > 10
  })

  // Orbit of logistic map stays in [0, 1] for r < 4
  const orbit = iterate(logisticMap(3), 0.5, 1000)
  const staysInUnit = orbit.every(x => x >= -0.01 && x <= 1.01)
  results.push({
    name: 'logistic_bounded',
    result: staysInUnit
  })

  // Bifurcation: at r=1, the fixed point at 0 becomes unstable and a new one appears
  // At r=1.5, the nontrivial fixed point x* = 1 - 1/r = 1/3 is stable
  const f15 = logisticMap(1.5)
  results.push({
    name: 'bifurcation_r1.5',
    result: isStableFixedPoint(f15, 1 / 3)
  })

  return results
}
