/**
 * Numerical Analysis: root finding, integration, interpolation, linear algebra, ODE systems
 * Inspired by mathlib4's Analysis.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createNumericalAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('NumericalIntegration', eSort(lvlSucc(lvlZero)))
  env.axiom('Interpolation', eSort(lvlSucc(lvlZero)))
  env.axiom('RootFinding', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Root Finding
// =============================================================================

// Bisection method: finds root of f in [a, b] assuming f(a)*f(b) < 0
export function bisection(
  f: (x: number) => number,
  a: number,
  b: number,
  tol: number = 1e-6
): number {
  let lo = a
  let hi = b
  let mid = (lo + hi) / 2

  while (hi - lo > tol) {
    mid = (lo + hi) / 2
    const fMid = f(mid)
    if (f(lo) * fMid <= 0) {
      hi = mid
    } else {
      lo = mid
    }
  }

  return (lo + hi) / 2
}

// Newton-Raphson method
export function newtonRaphson(
  f: (x: number) => number,
  fPrime: (x: number) => number,
  x0: number,
  tol: number = 1e-6
): number {
  let x = x0
  const maxIter = 1000

  for (let i = 0; i < maxIter; i++) {
    const fx = f(x)
    const dfx = fPrime(x)
    if (Math.abs(dfx) < 1e-15) break
    const xNew = x - fx / dfx
    if (Math.abs(xNew - x) < tol) return xNew
    x = xNew
  }

  return x
}

// Secant method
export function secantMethod(
  f: (x: number) => number,
  x0: number,
  x1: number,
  tol: number = 1e-6
): number {
  let prev = x0
  let curr = x1
  const maxIter = 1000

  for (let i = 0; i < maxIter; i++) {
    const fPrev = f(prev)
    const fCurr = f(curr)
    if (Math.abs(fCurr - fPrev) < 1e-15) break
    const next = curr - fCurr * (curr - prev) / (fCurr - fPrev)
    if (Math.abs(next - curr) < tol) return next
    prev = curr
    curr = next
  }

  return curr
}

// =============================================================================
// Numerical Integration
// =============================================================================

// Trapezoid rule
export function trapezoidRule(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number
): number {
  const h = (b - a) / n
  let sum = (f(a) + f(b)) / 2

  for (let i = 1; i < n; i++) {
    sum += f(a + i * h)
  }

  return sum * h
}

// Simpson's rule (n must be even)
export function simpsonsRule(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number
): number {
  if (n % 2 !== 0) n++
  const h = (b - a) / n
  let sum = f(a) + f(b)

  for (let i = 1; i < n; i++) {
    const x = a + i * h
    sum += (i % 2 === 0 ? 2 : 4) * f(x)
  }

  return sum * h / 3
}

// Gauss-Legendre quadrature nodes and weights for n points
function gaussLegendreNodes(n: number): { nodes: number[]; weights: number[] } {
  // Nodes and weights for n = 1, 2, 3, 4, 5
  const table: Record<number, { nodes: number[]; weights: number[] }> = {
    1: {
      nodes: [0],
      weights: [2],
    },
    2: {
      nodes: [-1 / Math.sqrt(3), 1 / Math.sqrt(3)],
      weights: [1, 1],
    },
    3: {
      nodes: [-Math.sqrt(3 / 5), 0, Math.sqrt(3 / 5)],
      weights: [5 / 9, 8 / 9, 5 / 9],
    },
    4: {
      nodes: [
        -Math.sqrt((3 + 2 * Math.sqrt(6 / 5)) / 7),
        -Math.sqrt((3 - 2 * Math.sqrt(6 / 5)) / 7),
        Math.sqrt((3 - 2 * Math.sqrt(6 / 5)) / 7),
        Math.sqrt((3 + 2 * Math.sqrt(6 / 5)) / 7),
      ],
      weights: [
        (18 - Math.sqrt(30)) / 36,
        (18 + Math.sqrt(30)) / 36,
        (18 + Math.sqrt(30)) / 36,
        (18 - Math.sqrt(30)) / 36,
      ],
    },
    5: {
      nodes: [
        -Math.sqrt(5 + 2 * Math.sqrt(10 / 7)) / 3,
        -Math.sqrt(5 - 2 * Math.sqrt(10 / 7)) / 3,
        0,
        Math.sqrt(5 - 2 * Math.sqrt(10 / 7)) / 3,
        Math.sqrt(5 + 2 * Math.sqrt(10 / 7)) / 3,
      ],
      weights: [
        (322 - 13 * Math.sqrt(70)) / 900,
        (322 + 13 * Math.sqrt(70)) / 900,
        128 / 225,
        (322 + 13 * Math.sqrt(70)) / 900,
        (322 - 13 * Math.sqrt(70)) / 900,
      ],
    },
  }

  if (table[n]) return table[n]

  // Fallback: use n=5
  return table[5]
}

// Gauss-Legendre quadrature
export function gaussLegendreQuadrature(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 5
): number {
  const { nodes, weights } = gaussLegendreNodes(n)
  // Transform from [-1, 1] to [a, b]
  const mid = (a + b) / 2
  const half = (b - a) / 2

  let sum = 0
  for (let i = 0; i < nodes.length; i++) {
    const x = mid + half * nodes[i]
    sum += weights[i] * f(x)
  }

  return half * sum
}

// =============================================================================
// Interpolation
// =============================================================================

// Lagrange interpolation
export function lagrangeInterpolation(
  points: [number, number][],
  x: number
): number {
  let result = 0
  const n = points.length

  for (let i = 0; i < n; i++) {
    let basis = 1
    for (let j = 0; j < n; j++) {
      if (i !== j) {
        basis *= (x - points[j][0]) / (points[i][0] - points[j][0])
      }
    }
    result += points[i][1] * basis
  }

  return result
}

// Newton interpolation using divided differences
export function newtonInterpolation(
  points: [number, number][],
  x: number
): number {
  const n = points.length
  // Build divided difference table
  const dd: number[][] = []
  for (let i = 0; i < n; i++) {
    dd[i] = [points[i][1]]
  }

  for (let j = 1; j < n; j++) {
    for (let i = 0; i < n - j; i++) {
      dd[i][j] = (dd[i + 1][j - 1] - dd[i][j - 1]) /
        (points[i + j][0] - points[i][0])
    }
  }

  // Evaluate using Newton form
  let result = dd[0][0]
  let product = 1
  for (let j = 1; j < n; j++) {
    product *= (x - points[j - 1][0])
    result += dd[0][j] * product
  }

  return result
}

// Linear interpolation
export function linearInterpolation(
  points: [number, number][],
  x: number
): number {
  // Find the interval containing x
  if (x <= points[0][0]) return points[0][1]
  if (x >= points[points.length - 1][0]) return points[points.length - 1][1]

  for (let i = 0; i < points.length - 1; i++) {
    if (x >= points[i][0] && x <= points[i + 1][0]) {
      const t = (x - points[i][0]) / (points[i + 1][0] - points[i][0])
      return points[i][1] + t * (points[i + 1][1] - points[i][1])
    }
  }

  return points[points.length - 1][1]
}

// =============================================================================
// Linear Algebra
// =============================================================================

// LU decomposition (Doolittle's method, without pivoting)
export function lUDecomposition(A: number[][]): { L: number[][]; U: number[][] } {
  const n = A.length
  const L: number[][] = []
  const U: number[][] = []

  for (let i = 0; i < n; i++) {
    L[i] = new Array(n).fill(0)
    U[i] = new Array(n).fill(0)
  }

  for (let i = 0; i < n; i++) {
    // Upper triangular
    for (let j = i; j < n; j++) {
      let sum = 0
      for (let k = 0; k < i; k++) {
        sum += L[i][k] * U[k][j]
      }
      U[i][j] = A[i][j] - sum
    }

    // Lower triangular
    for (let j = i; j < n; j++) {
      if (i === j) {
        L[i][i] = 1
      } else {
        let sum = 0
        for (let k = 0; k < i; k++) {
          sum += L[j][k] * U[k][i]
        }
        L[j][i] = (A[j][i] - sum) / U[i][i]
      }
    }
  }

  return { L, U }
}

// Solve linear system Ax = b using LU decomposition
export function solveLinearSystem(A: number[][], b: number[]): number[] {
  const n = A.length
  const { L, U } = lUDecomposition(A)

  // Forward substitution: Ly = b
  const y: number[] = new Array(n).fill(0)
  for (let i = 0; i < n; i++) {
    let sum = 0
    for (let j = 0; j < i; j++) {
      sum += L[i][j] * y[j]
    }
    y[i] = b[i] - sum
  }

  // Back substitution: Ux = y
  const x: number[] = new Array(n).fill(0)
  for (let i = n - 1; i >= 0; i--) {
    let sum = 0
    for (let j = i + 1; j < n; j++) {
      sum += U[i][j] * x[j]
    }
    x[i] = (y[i] - sum) / U[i][i]
  }

  return x
}

// =============================================================================
// ODE Solvers
// =============================================================================

// Runge-Kutta 4th order for systems of ODEs
// dy/dt = f(t, y), where y is a vector
export function rungeKutta4System(
  f: (t: number, y: number[]) => number[],
  y0: number[],
  a: number,
  b: number,
  h: number
): { t: number; y: number[] }[] {
  const results: { t: number; y: number[] }[] = []
  const n = y0.length
  let y = [...y0]
  let t = a

  results.push({ t, y: [...y] })

  while (t < b - 1e-12) {
    const stepSize = Math.min(h, b - t)

    // k1 = f(t, y)
    const k1 = f(t, y)

    // k2 = f(t + h/2, y + h*k1/2)
    const y2: number[] = []
    for (let i = 0; i < n; i++) {
      y2.push(y[i] + stepSize * k1[i] / 2)
    }
    const k2 = f(t + stepSize / 2, y2)

    // k3 = f(t + h/2, y + h*k2/2)
    const y3: number[] = []
    for (let i = 0; i < n; i++) {
      y3.push(y[i] + stepSize * k2[i] / 2)
    }
    const k3 = f(t + stepSize / 2, y3)

    // k4 = f(t + h, y + h*k3)
    const y4: number[] = []
    for (let i = 0; i < n; i++) {
      y4.push(y[i] + stepSize * k3[i])
    }
    const k4 = f(t + stepSize, y4)

    // y_{n+1} = y_n + (h/6)(k1 + 2*k2 + 2*k3 + k4)
    for (let i = 0; i < n; i++) {
      y[i] = y[i] + (stepSize / 6) * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i])
    }
    t = t + stepSize

    results.push({ t, y: [...y] })
  }

  return results
}

// =============================================================================
// Theorems
// =============================================================================

export function runNumericalAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const tol = 1e-6

  // --- Root Finding ---

  // Bisection: find root of x^2 - 2 = 0 (sqrt(2))
  {
    const f = (x: number) => x * x - 2
    const root = bisection(f, 1, 2, tol)
    results.push({
      name: 'bisection_sqrt2',
      result: Math.abs(root - Math.sqrt(2)) < tol,
    })
  }

  // Bisection: find root of sin(x) = 0 near pi
  {
    const root = bisection(Math.sin, 3, 4, tol)
    results.push({
      name: 'bisection_sin_pi',
      result: Math.abs(root - Math.PI) < tol,
    })
  }

  // Newton-Raphson: find root of x^2 - 2 = 0
  {
    const f = (x: number) => x * x - 2
    const fPrime = (x: number) => 2 * x
    const root = newtonRaphson(f, fPrime, 1.5, tol)
    results.push({
      name: 'newton_sqrt2',
      result: Math.abs(root - Math.sqrt(2)) < tol,
    })
  }

  // Newton-Raphson: find root of cos(x) - x = 0
  {
    const f = (x: number) => Math.cos(x) - x
    const fPrime = (x: number) => -Math.sin(x) - 1
    const root = newtonRaphson(f, fPrime, 0.5, tol)
    results.push({
      name: 'newton_cos_x',
      result: Math.abs(f(root)) < tol,
    })
  }

  // Secant method: find root of x^3 - x - 2 = 0
  {
    const f = (x: number) => x * x * x - x - 2
    const root = secantMethod(f, 1, 2, tol)
    results.push({
      name: 'secant_cubic',
      result: Math.abs(f(root)) < tol,
    })
  }

  // --- Numerical Integration ---

  // Trapezoid rule: integral of x^2 from 0 to 1 = 1/3
  {
    const f = (x: number) => x * x
    const result = trapezoidRule(f, 0, 1, 1000)
    results.push({
      name: 'trapezoid_x2',
      result: Math.abs(result - 1 / 3) < 1e-4,
    })
  }

  // Simpson's rule: integral of sin(x) from 0 to pi = 2
  {
    const result = simpsonsRule(Math.sin, 0, Math.PI, 100)
    results.push({
      name: 'simpson_sin',
      result: Math.abs(result - 2) < 1e-6,
    })
  }

  // Gauss-Legendre: integral of exp(x) from 0 to 1 = e - 1
  {
    const result = gaussLegendreQuadrature(Math.exp, 0, 1, 5)
    results.push({
      name: 'gauss_legendre_exp',
      result: Math.abs(result - (Math.E - 1)) < 1e-6,
    })
  }

  // Gauss-Legendre: integral of x^3 from 0 to 2 = 4
  {
    const f = (x: number) => x * x * x
    const result = gaussLegendreQuadrature(f, 0, 2, 4)
    results.push({
      name: 'gauss_legendre_x3',
      result: Math.abs(result - 4) < 1e-4,
    })
  }

  // --- Interpolation ---

  // Lagrange: interpolate x^2 through (0,0), (1,1), (2,4)
  {
    const points: [number, number][] = [[0, 0], [1, 1], [2, 4]]
    const val = lagrangeInterpolation(points, 1.5)
    results.push({
      name: 'lagrange_x2',
      result: Math.abs(val - 2.25) < tol,
    })
  }

  // Newton: interpolate x^3 through (-1,-1), (0,0), (1,1), (2,8)
  {
    const points: [number, number][] = [[-1, -1], [0, 0], [1, 1], [2, 8]]
    const val = newtonInterpolation(points, 0.5)
    results.push({
      name: 'newton_interp_x3',
      result: Math.abs(val - 0.125) < tol,
    })
  }

  // Linear interpolation: sin(x) through a few points
  {
    const points: [number, number][] = [[0, 0], [Math.PI / 2, 1], [Math.PI, 0]]
    const val = linearInterpolation(points, Math.PI / 4)
    // Linear interp between (0,0) and (pi/2, 1) at pi/4
    const expected = 0.5
    results.push({
      name: 'linear_interp_sin',
      result: Math.abs(val - expected) < tol,
    })
  }

  // --- Linear Algebra ---

  // LU decomposition: verify A = L * U
  {
    const A = [
      [2, 1, 1],
      [4, 3, 3],
      [8, 7, 9],
    ]
    const { L, U } = lUDecomposition(A)
    let valid = true
    for (let i = 0; i < 3 && valid; i++) {
      for (let j = 0; j < 3 && valid; j++) {
        let sum = 0
        for (let k = 0; k < 3; k++) {
          sum += L[i][k] * U[k][j]
        }
        if (Math.abs(sum - A[i][j]) > tol) valid = false
      }
    }
    results.push({
      name: 'lu_decomposition',
      result: valid,
    })
  }

  // Solve linear system: x + y = 3, x - y = 1 => x=2, y=1
  {
    const A = [[1, 1], [1, -1]]
    const b = [3, 1]
    const x = solveLinearSystem(A, b)
    results.push({
      name: 'solve_linear_2x2',
      result: Math.abs(x[0] - 2) < tol && Math.abs(x[1] - 1) < tol,
    })
  }

  // Solve linear system 3x3
  {
    const A = [
      [1, 2, 3],
      [2, 5, 3],
      [1, 0, 8],
    ]
    const b = [1, 2, 3]
    const x = solveLinearSystem(A, b)
    // Verify Ax = b
    let valid = true
    for (let i = 0; i < 3 && valid; i++) {
      let sum = 0
      for (let j = 0; j < 3; j++) {
        sum += A[i][j] * x[j]
      }
      if (Math.abs(sum - b[i]) > tol) valid = false
    }
    results.push({
      name: 'solve_linear_3x3',
      result: valid,
    })
  }

  // --- ODE Systems ---

  // RK4 system: solve dy1/dt = y2, dy2/dt = -y1 (harmonic oscillator)
  {
    const system = (_t: number, y: number[]) => [y[1], -y[0]]
    const sol = rungeKutta4System(system, [1, 0], 0, 2 * Math.PI, 0.01)
    const finalY = sol[sol.length - 1].y
    // After one full period, y1 should be back near 1, y2 near 0
    results.push({
      name: 'rk4_harmonic_oscillator',
      result: Math.abs(finalY[0] - 1) < 0.01 && Math.abs(finalY[1]) < 0.01,
    })
  }

  // RK4 system: coupled exponential decay
  {
    const system = (_t: number, y: number[]) => [-y[0], -2 * y[1]]
    const sol = rungeKutta4System(system, [1, 1], 0, 1, 0.01)
    const finalY = sol[sol.length - 1].y
    results.push({
      name: 'rk4_coupled_decay',
      result: Math.abs(finalY[0] - Math.exp(-1)) < 0.01 &&
        Math.abs(finalY[1] - Math.exp(-2)) < 0.01,
    })
  }

  return results
}
