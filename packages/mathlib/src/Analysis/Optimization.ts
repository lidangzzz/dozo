/**
 * Optimization: Gradient descent, convex optimization, Lagrange multipliers
 * Inspired by mathlib4's Optimization.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createOptimizationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ConvexSet', eSort(lvlSucc(lvlZero)))
  env.axiom('ConvexFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('Optimal', eSort(lvlSucc(lvlZero)))
  return env
}

// Numerical gradient
export function gradient(
  f: (x: number[]) => number,
  x: number[],
  h: number = 1e-6
): number[] {
  return x.map((xi, i) => {
    const xp = [...x]
    const xm = [...x]
    xp[i] = xi + h
    xm[i] = xi - h
    return (f(xp) - f(xm)) / (2 * h)
  })
}

// Numerical Hessian
export function hessian(
  f: (x: number[]) => number,
  x: number[],
  h: number = 1e-5
): number[][] {
  const n = x.length
  const H: number[][] = []
  for (let i = 0; i < n; i++) {
    H[i] = []
    for (let j = 0; j < n; j++) {
      const xpp = [...x]; xpp[i] += h; xpp[j] += h
      const xpm = [...x]; xpm[i] += h; xpm[j] -= h
      const xmp = [...x]; xmp[i] -= h; xmp[j] += h
      const xmm = [...x]; xmm[i] -= h; xmm[j] -= h
      H[i][j] = (f(xpp) - f(xpm) - f(xmp) + f(xmm)) / (4 * h * h)
    }
  }
  return H
}

// Check if a matrix is positive semi-definite
export function isPositiveSemiDefinite(M: number[][]): boolean {
  const n = M.length
  // Check all principal minors are non-negative
  for (let k = 1; k <= n; k++) {
    const det = principalMinorDet(M, k)
    if (det < -1e-8) return false
  }
  return true
}

function principalMinorDet(M: number[][], k: number): number {
  // Compute determinant of k x k leading principal minor
  if (k === 1) return M[0][0]
  if (k === 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0]

  // Use cofactor expansion for small matrices
  const sub: number[][] = []
  for (let i = 0; i < k; i++) {
    sub[i] = []
    for (let j = 0; j < k; j++) {
      sub[i][j] = M[i][j]
    }
  }
  return determinant(sub)
}

function determinant(M: number[][]): number {
  const n = M.length
  if (n === 1) return M[0][0]
  if (n === 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const minor: number[][] = []
    for (let i = 1; i < n; i++) {
      minor.push([...M[i].slice(0, j), ...M[i].slice(j + 1)])
    }
    det += Math.pow(-1, j) * M[0][j] * determinant(minor)
  }
  return det
}

// Check if a function is convex at a point (Hessian is PSD)
export function isConvexAt(
  f: (x: number[]) => number,
  x: number[]
): boolean {
  const H = hessian(f, x)
  return isPositiveSemiDefinite(H)
}

// Gradient descent
export function gradientDescent(
  f: (x: number[]) => number,
  x0: number[],
  learningRate: number = 0.01,
  maxIter: number = 1000,
  tol: number = 1e-8
): { x: number[]; value: number; iterations: number; converged: boolean } {
  let x = [...x0]
  let iter = 0

  for (iter = 0; iter < maxIter; iter++) {
    const grad = gradient(f, x)
    const norm = Math.sqrt(grad.reduce((s, g) => s + g * g, 0))
    if (norm < tol) {
      return { x, value: f(x), iterations: iter, converged: true }
    }
    x = x.map((xi, i) => xi - learningRate * grad[i])
  }

  return { x, value: f(x), iterations: iter, converged: false }
}

// Newton's method for optimization
export function newtonsMethod(
  f: (x: number[]) => number,
  x0: number[],
  maxIter: number = 100,
  tol: number = 1e-10
): { x: number[]; value: number; iterations: number; converged: boolean } {
  let x = [...x0]

  for (let iter = 0; iter < maxIter; iter++) {
    const grad = gradient(f, x)
    const norm = Math.sqrt(grad.reduce((s, g) => s + g * g, 0))
    if (norm < tol) {
      return { x, value: f(x), iterations: iter, converged: true }
    }

    const H = hessian(f, x)
    // Solve H * delta = -grad using simple 2x2 case or Gaussian elimination
    const delta = solveLinearSystem(H, grad.map(g => -g))
    if (delta === null) {
      return { x, value: f(x), iterations: iter, converged: false }
    }
    x = x.map((xi, i) => xi + delta[i])
  }

  return { x, value: f(x), iterations: maxIter, converged: false }
}

// Simple linear system solver using Gaussian elimination
function solveLinearSystem(A: number[][], b: number[]): number[] | null {
  const n = A.length
  // Augmented matrix
  const aug: number[][] = A.map((row, i) => [...row, b[i]])

  for (let col = 0; col < n; col++) {
    // Partial pivoting
    let maxRow = col
    for (let row = col + 1; row < n; row++) {
      if (Math.abs(aug[row][col]) > Math.abs(aug[maxRow][col])) {
        maxRow = row
      }
    }
    ;[aug[col], aug[maxRow]] = [aug[maxRow], aug[col]]

    if (Math.abs(aug[col][col]) < 1e-12) return null

    for (let row = col + 1; row < n; row++) {
      const factor = aug[row][col] / aug[col][col]
      for (let j = col; j <= n; j++) {
        aug[row][j] -= factor * aug[col][j]
      }
    }
  }

  // Back substitution
  const x: number[] = new Array(n).fill(0)
  for (let i = n - 1; i >= 0; i--) {
    x[i] = aug[i][n]
    for (let j = i + 1; j < n; j++) {
      x[i] -= aug[i][j] * x[j]
    }
    x[i] /= aug[i][i]
  }

  return x
}

// Lagrange multipliers (equality constraints)
// Minimize f subject to g(x) = 0
export function lagrangeMultipliers(
  f: (x: number[]) => number,
  constraints: ((x: number[]) => number)[],
  x0: number[],
  maxIter: number = 100,
  tol: number = 1e-8
): { x: number[]; value: number; lambdas: number[]; converged: boolean } {
  const m = constraints.length
  const n = x0.length
  let x = [...x0]
  let lambdas = new Array(m).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    const gradF = gradient(f, x)
    const gradG = constraints.map(g => gradient(g, x))

    // KKT: gradF + sum(lambda_i * gradG_i) = 0
    // g_i(x) = 0
    // Build augmented system
    const size = n + m
    const A: number[][] = Array.from({ length: size }, () => new Array(size).fill(0))
    const b: number[] = new Array(size).fill(0)

    // Hessian of Lagrangian (approximation: just use Hessian of f)
    const Hf = hessian(f, x)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        A[i][j] = Hf[i][j]
      }
    }

    // Constraint Jacobian
    for (let k = 0; k < m; k++) {
      for (let i = 0; i < n; i++) {
        A[i][n + k] = gradG[k][i]
        A[n + k][i] = gradG[k][i]
      }
      b[n + k] = -constraints[k](x)
    }

    for (let i = 0; i < n; i++) {
      b[i] = -gradF[i]
      for (let k = 0; k < m; k++) {
        b[i] -= lambdas[k] * gradG[k][i]
      }
    }

    const delta = solveLinearSystem(A, b)
    if (delta === null) break

    for (let i = 0; i < n; i++) x[i] += delta[i]
    for (let k = 0; k < m; k++) lambdas[k] += delta[n + k]

    const gradNorm = Math.sqrt(b.reduce((s, bi) => s + bi * bi, 0))
    if (gradNorm < tol) {
      return { x, value: f(x), lambdas, converged: true }
    }
  }

  return { x, value: f(x), lambdas, converged: false }
}

// Jensen's inequality: f(sum a_i x_i) <= sum a_i f(x_i) for convex f
export function jensensInequality(
  f: (x: number) => number,
  points: number[],
  weights: number[]
): boolean {
  const weightedSum = points.reduce((s, x, i) => s + weights[i] * x, 0)
  const fOfSum = f(weightedSum)
  const sumOfF = points.reduce((s, x, i) => s + weights[i] * f(x), 0)
  return fOfSum <= sumOfF + 1e-10
}

// Check if f is convex by verifying midpoint convexity
export function isMidpointConvex(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 100
): boolean {
  for (let i = 0; i < n; i++) {
    const x = a + (b - a) * i / n
    const y = a + (b - a) * (i + 1) / n
    const mid = (x + y) / 2
    if (f(mid) > (f(x) + f(y)) / 2 + 1e-10) return false
  }
  return true
}

// KKT conditions check
export function verifyKKT(
  f: (x: number[]) => number,
  inequalityConstraints: ((x: number[]) => number)[],
  x: number[],
  tol: number = 1e-6
): boolean {
  const gradF = gradient(f, x)

  // Stationarity: grad_f + sum mu_i * grad_g_i = 0 (for active constraints)
  // Complementary slackness: mu_i * g_i(x) = 0
  // Primal feasibility: g_i(x) <= 0
  // Dual feasibility: mu_i >= 0

  let combinedGrad = [...gradF]
  for (const g of inequalityConstraints) {
    const gx = g(x)
    if (gx > tol) return false // Primal feasibility violated

    if (Math.abs(gx) < tol) {
      // Active constraint
      const gradG = gradient(g, x)
      combinedGrad = combinedGrad.map((gf, i) => gf + gradG[i])
    }
  }

  const stationarity = Math.sqrt(combinedGrad.reduce((s, g) => s + g * g, 0))
  return stationarity < tol * 10
}

// Theorems
export function runOptimizationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Gradient descent finds minimum of x^2 + y^2
  const result1 = gradientDescent(
    (x: number[]) => x[0] * x[0] + x[1] * x[1],
    [5, 3],
    0.1
  )
  results.push({
    name: 'gd_finds_minimum',
    result: result1.converged &&
      Math.sqrt(result1.x[0] * result1.x[0] + result1.x[1] * result1.x[1]) < 0.01
  })

  // Newton's method for Rosenbrock
  const rosenbrock = (x: number[]) =>
    Math.pow(1 - x[0], 2) + 100 * Math.pow(x[1] - x[0] * x[0], 2)
  const result2 = newtonsMethod(rosenbrock, [0, 0])
  results.push({
    name: 'newton_rosenbrock',
    result: result2.converged &&
      Math.abs(result2.x[0] - 1) < 0.01 &&
      Math.abs(result2.x[1] - 1) < 0.01
  })

  // x^2 is convex
  results.push({
    name: 'x_squared_convex',
    result: isConvexAt((x: number[]) => x[0] * x[0], [1])
  })

  // exp(x) is convex
  results.push({
    name: 'exp_convex',
    result: isConvexAt((x: number[]) => Math.exp(x[0]), [1])
  })

  // Jensen's inequality for x^2
  results.push({
    name: 'jensen_x2',
    result: jensensInequality(
      (x: number) => x * x,
      [1, 3, 5],
      [0.5, 0.3, 0.2]
    )
  })

  // Midpoint convexity of x^2
  results.push({
    name: 'midpoint_convex_x2',
    result: isMidpointConvex((x: number) => x * x, -2, 2)
  })

  // Lagrange multipliers: minimize x^2 + y^2 subject to x + y = 1
  const result3 = lagrangeMultipliers(
    (x: number[]) => x[0] * x[0] + x[1] * x[1],
    [(x: number[]) => x[0] + x[1] - 1],
    [0.5, 0.5]
  )
  results.push({
    name: 'lagrange_equality',
    result: result3.converged &&
      Math.abs(result3.x[0] - 0.5) < 0.05 &&
      Math.abs(result3.x[1] - 0.5) < 0.05
  })

  // Gradient of x^2 at x=3 is approximately 6
  const grad = gradient((x: number[]) => x[0] * x[0], [3])
  results.push({
    name: 'gradient_correct',
    result: Math.abs(grad[0] - 6) < 1e-4
  })

  // Hessian of x^2 + y^2 is identity
  const H = hessian((x: number[]) => x[0] * x[0] + x[1] * x[1], [0, 0])
  results.push({
    name: 'hessian_correct',
    result: Math.abs(H[0][0] - 2) < 1e-4 &&
      Math.abs(H[1][1] - 2) < 1e-4 &&
      Math.abs(H[0][1]) < 1e-4
  })

  // Identity matrix is PSD
  results.push({
    name: 'identity_psd',
    result: isPositiveSemiDefinite([[1, 0], [0, 1]])
  })

  // Negative definite matrix is not PSD
  results.push({
    name: 'negative_not_psd',
    result: !isPositiveSemiDefinite([[-1, 0], [0, -1]])
  })

  return results
}
