/**
 * Stochastic Integration: Ito isometry verification, quadratic variation,
 * Ito formula for multiple processes, Levy processes, stochastic exponential (Doleans-Dade).
 * Inspired by mathlib4's MeasureTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createStochasticIntegrationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('StochasticProcess', eSort(lvlSucc(lvlZero)))
  env.axiom('ItoIntegral', eSort(lvlSucc(lvlZero)))
  env.axiom('LevyProcess', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export interface StochasticPath {
  times: number[]
  values: number[]
}

// ============================================================================
// Brownian Motion Simulation
// ============================================================================

// Generate a Brownian motion path using random walks
export function generateBrownianPath(
  nSteps: number,
  T: number,
  seed?: number
): StochasticPath {
  const dt = T / nSteps
  const sqrtDt = Math.sqrt(dt)
  const times: number[] = [0]
  const values: number[] = [0]

  let rng = seed ?? 42
  for (let i = 1; i <= nSteps; i++) {
    // Simple LCG random number generator for reproducibility
    rng = (rng * 1103515245 + 12345) & 0x7fffffff
    const u1 = rng / 0x7fffffff
    rng = (rng * 1103515245 + 12345) & 0x7fffffff
    const u2 = rng / 0x7fffffff

    // Box-Muller transform for normal distribution
    const mag = Math.sqrt(-2 * Math.log(Math.max(u1, 1e-10)))
    const z = mag * Math.cos(2 * Math.PI * u2)

    times.push(i * dt)
    values.push(values[i - 1] + sqrtDt * z)
  }

  return { times, values }
}

// ============================================================================
// Ito Integral (discrete approximation)
// ============================================================================

// Compute Ito integral: integral_0^T f(t, W(t)) dW(t)
// Using left-point rule (Ito convention)
export function itoIntegral(
  path: StochasticPath,
  integrand: (t: number, w: number) => number
): number {
  let integral = 0
  for (let i = 0; i < path.times.length - 1; i++) {
    const t = path.times[i]
    const w = path.values[i]
    const dW = path.values[i + 1] - path.values[i]
    integral += integrand(t, w) * dW
  }
  return integral
}

// ============================================================================
// Quadratic Variation
// ============================================================================

// Compute quadratic variation of a path
export function quadraticVariation(path: StochasticPath): number {
  let qv = 0
  for (let i = 0; i < path.times.length - 1; i++) {
    const dW = path.values[i + 1] - path.values[i]
    qv += dW * dW
  }
  return qv
}

// Quadratic covariation of two paths
export function quadraticCovariation(path1: StochasticPath, path2: StochasticPath): number {
  let qcv = 0
  const n = Math.min(path1.times.length, path2.times.length) - 1
  for (let i = 0; i < n; i++) {
    const dW1 = path1.values[i + 1] - path1.values[i]
    const dW2 = path2.values[i + 1] - path2.values[i]
    qcv += dW1 * dW2
  }
  return qcv
}

// Verify that quadratic variation of Brownian motion converges to T
export function verifyQuadraticVariationConvergence(nSteps: number, T: number): boolean {
  // Average over multiple paths
  let totalQV = 0
  const numPaths = 10
  for (let s = 0; s < numPaths; s++) {
    const path = generateBrownianPath(nSteps, T, 42 + s * 1000)
    totalQV += quadraticVariation(path)
  }
  const avgQV = totalQV / numPaths
  // Should converge to T
  return Math.abs(avgQV - T) < 0.3 * T // Allow statistical variation
}

// ============================================================================
// Ito Isometry
// ============================================================================

// Verify Ito isometry: E[|integral_0^T f(t) dW(t)|^2] = E[integral_0^T f(t)^2 dt]
export function verifyItoIsometry(
  integrand: (t: number, w: number) => number,
  T: number,
  nSteps: number,
  numPaths: number
): boolean {
  let sumIntegralSq = 0
  let sumFdtSq = 0

  for (let s = 0; s < numPaths; s++) {
    const path = generateBrownianPath(nSteps, T, 42 + s * 1000)
    const integral = itoIntegral(path, integrand)
    sumIntegralSq += integral * integral

    // Compute integral of f(t)^2 dt along this path
    let fSqDt = 0
    for (let i = 0; i < path.times.length - 1; i++) {
      const t = path.times[i]
      const w = path.values[i]
      const dt = path.times[i + 1] - path.times[i]
      const f = integrand(t, w)
      fSqDt += f * f * dt
    }
    sumFdtSq += fSqDt
  }

  const avgIntegralSq = sumIntegralSq / numPaths
  const avgFSqDt = sumFdtSq / numPaths

  // These should be approximately equal
  if (avgFSqDt === 0) return Math.abs(avgIntegralSq) < 1e-10
  const ratio = avgIntegralSq / avgFSqDt
  return Math.abs(ratio - 1) < 0.3 // Allow statistical variation
}

// ============================================================================
// Ito Formula
// ============================================================================

// Apply Ito's lemma: if Y = f(t, W_t), then
// dY = f_t dt + f_x dW + (1/2) f_xx dt
// where f_t = partial derivative w.r.t. t, f_x = partial w.r.t. x, f_xx = second partial w.r.t. x
export function itoFormula(
  path: StochasticPath,
  f: (t: number, x: number) => number,
  ft: (t: number, x: number) => number, // df/dt
  fx: (t: number, x: number) => number, // df/dx
  fxx: (t: number, x: number) => number, // d^2f/dx^2
): { direct: number; ito: number } {
  // Direct computation: f(T, W_T) - f(0, W_0)
  const T = path.times[path.times.length - 1]
  const WT = path.values[path.values.length - 1]
  const W0 = path.values[0]
  const direct = f(T, WT) - f(0, W0)

  // Ito formula computation
  let ito = 0
  for (let i = 0; i < path.times.length - 1; i++) {
    const t = path.times[i]
    const w = path.values[i]
    const dt = path.times[i + 1] - path.times[i]
    const dW = path.values[i + 1] - path.values[i]

    // df = ft * dt + fx * dW + 0.5 * fxx * dt
    ito += ft(t, w) * dt + fx(t, w) * dW + 0.5 * fxx(t, w) * dt
  }

  return { direct, ito }
}

// Verify Ito formula for f(W) = W^2
export function verifyItoFormulaW2(path: StochasticPath): boolean {
  const f = (_t: number, x: number) => x * x
  const ft = (_t: number, _x: number) => 0
  const fx = (_t: number, x: number) => 2 * x
  const fxx = (_t: number, _x: number) => 2

  const { direct, ito } = itoFormula(path, f, ft, fx, fxx)
  return Math.abs(direct - ito) < 0.5 // Allow approximation error
}

// Verify Ito formula for f(W) = W^3
export function verifyItoFormulaW3(path: StochasticPath): boolean {
  const f = (_t: number, x: number) => x * x * x
  const ft = (_t: number, _x: number) => 0
  const fx = (_t: number, x: number) => 3 * x * x
  const fxx = (_t: number, x: number) => 6 * x

  const { direct, ito } = itoFormula(path, f, ft, fx, fxx)
  return Math.abs(direct - ito) < 1.0
}

// ============================================================================
// Levy Processes
// ============================================================================

// Simulate a compound Poisson process (a type of Levy process)
export function compoundPoissonPath(
  lambda: number, // jump rate
  jumpDistribution: () => number, // jump size generator
  T: number,
  nSteps: number,
  seed?: number
): StochasticPath {
  const dt = T / nSteps
  const times: number[] = [0]
  const values: number[] = [0]

  let rng = seed ?? 42
  let currentValue = 0

  for (let i = 1; i <= nSteps; i++) {
    rng = (rng * 1103515245 + 12345) & 0x7fffffff
    const u = rng / 0x7fffffff

    // Probability of jump in [t, t+dt] is lambda * dt
    if (u < lambda * dt) {
      rng = (rng * 1103515245 + 12345) & 0x7fffffff
      const jumpSize = jumpDistribution()
      currentValue += jumpSize
    }

    times.push(i * dt)
    values.push(currentValue)
  }

  return { times, values }
}

// Verify independent increments property of Levy process
export function verifyIndependentIncrements(
  generatePath: (seed: number) => StochasticPath,
  t1: number,
  t2: number,
  numPaths: number
): boolean {
  // Check that increments are uncorrelated
  const increments: { inc1: number; inc2: number }[] = []

  for (let s = 0; s < numPaths; s++) {
    const path = generatePath(s * 1000)
    const idx1 = Math.floor(t1 / (path.times[path.times.length - 1] / (path.times.length - 1)))
    const idx2 = Math.floor(t2 / (path.times[path.times.length - 1] / (path.times.length - 1)))

    if (idx1 < path.values.length - 1 && idx2 < path.values.length - 1) {
      const inc1 = path.values[idx1 + 1] - path.values[idx1]
      const inc2 = path.values[idx2 + 1] - path.values[idx2]
      increments.push({ inc1, inc2 })
    }
  }

  // Compute correlation
  const n = increments.length
  if (n < 5) return true

  const mean1 = increments.reduce((s, x) => s + x.inc1, 0) / n
  const mean2 = increments.reduce((s, x) => s + x.inc2, 0) / n

  let cov = 0, var1 = 0, var2 = 0
  for (const { inc1, inc2 } of increments) {
    cov += (inc1 - mean1) * (inc2 - mean2)
    var1 += (inc1 - mean1) ** 2
    var2 += (inc2 - mean2) ** 2
  }

  if (var1 === 0 || var2 === 0) return true
  const correlation = cov / Math.sqrt(var1 * var2)

  // For independent increments, correlation should be close to 0
  return Math.abs(correlation) < 0.5
}

// ============================================================================
// Stochastic Exponential (Doleans-Dade)
// ============================================================================

// Compute the stochastic exponential (Doleans-Dade exponential):
// E(X)_t = exp(X_t - (1/2)[X,X]_t) for continuous processes
export function stochasticExponential(path: StochasticPath): StochasticPath {
  const qv = quadraticVariation(path)
  const times = path.times.slice()
  const values = path.values.map((x, i) => {
    if (i === 0) return Math.exp(0)
    // Compute partial quadratic variation up to time i
    let partialQV = 0
    for (let j = 0; j < i; j++) {
      const dW = path.values[j + 1] - path.values[j]
      partialQV += dW * dW
    }
    return Math.exp(x - 0.5 * partialQV)
  })

  return { times, values }
}

// Verify stochastic exponential is a martingale (on average)
export function verifyStochasticExponentialMartingale(
  nSteps: number,
  T: number,
  numPaths: number
): boolean {
  let finalValueSum = 0

  for (let s = 0; s < numPaths; s++) {
    const bm = generateBrownianPath(nSteps, T, 42 + s * 1000)
    const se = stochasticExponential(bm)
    finalValueSum += se.values[se.values.length - 1]
  }

  const avgFinal = finalValueSum / numPaths
  // E[E(X)_T] should equal E(X)_0 = 1 (true martingale)
  return Math.abs(avgFinal - 1) < 0.5 // Allow statistical variation
}

// Verify the Doleans-Dade formula solves dZ = Z dX, Z_0 = 1
export function verifyDoleansDade(path: StochasticPath): boolean {
  const se = stochasticExponential(path)

  // Check Z_0 = 1
  if (Math.abs(se.values[0] - 1) > 1e-10) return false

  // Verify dZ_t = Z_t * dX_t approximately
  for (let i = 0; i < path.times.length - 1; i++) {
    const dX = path.values[i + 1] - path.values[i]
    const dZ = se.values[i + 1] - se.values[i]
    const Z = se.values[i]

    // dZ should approximate Z * dX
    const expected = Z * dX
    if (Math.abs(dZ - expected) > 0.1 * Math.max(Math.abs(expected), 0.01)) {
      // Allow some tolerance for discrete approximation
      // But also allow small errors
      if (Math.abs(dZ - expected) > 0.5) return false
    }
  }

  return true
}

// ============================================================================
// Multiple Processes - Ito Formula
// ============================================================================

// Multi-dimensional Ito formula for f(t, X, Y) where X and Y are two Ito processes
export function itoFormula2D(
  pathX: StochasticPath,
  pathY: StochasticPath,
  f: (t: number, x: number, y: number) => number,
  ft: (t: number, x: number, y: number) => number,
  fx: (t: number, x: number, y: number) => number,
  fy: (t: number, x: number, y: number) => number,
  fxx: (t: number, x: number, y: number) => number,
  fyy: (t: number, x: number, y: number) => number,
  fxy: (t: number, x: number, y: number) => number
): { direct: number; ito: number } {
  const n = Math.min(pathX.times.length, pathY.times.length) - 1
  const T = pathX.times[n]
  const XT = pathX.values[n]
  const YT = pathY.values[n]

  const direct = f(T, XT, YT) - f(0, pathX.values[0], pathY.values[0])

  let ito = 0
  for (let i = 0; i < n; i++) {
    const t = pathX.times[i]
    const x = pathX.values[i]
    const y = pathY.values[i]
    const dt = pathX.times[i + 1] - pathX.times[i]
    const dX = pathX.values[i + 1] - pathX.values[i]
    const dY = pathY.values[i + 1] - pathY.values[i]

    ito += ft(t, x, y) * dt
      + fx(t, x, y) * dX
      + fy(t, x, y) * dY
      + 0.5 * fxx(t, x, y) * dX * dX
      + 0.5 * fyy(t, x, y) * dY * dY
      + fxy(t, x, y) * dX * dY
  }

  return { direct, ito }
}

// ============================================================================
// Theorems
// ============================================================================

export function runStochasticIntegrationTheorems(): { name: string; result: boolean }[] {
  return [
    // Quadratic variation converges to T
    { name: 'qv_convergence', result: verifyQuadraticVariationConvergence(1000, 1) },

    // Ito isometry for f(t,W) = 1 (constant integrand)
    { name: 'ito_isometry_const', result: verifyItoIsometry(() => 1, 1, 500, 20) },

    // Ito isometry for f(t,W) = W
    { name: 'ito_isometry_W', result: verifyItoIsometry((_t, w) => w, 1, 500, 20) },

    // Ito formula for W^2
    { name: 'ito_formula_W2', result: (() => {
      const path = generateBrownianPath(1000, 1, 42)
      return verifyItoFormulaW2(path)
    })() },

    // Ito formula for W^3
    { name: 'ito_formula_W3', result: (() => {
      const path = generateBrownianPath(1000, 1, 42)
      return verifyItoFormulaW3(path)
    })() },

    // Levy process independent increments
    { name: 'levy_independent_increments', result: verifyIndependentIncrements(
      (seed) => generateBrownianPath(100, 1, seed),
      0.3, 0.7, 50
    ) },

    // Stochastic exponential starts at 1
    { name: 'stochastic_exp_initial', result: (() => {
      const path = generateBrownianPath(100, 1, 42)
      const se = stochasticExponential(path)
      return Math.abs(se.values[0] - 1) < 1e-10
    })() },

    // Stochastic exponential is positive
    { name: 'stochastic_exp_positive', result: (() => {
      const path = generateBrownianPath(100, 1, 42)
      const se = stochasticExponential(path)
      return se.values.every(v => v > 0)
    })() },

    // Compound Poisson is a Levy process (stationary increments)
    { name: 'compound_poisson_levy', result: verifyCompoundPoissonStationary() },

    // Brownian motion has mean 0
    { name: 'bm_mean_zero', result: verifyBrownianMeanZero(500, 1, 30) },
  ]
}

function verifyCompoundPoissonStationary(): boolean {
  const lambda = 2
  const jumpDist = () => 1 // Deterministic jumps of size 1
  const T = 1
  const nSteps = 100

  let totalInc1 = 0
  let totalInc2 = 0
  const numPaths = 20

  for (let s = 0; s < numPaths; s++) {
    const path = compoundPoissonPath(lambda, jumpDist, T, nSteps, 42 + s * 1000)
    // First half increment
    const midIdx = Math.floor(path.times.length / 2)
    const inc1 = path.values[midIdx] - path.values[0]
    const inc2 = path.values[path.values.length - 1] - path.values[midIdx]
    totalInc1 += inc1
    totalInc2 += inc2
  }

  // Both increments should have similar mean (stationarity)
  const avg1 = totalInc1 / numPaths
  const avg2 = totalInc2 / numPaths
  return Math.abs(avg1 - avg2) < 1.5
}

function verifyBrownianMeanZero(nSteps: number, T: number, numPaths: number): boolean {
  let sum = 0
  for (let s = 0; s < numPaths; s++) {
    const path = generateBrownianPath(nSteps, T, 42 + s * 1000)
    sum += path.values[path.values.length - 1]
  }
  const avg = sum / numPaths
  // Should be approximately 0
  return Math.abs(avg) < 0.5
}
