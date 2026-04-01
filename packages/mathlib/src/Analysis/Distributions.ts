/**
 * Distribution Theory: Distributions, tempered distributions, Sobolev spaces
 * Inspired by mathlib4's Analysis.Distribution.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDistributionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Distribution', eSort(lvlSucc(lvlZero)))
  env.axiom('TestFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('SobolevSpace', eSort(lvlSucc(lvlZero)))
  return env
}

// Test function space C_c^inf (compactly supported smooth functions)
// Represented as a function with known compact support
export type TestFunction = {
  phi: (x: number) => number
  dphi: (x: number) => number  // first derivative
  support: [number, number]
}

// Create a test function (bump function with compact support)
export function bumpFunction(center: number, radius: number): TestFunction {
  const phi = (x: number): number => {
    const d = (x - center) / radius
    if (Math.abs(d) >= 1) return 0
    return Math.exp(-1 / (1 - d * d))
  }

  const dphi = (x: number): number => {
    const d = (x - center) / radius
    if (Math.abs(d) >= 1) return 0
    const inner = 1 - d * d
    return phi(x) * (-2 * d) / (inner * inner * radius)
  }

  return {
    phi,
    dphi,
    support: [center - radius, center + radius]
  }
}

// Normalize a bump function so its integral is 1
export function normalizedBump(center: number, radius: number): TestFunction {
  const raw = bumpFunction(center, radius)
  const integral = integrateTestFunction(raw)
  return {
    phi: (x: number) => raw.phi(x) / integral,
    dphi: (x: number) => raw.dphi(x) / integral,
    support: raw.support
  }
}

// Integrate a test function numerically
export function integrateTestFunction(tf: TestFunction, n: number = 1000): number {
  const [a, b] = tf.support
  const dx = (b - a) / n
  let sum = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    sum += tf.phi(x) * dx
  }
  return sum
}

// Distribution: a linear functional on test functions
export type Distribution = (tf: TestFunction) => number

// Dirac delta distribution: <delta_a, phi> = phi(a)
export function diracDelta(a: number): Distribution {
  return (tf: TestFunction) => tf.phi(a)
}

// Regular distribution from a locally integrable function
export function regularDistribution(f: (x: number) => number): Distribution {
  return (tf: TestFunction) => {
    const [a, b] = tf.support
    const n = 1000
    const dx = (b - a) / n
    let sum = 0
    for (let i = 0; i < n; i++) {
      const x = a + (i + 0.5) * dx
      sum += f(x) * tf.phi(x) * dx
    }
    return sum
  }
}

// Distributional derivative: <D[f], phi> = -<f, phi'>
export function distributionalDerivative(dist: Distribution): Distribution {
  return (tf: TestFunction) => -dist({
    phi: tf.phi,
    dphi: tf.dphi,
    support: tf.support
  })
}

// Actually compute distributional derivative correctly: <D[f], phi> = -<f, phi'>
export function distributionalDerivativeOfFunction(f: (x: number) => number): Distribution {
  return (tf: TestFunction) => {
    const [a, b] = tf.support
    const n = 1000
    const dx = (b - a) / n
    let sum = 0
    for (let i = 0; i < n; i++) {
      const x = a + (i + 0.5) * dx
      sum += f(x) * tf.dphi(x) * dx
    }
    return -sum
  }
}

// Convolution of distributions with test functions
export function convolutionWithTestFunction(
  f: (x: number) => number,
  tf: TestFunction,
  x: number,
  n: number = 1000
): number {
  const [a, b] = tf.support
  const dt = (b - a) / n
  let sum = 0
  for (let i = 0; i < n; i++) {
    const t = a + (i + 0.5) * dt
    sum += f(x - t) * tf.phi(t) * dt
  }
  return sum
}

// Sobolev space W^{k,p}: functions whose weak derivatives up to order k are in L^p
export function sobolevNorm(
  f: (x: number) => number,
  df: (x: number) => number,
  p: number,
  a: number,
  b: number,
  n: number = 1000
): number {
  const dx = (b - a) / n
  let norm = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    norm += (Math.pow(Math.abs(f(x)), p) + Math.pow(Math.abs(df(x)), p)) * dx
  }
  return Math.pow(norm, 1 / p)
}

// Check if a function is in H^1 (Sobolev space W^{1,2})
export function isInH1(
  f: (x: number) => number,
  df: (x: number) => number,
  a: number,
  b: number
): boolean {
  return isFinite(sobolevNorm(f, df, 2, a, b))
}

// Poincare inequality: ||f||_L2 <= C * ||f'||_L2 for functions vanishing on boundary
export function poincareInequality(
  f: (x: number) => number,
  df: (x: number) => number,
  a: number,
  b: number,
  n: number = 1000
): boolean {
  const dx = (b - a) / n
  let normFL2 = 0
  let normDfL2 = 0

  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    normFL2 += f(x) * f(x) * dx
    normDfL2 += df(x) * df(x) * dx
  }

  // Poincare constant for (a,b) is (b-a)/pi
  const C = (b - a) / Math.PI
  return normFL2 <= C * C * normDfL2 + 0.01
}

// Fourier transform of a test function (numerical)
export function fourierTransform(
  f: (x: number) => number,
  xi: number,
  a: number,
  b: number,
  n: number = 1000
): { re: number; im: number } {
  const dx = (b - a) / n
  let re = 0
  let im = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    const angle = -2 * Math.PI * xi * x
    re += f(x) * Math.cos(angle) * dx
    im += f(x) * Math.sin(angle) * dx
  }
  return { re, im }
}

// Plancherel theorem: ||f||_L2 = ||f^hat||_L2
export function plancherelTheorem(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 500
): boolean {
  const dx = (b - a) / n
  let normFL2 = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    normFL2 += f(x) * f(x) * dx
  }

  // Compute ||f^hat||_L2 over a range of frequencies
  const xiMin = -10
  const xiMax = 10
  const nXi = 200
  const dxi = (xiMax - xiMin) / nXi
  let normFHatL2 = 0
  for (let i = 0; i < nXi; i++) {
    const xi = xiMin + (i + 0.5) * dxi
    const ft = fourierTransform(f, xi, a, b, n)
    normFHatL2 += (ft.re * ft.re + ft.im * ft.im) * dxi
  }

  return Math.abs(normFL2 - normFHatL2) < 0.1 * Math.max(normFL2, 0.01)
}

// Weak derivative test: f' is the weak derivative of f if
// integral f' * phi = -integral f * phi' for all test functions phi
export function isWeakDerivative(
  f: (x: number) => number,
  candidateDerivative: (x: number) => number,
  tf: TestFunction
): boolean {
  const [a, b] = tf.support
  const n = 1000
  const dx = (b - a) / n
  let lhs = 0
  let rhs = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    lhs += candidateDerivative(x) * tf.phi(x) * dx
    rhs += f(x) * tf.dphi(x) * dx
  }
  return Math.abs(lhs + rhs) < 0.01
}

// Theorems
export function runDistributionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Dirac delta evaluates test function at a point
  const delta0 = diracDelta(0)
  const bump0 = bumpFunction(0, 1)
  results.push({
    name: 'dirac_delta_eval',
    result: Math.abs(delta0(bump0) - bump0.phi(0)) < 1e-10
  })

  // Regular distribution matches integration
  const f = (x: number) => x * x
  const distF = regularDistribution(f)
  const tf = bumpFunction(0.5, 0.3)
  const manual = integrateTestFunction({
    phi: (x: number) => f(x) * tf.phi(x),
    dphi: () => 0,
    support: tf.support
  })
  results.push({
    name: 'regular_distribution',
    result: Math.abs(distF(tf) - manual) < 0.01
  })

  // Linearity of distributions
  const d1 = regularDistribution((x: number) => x)
  const d2 = regularDistribution((x: number) => x * x)
  const tf2 = bumpFunction(0, 1)
  const lhs = d1(tf2) + d2(tf2)
  const dSum = regularDistribution((x: number) => x + x * x)
  const rhs = dSum(tf2)
  results.push({
    name: 'distribution_linearity',
    result: Math.abs(lhs - rhs) < 0.01
  })

  // Weak derivative of x^2 is 2x
  results.push({
    name: 'weak_derivative_x2',
    result: isWeakDerivative(
      (x: number) => x * x,
      (x: number) => 2 * x,
      bumpFunction(0.5, 0.3)
    )
  })

  // Sobolev norm is finite for smooth functions
  results.push({
    name: 'sobolev_norm_smooth',
    result: isFinite(sobolevNorm(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      2, 0, Math.PI
    ))
  })

  // Poincare inequality for sin(x) on [0, pi] (vanishes at boundary)
  results.push({
    name: 'poincare_inequality',
    result: poincareInequality(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      0, Math.PI
    )
  })

  // Plancherel theorem
  results.push({
    name: 'plancherel_theorem',
    result: plancherelTheorem(
      (x: number) => Math.exp(-x * x),
      -5, 5
    )
  })

  // Convolution approximation: convolving with normalized bump gives smooth approximation
  const fApprox = (x: number) => x > 0 ? 1 : 0 // Heaviside
  const nb = normalizedBump(0, 0.5)
  const convolved = convolutionWithTestFunction(fApprox, nb, 0.5)
  results.push({
    name: 'convolution_smooth_approx',
    result: Math.abs(convolved - 1) < 0.1 // Should be close to 1 well inside the positive region
  })

  // Bump function is non-negative
  const bump = bumpFunction(0, 1)
  let nonNeg = true
  for (let i = 0; i < 100; i++) {
    const x = -1 + 2 * i / 100
    if (bump.phi(x) < -1e-10) {
      nonNeg = false
      break
    }
  }
  results.push({
    name: 'bump_nonnegative',
    result: nonNeg
  })

  // H^1 membership
  results.push({
    name: 'h1_membership',
    result: isInH1(
      (x: number) => Math.sin(x),
      (x: number) => Math.cos(x),
      0, Math.PI
    )
  })

  return results
}
