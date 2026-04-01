/**
 * Fractional Calculus: Riemann-Liouville integral, Caputo derivative,
 * Grunwald-Letnikov derivative, fractional differential equations,
 * Mittag-Leffler function.
 * Inspired by mathlib4's analysis structures.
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

export function createFractionalCalculusEnv(): Environment {
  const env = Environment.empty()
  env.axiom('FractionalIntegral', eSort(lvlSucc(lvlZero)))
  env.axiom('FractionalDerivative', eSort(lvlSucc(lvlZero)))
  env.axiom('MittagLeffler', eSort(lvlSucc(lvlZero)))
  env.axiom('FractionalODE', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Gamma Function
// ============================================================================

/**
 * Compute the Gamma function using Lanczos approximation.
 * Gamma(z) = integral_0^inf t^(z-1) e^(-t) dt
 */
export function gamma(z: number): number {
  if (z < 0.5) {
    // Reflection formula: Gamma(z) * Gamma(1-z) = pi / sin(pi*z)
    return Math.PI / (Math.sin(Math.PI * z) * gamma(1 - z))
  }

  z -= 1
  const g = 7
  const c = [
    0.99999999999980993,
    676.5203681218851,
    -1259.1392167224028,
    771.32342877765313,
    -176.61502916214059,
    12.507343278686905,
    -0.13857109526572012,
    9.9843695780195716e-6,
    1.5056327351493116e-7,
  ]

  let x = c[0]
  for (let i = 1; i < g + 2; i++) {
    x += c[i] / (z + i)
  }

  const t = z + g + 0.5
  return Math.sqrt(2 * Math.PI) * Math.pow(t, z + 0.5) * Math.exp(-t) * x
}

/**
 * Beta function: B(a, b) = Gamma(a) * Gamma(b) / Gamma(a + b)
 */
export function beta(a: number, b: number): number {
  return gamma(a) * gamma(b) / gamma(a + b)
}

// ============================================================================
// Binomial Coefficient (generalized)
// ============================================================================

/**
 * Generalized binomial coefficient: C(alpha, k) = alpha*(alpha-1)*...*(alpha-k+1) / k!
 */
export function generalizedBinomial(alpha: number, k: number): number {
  if (k === 0) return 1
  let result = 1
  for (let i = 0; i < k; i++) {
    result *= (alpha - i) / (i + 1)
  }
  return result
}

// ============================================================================
// Riemann-Liouville Fractional Integral
// ============================================================================

/**
 * Compute the Riemann-Liouville fractional integral of order alpha:
 * (I^alpha f)(t) = (1/Gamma(alpha)) * integral_0^t (t-s)^(alpha-1) * f(s) ds
 *
 * Uses numerical integration (trapezoidal rule).
 *
 * @param f - The function to integrate
 * @param alpha - Order of integration (must be > 0)
 * @param t - Upper limit of integration
 * @param n - Number of quadrature points
 * @returns The fractional integral value at t
 */
export function riemannLiouvilleIntegral(
  f: (s: number) => number,
  alpha: number,
  t: number,
  n: number = 100
): number {
  if (t <= 0) return 0
  if (alpha <= 0) throw new Error('Alpha must be positive for fractional integral')

  const h = t / n
  const gammaAlpha = gamma(alpha)
  let sum = 0

  // Trapezoidal rule for (t-s)^(alpha-1) * f(s) from 0 to t
  for (let i = 0; i <= n; i++) {
    const s = i * h
    const weight = (i === 0 || i === n) ? 0.5 : 1

    if (s >= t) continue
    const kernel = Math.pow(t - s, alpha - 1)
    sum += weight * kernel * f(s)
  }

  sum *= h / gammaAlpha
  return sum
}

// ============================================================================
// Caputo Fractional Derivative
// ============================================================================

/**
 * Compute the Caputo fractional derivative of order alpha:
 * (D^alpha f)(t) = (1/Gamma(n-alpha)) * integral_0^t (t-s)^(n-alpha-1) * f^(n)(s) ds
 * where n = ceil(alpha).
 *
 * @param f - The function to differentiate
 * @param alpha - Order of differentiation (must be > 0)
 * @param t - The point at which to evaluate
 * @param n - Number of quadrature points
 * @returns The Caputo fractional derivative at t
 */
export function caputoDerivative(
  f: (s: number) => number,
  alpha: number,
  t: number,
  n: number = 100
): number {
  if (alpha <= 0) throw new Error('Alpha must be positive for Caputo derivative')
  if (t <= 0) return 0

  const m = Math.ceil(alpha)
  const beta = m - alpha // 0 <= beta < 1

  // We need the m-th derivative of f
  const fm = (s: number) => numericalNthDerivative(f, s, m, 1e-4)

  // When beta = 0 (integer derivative), just return the m-th derivative
  if (beta < 1e-12) {
    return fm(t)
  }

  // Then D^alpha_C f = I^beta (f^(m))
  return riemannLiouvilleIntegral(fm, beta, t, n)
}

/**
 * Numerical n-th derivative using finite differences.
 */
function numericalNthDerivative(
  f: (x: number) => number,
  x: number,
  n: number,
  h: number = 1e-3
): number {
  if (n === 0) return f(x)
  if (n === 1) {
    return (f(x + h) - f(x - h)) / (2 * h)
  }

  // Use the recursive formula
  // f^(n)(x) ≈ (f^(n-1)(x+h) - f^(n-1)(x-h)) / (2h)
  const dfm = (x2: number) => numericalNthDerivative(f, x2, n - 1, h)
  return (dfm(x + h) - dfm(x - h)) / (2 * h)
}

// ============================================================================
// Grunwald-Letnikov Fractional Derivative
// ============================================================================

/**
 * Compute the Grunwald-Letnikov fractional derivative of order alpha:
 * (D^alpha f)(t) = lim_{h->0} (1/h^alpha) * sum_{k=0}^{N} (-1)^k C(alpha,k) f(t - kh)
 *
 * @param f - The function to differentiate
 * @param alpha - Order of differentiation
 * @param t - The point at which to evaluate
 * @param n - Number of terms (h = t/n)
 * @returns The Grunwald-Letnikov fractional derivative at t
 */
export function grunwaldLetnikovDerivative(
  f: (s: number) => number,
  alpha: number,
  t: number,
  n: number = 100
): number {
  if (t <= 0) return 0

  const h = t / n
  let sum = 0

  for (let k = 0; k <= n; k++) {
    const coeff = generalizedBinomial(alpha, k) * Math.pow(-1, k)
    sum += coeff * f(t - k * h)
  }

  return sum / Math.pow(h, alpha)
}

// ============================================================================
// Mittag-Leffler Function
// ============================================================================

/**
 * Compute the two-parameter Mittag-Leffler function:
 * E_{alpha,beta}(z) = sum_{k=0}^{inf} z^k / Gamma(alpha*k + beta)
 *
 * @param z - The argument
 * @param alpha - First parameter (must be > 0)
 * @param beta - Second parameter (must be > 0)
 * @param terms - Number of series terms
 * @returns E_{alpha,beta}(z)
 */
export function mittagLeffler(
  z: number,
  alpha: number = 1,
  beta: number = 1,
  terms: number = 100
): number {
  if (alpha <= 0) throw new Error('Alpha must be positive')
  if (beta <= 0) throw new Error('Beta must be positive')

  let sum = 0
  let zPower = 1 // z^0 = 1

  for (let k = 0; k < terms; k++) {
    const gammaVal = gamma(alpha * k + beta)
    if (!isFinite(gammaVal) || gammaVal === 0) break

    const term = zPower / gammaVal
    sum += term

    if (!isFinite(sum)) break
    if (Math.abs(term) < 1e-15 * Math.abs(sum)) break

    zPower *= z
  }

  return sum
}

/**
 * One-parameter Mittag-Leffler: E_alpha(z) = E_{alpha,1}(z)
 */
export function mittagLeffler1(z: number, alpha: number = 1, terms: number = 100): number {
  return mittagLeffler(z, alpha, 1, terms)
}

// ============================================================================
// Fractional Differential Equations
// ============================================================================

/**
 * Solve a fractional ODE: D^alpha y(t) = f(t, y(t))
 * using the Grunwald-Letnikov approach (discretization).
 *
 * @param f - Right-hand side function
 * @param alpha - Fractional order (0 < alpha <= 1)
 * @param y0 - Initial condition y(0)
 * @param tRange - Time range [t0, t1]
 * @param n - Number of steps
 * @returns Array of { t, y }
 */
export function solveFractionalODE(
  f: (t: number, y: number) => number,
  alpha: number,
  y0: number,
  tRange: [number, number],
  n: number = 100
): { t: number; y: number }[] {
  const h = (tRange[1] - tRange[0]) / n
  const results: { t: number; y: number }[] = []
  const ys: number[] = [y0]
  let t = tRange[0]

  results.push({ t, y: y0 })

  // Precompute GL weights w_k = (-1)^k * C(alpha, k)
  const w: number[] = [1]
  for (let k = 1; k <= n; k++) {
    w.push(generalizedBinomial(alpha, k) * Math.pow(-1, k))
  }

  for (let i = 1; i <= n; i++) {
    t = tRange[0] + i * h

    // GL scheme: h^{-alpha} * sum_{k=0}^{i} w_k * y_{i-k} = f(t_i, y_i)
    // => y_i = h^alpha * f(t_i, y_{i-1}) - sum_{k=1}^{i} w_k * y_{i-k}

    let sum = 0
    for (let k = 1; k <= i; k++) {
      sum += w[k] * ys[i - k]
    }

    // Use previous y for the RHS (explicit)
    const prevY = ys[i - 1]
    const rhs = f(t, prevY)

    const yi = h ** alpha * rhs - sum
    ys.push(yi)
    results.push({ t, y: yi })
  }

  return results
}

/**
 * Solve a Caputo fractional ODE: D^alpha_C y(t) = f(t, y(t)), y(0) = y0
 * using the predictor-corrector method.
 *
 * @param f - Right-hand side
 * @param alpha - Fractional order (0 < alpha <= 1)
 * @param y0 - Initial condition
 * @param tRange - Time range
 * @param n - Number of steps
 * @returns Array of { t, y }
 */
export function solveCaputoFractionalODE(
  f: (t: number, y: number) => number,
  alpha: number,
  y0: number,
  tRange: [number, number],
  n: number = 100
): { t: number; y: number }[] {
  const h = (tRange[1] - tRange[0]) / n
  const results: { t: number; y: number }[] = []
  const ys: number[] = [y0]
  const ts: number[] = [tRange[0]]

  results.push({ t: tRange[0], y: y0 })

  // Standard weights for the fractional Adams-Bashforth-Moulton method
  // a_j = (j+1)^{1-alpha} - j^{1-alpha}
  const a: number[] = []
  for (let j = 0; j <= n; j++) {
    a.push(Math.pow(j + 1, 1 - alpha) - Math.pow(j, 1 - alpha))
  }

  const hAlphaOverGamma = h ** alpha / gamma(2 - alpha)

  for (let i = 1; i <= n; i++) {
    const ti = tRange[0] + i * h

    // Predictor (Adams-Bashforth)
    let predSum = 0
    for (let j = 0; j < i; j++) {
      predSum += a[i - 1 - j] * f(ts[j], ys[j])
    }
    const yPred = y0 + hAlphaOverGamma * predSum

    // Corrector (Adams-Moulton)
    // Weights: b_0 = 1, b_j = a_{j-1} for j >= 1, plus the new point weight = 1
    let corrSum = f(ti, yPred) // weight for new point = 1
    for (let j = 0; j < i; j++) {
      corrSum += a[i - j] * f(ts[j], ys[j]) // shifted weights
    }
    const yCorr = y0 + hAlphaOverGamma * corrSum

    ys.push(yCorr)
    ts.push(ti)
    results.push({ t: ti, y: yCorr })
  }

  return results
}

// ============================================================================
// Semi-Integral and Semi-Derivative
// ============================================================================

/**
 * Riemann-Liouville semi-integral (alpha = 0.5).
 */
export function semiIntegral(f: (s: number) => number, t: number, n: number = 100): number {
  return riemannLiouvilleIntegral(f, 0.5, t, n)
}

/**
 * Caputo semi-derivative (alpha = 0.5).
 */
export function semiDerivative(f: (s: number) => number, t: number, n: number = 100): number {
  return caputoDerivative(f, 0.5, t, n)
}

// ============================================================================
// Composition Properties
// ============================================================================

/**
 * Verify that I^alpha I^beta f = I^{alpha+beta} f (semigroup property).
 */
export function verifySemigroupProperty(
  f: (s: number) => number,
  alpha: number,
  beta: number,
  t: number
): boolean {
  const lhs = riemannLiouvilleIntegral(
    (s) => riemannLiouvilleIntegral(f, alpha, s),
    beta,
    t,
    50
  )
  const rhs = riemannLiouvilleIntegral(f, alpha + beta, t, 50)

  if (Math.abs(rhs) < 1e-10) return Math.abs(lhs) < 0.1
  return Math.abs(lhs - rhs) / Math.abs(rhs) < 0.15
}

// ============================================================================
// Theorems
// ============================================================================

export function runFractionalCalculusTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Theorem 1: Mittag-Leffler E_{1,1}(z) = e^z
  {
    const z = 1
    const ml = mittagLeffler(z, 1, 1)
    const expZ = Math.exp(z)
    results.push({
      name: 'mittag_leffler_equals_exp',
      result: Math.abs(ml - expZ) < 0.001,
    })
  }

  // Theorem 2: Mittag-Leffler E_{1,1}(0) = 1
  {
    const ml = mittagLeffler(0, 1, 1)
    results.push({
      name: 'mittag_leffler_at_zero',
      result: Math.abs(ml - 1) < 1e-10,
    })
  }

  // Theorem 3: Mittag-Leffler E_{2,1}(-z^2) ≈ cos(z) for small z
  {
    const z = 0.5
    const ml = mittagLeffler(-z * z, 2, 1)
    const cosZ = Math.cos(z)
    results.push({
      name: 'mittag_leffler_cos_relation',
      result: Math.abs(ml - cosZ) < 0.01,
    })
  }

  // Theorem 4: Riemann-Liouville I^1 of constant = t
  {
    const f = (_s: number) => 1
    const result = riemannLiouvilleIntegral(f, 1, 1, 200)
    // I^1 f(t) = integral_0^t 1 ds = t = 1
    results.push({
      name: 'rl_integral_order1_constant',
      result: Math.abs(result - 1) < 0.05,
    })
  }

  // Theorem 5: Riemann-Liouville I^alpha t^n = Gamma(n+1)/Gamma(n+1+alpha) * t^{n+alpha}
  {
    // f(s) = s, alpha = 0.5, t = 1
    // I^0.5 s = Gamma(2)/Gamma(2.5) * 1^1.5 = 1/Gamma(2.5)
    const f = (s: number) => s
    const alpha = 0.5
    const t = 1
    const numerical = riemannLiouvilleIntegral(f, alpha, t, 500)
    const analytical = gamma(2) / gamma(2 + alpha) * Math.pow(t, 1 + alpha)
    results.push({
      name: 'rl_integral_power_function',
      result: Math.abs(numerical - analytical) / Math.abs(analytical) < 0.05,
    })
  }

  // Theorem 6: Grunwald-Letnikov D^1 f = f'(first derivative)
  {
    const f = (s: number) => s * s // f(x) = x^2, f'(x) = 2x
    const t = 2
    const gl = grunwaldLetnikovDerivative(f, 1, t, 200)
    const exact = 2 * t // = 4
    results.push({
      name: 'gl_derivative_order1_quadratic',
      result: Math.abs(gl - exact) / Math.abs(exact) < 0.05,
    })
  }

  // Theorem 7: Caputo D^1 f = f'(first derivative) for f(x) = x^2
  {
    const f = (s: number) => s * s
    const cap = caputoDerivative(f, 1, 2, 200)
    const exact = 4 // 2*2
    results.push({
      name: 'caputo_derivative_order1_quadratic',
      result: Math.abs(cap - exact) / Math.abs(exact) < 0.1,
    })
  }

  // Theorem 8: Gamma function at positive integers
  {
    results.push({
      name: 'gamma_positive_integers',
      result: Math.abs(gamma(1) - 1) < 1e-10 &&
              Math.abs(gamma(2) - 1) < 1e-10 &&
              Math.abs(gamma(3) - 2) < 1e-10 &&
              Math.abs(gamma(4) - 6) < 1e-10 &&
              Math.abs(gamma(5) - 24) < 1e-10,
    })
  }

  // Theorem 9: Gamma(0.5) = sqrt(pi)
  {
    results.push({
      name: 'gamma_half_sqrt_pi',
      result: Math.abs(gamma(0.5) - Math.sqrt(Math.PI)) < 1e-10,
    })
  }

  // Theorem 10: Fractional ODE - D^1 y = -y has solution y = e^{-t}
  {
    const f = (_t: number, y: number) => -y
    const sol = solveFractionalODE(f, 1, 1, [0, 1], 200)
    const finalY = sol[sol.length - 1].y
    const exact = Math.exp(-1)
    results.push({
      name: 'fractional_ode_exponential_decay',
      result: Math.abs(finalY - exact) / Math.abs(exact) < 0.15,
    })
  }

  // Theorem 11: Generalized binomial coefficient
  {
    // C(0.5, 0) = 1, C(0.5, 1) = 0.5, C(0.5, 2) = -0.125
    results.push({
      name: 'generalized_binomial',
      result: Math.abs(generalizedBinomial(0.5, 0) - 1) < 1e-10 &&
              Math.abs(generalizedBinomial(0.5, 1) - 0.5) < 1e-10 &&
              Math.abs(generalizedBinomial(0.5, 2) - (-0.125)) < 1e-10,
    })
  }

  // Theorem 12: Caputo fractional ODE solver
  {
    const f = (_t: number, y: number) => -y
    const sol = solveCaputoFractionalODE(f, 0.9, 1, [0, 1], 200)
    // Should produce a Mittag-Leffler type decay
    results.push({
      name: 'caputo_fractional_ode_decay',
      result: sol[sol.length - 1].y > 0 && sol[sol.length - 1].y < 1,
    })
  }

  return results
}
