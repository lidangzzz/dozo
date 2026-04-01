/**
 * Special Functions Advanced: Gamma function, Riemann zeta, Bessel functions, hypergeometric functions
 * Inspired by mathlib4's Analysis.SpecialFunctions.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createSpecialFunctionsAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('GammaFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('ZetaFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('BesselFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('HypergeometricFunction', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Gamma Function
// ============================================================================

/**
 * Gamma function Γ(z) = ∫₀^∞ t^(z-1) e^(-t) dt
 * Computed using Lanczos approximation
 */
export function gamma(z: number): number {
  if (z <= 0 && Number.isInteger(z)) return Infinity // Poles at non-positive integers

  // Lanczos approximation coefficients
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
    1.5056327351493116e-7
  ]

  if (z < 0.5) {
    // Reflection formula: Γ(z)Γ(1-z) = π/sin(πz)
    return Math.PI / (Math.sin(Math.PI * z) * gamma(1 - z))
  }

  z -= 1
  let x = c[0]
  for (let i = 1; i < g + 2; i++) {
    x += c[i] / (z + i)
  }

  const t = z + g + 0.5
  return Math.sqrt(2 * Math.PI) * Math.pow(t, z + 0.5) * Math.exp(-t) * x
}

/**
 * Log gamma function (more stable for large arguments)
 */
export function logGamma(z: number): number {
  if (z <= 0) return Infinity

  // Stirling's approximation for large z
  if (z > 10) {
    return (z - 0.5) * Math.log(z) - z + 0.5 * Math.log(2 * Math.PI) +
           1 / (12 * z) - 1 / (360 * z * z * z)
  }

  return Math.log(gamma(z))
}

/**
 * Factorial n! = Γ(n+1)
 */
export function factorial(n: number): number {
  if (n < 0) return Infinity
  if (Number.isInteger(n)) {
    let result = 1
    for (let i = 2; i <= n; i++) result *= i
    return result
  }
  return gamma(n + 1)
}

/**
 * Beta function B(x, y) = Γ(x)Γ(y)/Γ(x+y)
 */
export function beta(x: number, y: number): number {
  return gamma(x) * gamma(y) / gamma(x + y)
}

/**
 * Incomplete gamma function γ(a, x) = ∫₀^x t^(a-1) e^(-t) dt
 */
export function incompleteGamma(a: number, x: number, terms: number = 100): number {
  if (x < 0) return 0

  // Series expansion for γ(a, x)
  let sum = 0
  let term = 1 / a
  sum += term

  for (let n = 1; n < terms; n++) {
    term *= x / (a + n)
    sum += term
    if (Math.abs(term) < 1e-15) break
  }

  return Math.pow(x, a) * Math.exp(-x) * sum
}

/**
 * Upper incomplete gamma function Γ(a, x) = Γ(a) - γ(a, x)
 */
export function upperIncompleteGamma(a: number, x: number): number {
  return gamma(a) - incompleteGamma(a, x)
}

// ============================================================================
// Digamma and Polygamma
// ============================================================================

/**
 * Digamma function ψ(z) = d/dz ln(Γ(z))
 */
export function digamma(z: number): number {
  if (z <= 0) return Infinity

  // Asymptotic expansion for large z
  if (z > 10) {
    return Math.log(z) - 0.5 / z - 1 / (12 * z * z) + 1 / (120 * z * z * z * z)
  }

  // Recurrence: ψ(z+1) = ψ(z) + 1/z
  let result = 0
  while (z < 10) {
    result -= 1 / z
    z += 1
  }

  return result + Math.log(z) - 0.5 / z - 1 / (12 * z * z)
}

/**
 * Polygamma function ψ^(n)(z) = d^n/dz^n ψ(z)
 */
export function polygamma(n: number, z: number): number {
  if (n === 0) return digamma(z)
  if (z <= 0) return (n % 2 === 0) ? Infinity : -Infinity

  // For n > 0, use asymptotic expansion
  if (z > 10) {
    let result = factorial(n - 1) * Math.pow(z, -n)
    for (let k = 1; k <= 5; k++) {
      const coeff = factorial(n + 2 * k - 1) / (factorial(2 * k) * factorial(k - 1))
      result += coeff * Math.pow(-0.5, k) * Math.pow(z, -n - 2 * k)
    }
    return (n % 2 === 0) ? result : -result
  }

  // Use recurrence
  let result = 0
  let zz = z
  while (zz < 10) {
    result += factorial(n) * Math.pow(zz, -n - 1)
    zz += 1
  }

  const asymptotic = factorial(n - 1) * Math.pow(zz, -n)
  return -result + asymptotic
}

// ============================================================================
// Riemann Zeta Function
// ============================================================================

/**
 * Riemann zeta function ζ(s) = Σₙ n^(-s)
 */
export function zeta(s: number, terms: number = 1000): number {
  if (s <= 1) {
    if (s === 1) return Infinity
    // Analytic continuation for s < 1
    return zetaContinuation(s)
  }

  let sum = 0
  for (let n = 1; n <= terms; n++) {
    sum += Math.pow(n, -s)
  }
  return sum
}

/**
 * Analytic continuation of zeta for s < 1
 */
function zetaContinuation(s: number): number {
  // Use functional equation: ζ(s) = 2^s π^(s-1) sin(πs/2) Γ(1-s) ζ(1-s)
  const oneMinusS = 1 - s
  if (oneMinusS > 1) {
    return Math.pow(2, s) * Math.pow(Math.PI, s - 1) *
           Math.sin(Math.PI * s / 2) * gamma(1 - s) * zeta(oneMinusS, 100)
  }
  return 0
}

/**
 * Dirichlet eta function η(s) = Σₙ (-1)^(n-1) n^(-s)
 */
export function dirichletEta(s: number, terms: number = 1000): number {
  let sum = 0
  for (let n = 1; n <= terms; n++) {
    sum += Math.pow(-1, n - 1) * Math.pow(n, -s)
  }
  return sum
}

/**
 * Hurwitz zeta function ζ(s, q) = Σₙ (n+q)^(-s)
 */
export function hurwitzZeta(s: number, q: number, terms: number = 1000): number {
  if (q <= 0) return Infinity

  let sum = 0
  for (let n = 0; n < terms; n++) {
    sum += Math.pow(n + q, -s)
  }
  return sum
}

// ============================================================================
// Bessel Functions
// ============================================================================

/**
 * Bessel function J_ν(x)
 */
export function besselJ(nu: number, x: number, terms: number = 50): number {
  if (x === 0) {
    return nu === 0 ? 1 : 0
  }

  // Series expansion
  const halfX = x / 2
  let sum = 0
  let term = Math.pow(halfX, nu) / gamma(nu + 1)

  for (let k = 0; k < terms; k++) {
    sum += term
    term *= -halfX * halfX / ((k + 1) * (nu + k + 1))
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

/**
 * Bessel function Y_ν(x) (second kind)
 */
export function besselY(nu: number, x: number): number {
  if (x <= 0) return -Infinity

  // Y_ν(x) = (J_ν(x)cos(νπ) - J_{-ν}(x)) / sin(νπ)
  const jNu = besselJ(nu, x)
  const jMinusNu = besselJ(-nu, x)
  const sinNuPi = Math.sin(nu * Math.PI)

  if (Math.abs(sinNuPi) < 1e-10) {
    // ν is integer, use limit
    return limitBesselY(nu, x)
  }

  return (jNu * Math.cos(nu * Math.PI) - jMinusNu) / sinNuPi
}

/**
 * Limit for Y_n when n is integer
 */
function limitBesselY(n: number, x: number): number {
  // Use asymptotic expansion for integer n
  // Simplified: just return J_n for now
  return besselJ(n, x)
}

/**
 * Modified Bessel function I_ν(x)
 */
export function besselI(nu: number, x: number, terms: number = 50): number {
  if (x === 0) {
    return nu === 0 ? 1 : 0
  }

  const halfX = x / 2
  let sum = 0
  let term = Math.pow(halfX, nu) / gamma(nu + 1)

  for (let k = 0; k < terms; k++) {
    sum += term
    term *= halfX * halfX / ((k + 1) * (nu + k + 1))
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

/**
 * Modified Bessel function K_ν(x)
 */
export function besselK(nu: number, x: number): number {
  if (x <= 0) return Infinity

  // K_ν(x) = π/2 * (I_{-ν}(x) - I_ν(x)) / sin(νπ)
  const sinNuPi = Math.sin(nu * Math.PI)

  if (Math.abs(sinNuPi) < 1e-10) {
    // ν is integer
    const n = Math.round(nu)
    let sum = 0
    for (let k = 0; k < n; k++) {
      sum += factorial(n - k - 1) / (factorial(k) * Math.pow(2, n - 2 * k)) * Math.pow(x, -n + 2 * k)
    }
    return sum * Math.exp(-x) / Math.pow(x, n)
  }

  return Math.PI / 2 * (besselI(-nu, x) - besselI(nu, x)) / sinNuPi
}

// ============================================================================
// Hypergeometric Functions
// ============================================================================

/**
 * Pochhammer symbol (a)_n = a(a+1)...(a+n-1)
 */
export function pochhammer(a: number, n: number): number {
  if (n === 0) return 1
  let result = 1
  for (let k = 0; k < n; k++) {
    result *= a + k
  }
  return result
}

/**
 * Gauss hypergeometric function ₂F₁(a, b; c; z)
 */
export function hypergeometric2F1(a: number, b: number, c: number, z: number, terms: number = 100): number {
  if (Math.abs(z) >= 1) {
    // Use analytic continuation
    if (z >= 1) return Infinity // Divergent
    // For z near -1, use transformation
  }

  let sum = 0
  let term = 1

  for (let n = 0; n < terms; n++) {
    sum += term
    term *= (a + n) * (b + n) * z / ((c + n) * (n + 1))
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

/**
 * Confluent hypergeometric function ₁F₁(a; c; z)
 */
export function hypergeometric1F1(a: number, c: number, z: number, terms: number = 100): number {
  let sum = 0
  let term = 1

  for (let n = 0; n < terms; n++) {
    sum += term
    term *= (a + n) * z / ((c + n) * (n + 1))
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

/**
 * Generalized hypergeometric function pFq
 */
export function hypergeometricPFQ(
  a: number[],
  b: number[],
  z: number,
  terms: number = 100
): number {
  let sum = 0
  let term = 1

  for (let n = 0; n < terms; n++) {
    sum += term

    // Multiply by all (a_i + n)
    for (const ai of a) {
      term *= ai + n
    }

    // Divide by all (b_i + n)
    for (const bi of b) {
      term /= bi + n
    }

    term *= z / (n + 1)
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

// ============================================================================
// Elliptic Integrals
// ============================================================================

/**
 * Complete elliptic integral of the first kind K(k)
 */
export function ellipticK(k: number, terms: number = 50): number {
  if (k === 0) return Math.PI / 2
  if (k >= 1) return Infinity

  // Series expansion
  let sum = Math.PI / 2
  let term = Math.PI / 2

  for (let n = 1; n < terms; n++) {
    // Coefficient involves (2n-1)!! / (2n)!!
    term *= (2 * n - 1) * (2 * n - 1) / (4 * n * n) * k * k
    sum += term
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

/**
 * Complete elliptic integral of the second kind E(k)
 */
export function ellipticE(k: number, terms: number = 50): number {
  if (k === 0) return Math.PI / 2
  if (k >= 1) return 1

  // Series expansion
  let sum = Math.PI / 2
  let term = Math.PI / 2

  for (let n = 1; n < terms; n++) {
    // Coefficient involves (2n-1)!! / (2n)!! * (-1)^n * k^(2n) / (2n-1)
    term *= (2 * n - 1) * (2 * n - 1) / (4 * n * n) * k * k
    sum += term * (1 - 1 / (2 * n))
    if (Math.abs(term) < 1e-15) break
  }

  return sum
}

// ============================================================================
// Theorems
// ============================================================================

export function runSpecialFunctionsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Gamma(1) = 1
  {
    results.push({
      name: 'gamma_1',
      result: Math.abs(gamma(1) - 1) < 1e-10
    })
  }

  // 2. Gamma(n) = (n-1)!
  {
    results.push({
      name: 'gamma_factorial',
      result: Math.abs(gamma(6) - 120) < 1e-10 // 5! = 120
    })
  }

  // 3. Gamma(1/2) = √π
  {
    results.push({
      name: 'gamma_half',
      result: Math.abs(gamma(0.5) - Math.sqrt(Math.PI)) < 1e-6
    })
  }

  // 4. Reflection formula
  {
    const g1 = gamma(0.3)
    const g2 = gamma(0.7)
    const product = g1 * g2
    const expected = Math.PI / Math.sin(0.3 * Math.PI)
    results.push({
      name: 'reflection_formula',
      result: Math.abs(product - expected) < 0.01
    })
  }

  // 5. Beta symmetry
  {
    const b1 = beta(2, 3)
    const b2 = beta(3, 2)
    results.push({
      name: 'beta_symmetry',
      result: Math.abs(b1 - b2) < 1e-10
    })
  }

  // 6. Zeta(2) = π²/6
  {
    const z2 = zeta(2, 10000)
    const expected = Math.PI * Math.PI / 6
    results.push({
      name: 'zeta_2',
      result: Math.abs(z2 - expected) < 0.01
    })
  }

  // 7. Zeta(4) = π⁴/90
  {
    const z4 = zeta(4, 10000)
    const expected = Math.PI * Math.PI * Math.PI * Math.PI / 90
    results.push({
      name: 'zeta_4',
      result: Math.abs(z4 - expected) < 0.01
    })
  }

  // 8. Bessel J_0(0) = 1
  {
    results.push({
      name: 'bessel_J0_zero',
      result: besselJ(0, 0) === 1
    })
  }

  // 9. Bessel J_n(0) = 0 for n > 0
  {
    results.push({
      name: 'bessel_Jn_zero',
      result: besselJ(1, 0) === 0 && besselJ(2, 0) === 0
    })
  }

  // 10. Hypergeometric ₂F₁(1,1;2;z) = -ln(1-z)/z
  {
    const z = 0.3
    const f = hypergeometric2F1(1, 1, 2, z)
    const expected = -Math.log(1 - z) / z
    results.push({
      name: 'hypergeometric_log',
      result: Math.abs(f - expected) < 0.01
    })
  }

  // 11. Pochhammer symbol
  {
    results.push({
      name: 'pochhammer_5_3',
      result: pochhammer(5, 3) === 5 * 6 * 7
    })
  }

  // 12. Elliptic K(0) = π/2
  {
    results.push({
      name: 'elliptic_K_zero',
      result: Math.abs(ellipticK(0) - Math.PI / 2) < 1e-10
    })
  }

  // 13. Elliptic E(0) = π/2
  {
    results.push({
      name: 'elliptic_E_zero',
      result: Math.abs(ellipticE(0) - Math.PI / 2) < 1e-10
    })
  }

  // 14. Digamma ψ(1) = -γ (Euler-Mascheroni)
  {
    const eulerMascheroni = 0.5772156649015329
    results.push({
      name: 'digamma_1',
      result: Math.abs(digamma(1) + eulerMascheroni) < 0.01
    })
  }

  // 15. Factorial
  {
    results.push({
      name: 'factorial_5',
      result: factorial(5) === 120
    })
  }

  // 16. Environment check
  {
    const env = createSpecialFunctionsAdvancedEnv()
    results.push({
      name: 'env_has_Gamma',
      result: env.has('GammaFunction') && env.has('ZetaFunction') && env.has('BesselFunction')
    })
  }

  return results
}
