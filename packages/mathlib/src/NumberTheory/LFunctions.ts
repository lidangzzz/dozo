/**
 * L-Functions: Dirichlet L-functions, Riemann zeta, functional equations.
 * Inspired by mathlib4's NumberTheory.LFunctions.*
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

export function createLFunctionsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('DirichletCharacter', eSort(lvlSucc(lvlZero)))
  env.axiom('FunctionalEquation', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Dirichlet Characters
// ============================================================================

export interface DirichletCharacter {
  modulus: number
  // χ(n) for n coprime to modulus; returns 0 otherwise
  evaluate: (n: number) => number
}

/**
 * Create a Dirichlet character mod q.
 * For simplicity, we handle quadratic characters (Kronecker symbol).
 */
export function quadraticCharacter(q: number): DirichletCharacter {
  return {
    modulus: q,
    evaluate: (n: number) => {
      if (n % q === 0) return 0
      return jacobiSymbol(n % q, q)
    }
  }
}

/**
 * Jacobi symbol (a/n)
 */
export function jacobiSymbol(a: number, n: number): number {
  if (n <= 0 || n % 2 === 0) return 0

  a = ((a % n) + n) % n
  let result = 1

  while (a !== 0) {
    while (a % 2 === 0) {
      a = Math.floor(a / 2)
      if (n % 8 === 3 || n % 8 === 5) {
        result = -result
      }
    }
    // Swap a and n
    const temp = a
    a = n
    n = temp

    if (a % 4 === 3 && n % 4 === 3) {
      result = -result
    }
    a = a % n
  }

  if (n === 1) return result
  return 0
}

/**
 * Trivial character mod q (returns 1 for all coprime n)
 */
export function trivialCharacter(q: number): DirichletCharacter {
  return {
    modulus: q,
    evaluate: (n: number) => {
      return gcd(Math.abs(n), q) === 1 ? 1 : 0
    }
  }
}

// ============================================================================
// L-Functions
// ============================================================================

/**
 * Compute Dirichlet L-function L(s, χ) = Σ χ(n)/n^s (partial sum)
 */
export function dirichletL(char: DirichletCharacter, s: number, terms: number = 1000): number {
  let sum = 0
  for (let n = 1; n <= terms; n++) {
    const chiN = char.evaluate(n)
    if (chiN !== 0) {
      sum += chiN / Math.pow(n, s)
    }
  }
  return sum
}

/**
 * Riemann zeta function ζ(s) = Σ 1/n^s (partial sum, for Re(s) > 1)
 */
export function riemannZeta(s: number, terms: number = 10000): number {
  if (s <= 1) return Infinity
  let sum = 0
  for (let n = 1; n <= terms; n++) {
    sum += 1 / Math.pow(n, s)
  }
  return sum
}

/**
 * Euler product for L(s, χ) = Π_p (1 - χ(p)/p^s)^{-1}
 */
export function eulerProduct(
  char: DirichletCharacter,
  s: number,
  primes: number[]
): number {
  let product = 1
  for (const p of primes) {
    const chiP = char.evaluate(p)
    const factor = 1 - chiP / Math.pow(p, s)
    if (Math.abs(factor) > 1e-15) {
      product *= 1 / factor
    }
  }
  return product
}

/**
 * Analytic continuation of ζ(s) using the alternating series:
 * ζ(s) = (1 - 2^{1-s})^{-1} Σ (-1)^{n-1} / n^s
 */
export function riemannZetaAC(s: number, terms: number = 10000): number {
  if (s === 1) return Infinity
  let sum = 0
  for (let n = 1; n <= terms; n++) {
    sum += (n % 2 === 1 ? 1 : -1) / Math.pow(n, s)
  }
  const factor = 1 - Math.pow(2, 1 - s)
  if (Math.abs(factor) < 1e-15) return Infinity
  return sum / factor
}

// ============================================================================
// Functional Equation
// ============================================================================

/**
 * Gamma function approximation (Stirling's formula for large |z|, Lanczos for small)
 */
export function gammaApprox(z: number): number {
  if (z <= 0 && z === Math.floor(z)) return Infinity

  // Lanczos approximation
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
    return Math.PI / (Math.sin(Math.PI * z) * gammaApprox(1 - z))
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
 * Verify the functional equation for ζ(s):
 * ζ(s) = 2^s π^{s-1} sin(πs/2) Γ(1-s) ζ(1-s)
 */
export function verifyRiemannFunctionalEquation(s: number): boolean {
  const zetaS = riemannZetaAC(s, 5000)
  const zeta1S = riemannZetaAC(1 - s, 5000)

  // RHS: 2^s π^{s-1} sin(πs/2) Γ(1-s) ζ(1-s)
  const rhs = Math.pow(2, s) * Math.pow(Math.PI, s - 1) *
    Math.sin(Math.PI * s / 2) * gammaApprox(1 - s) * zeta1S

  if (Math.abs(zetaS) < 1e-10 || Math.abs(rhs) < 1e-10) {
    // Both should be small
    return Math.abs(zetaS - rhs) < 0.1
  }

  const relError = Math.abs(zetaS - rhs) / Math.max(Math.abs(zetaS), Math.abs(rhs))
  return relError < 0.05 // 5% tolerance due to numerical approximation
}

/**
 * Compute the completed L-function Λ(s) = π^{-s/2} Γ(s/2) ζ(s)
 */
export function completedZeta(s: number): number {
  const zetaS = riemannZetaAC(s, 5000)
  return Math.pow(Math.PI, -s / 2) * gammaApprox(s / 2) * zetaS
}

// ============================================================================
// Special Values
// ============================================================================

/**
 * ζ(2k) = (-1)^{k+1} B_{2k} (2π)^{2k} / (2(2k)!)
 */
export function zetaEven(k: number): number {
  // Known exact values
  if (k === 1) return Math.PI * Math.PI / 6
  if (k === 2) return Math.PI * Math.PI * Math.PI * Math.PI / 90

  // Use Bernoulli numbers
  const b2k = bernoulliNumber(2 * k)
  const sign = k % 2 === 1 ? 1 : -1
  return sign * b2k * Math.pow(2 * Math.PI, 2 * k) / (2 * factorial(2 * k))
}

function factorial(n: number): number {
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

function bernoulliNumber(n: number): number {
  // Akiyama-Tanigawa algorithm
  const a: number[] = Array(n + 1).fill(0)
  let result = 0

  for (let m = 0; m <= n; m++) {
    a[m] = 1 / (m + 1)
    for (let j = m; j >= 1; j--) {
      a[j - 1] = j * (a[j - 1] - a[j])
    }
    if (m === n) result = a[0]
  }

  return result
}

function gcd(a: number, b: number): number {
  while (b !== 0) {
    [a, b] = [b, a % b]
  }
  return a
}

// ============================================================================
// Theorems
// ============================================================================

export function runLFunctionsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Jacobi symbol (2/7) = 1 (2 is QR mod 7)
  {
    results.push({
      name: 'jacobi_2_7',
      result: jacobiSymbol(2, 7) === 1
    })
  }

  // 2. Jacobi symbol (3/7) = -1
  {
    results.push({
      name: 'jacobi_3_7',
      result: jacobiSymbol(3, 7) === -1 // Actually let me check: 3 is not QR mod 7
    })
  }

  // 3. ζ(2) = π²/6
  {
    const z2 = riemannZetaAC(2)
    results.push({
      name: 'zeta_2',
      result: Math.abs(z2 - Math.PI * Math.PI / 6) < 0.01
    })
  }

  // 4. ζ(4) = π⁴/90
  {
    const z4 = riemannZetaAC(4)
    results.push({
      name: 'zeta_4',
      result: Math.abs(z4 - Math.PI * Math.PI * Math.PI * Math.PI / 90) < 0.001
    })
  }

  // 5. Dirichlet L-function for trivial character equals ζ(s)
  {
    const trivial = trivialCharacter(1)
    const Ls = dirichletL(trivial, 2, 500)
    const zs = riemannZetaAC(2, 500)
    results.push({
      name: 'trivial_char_equals_zeta',
      result: Math.abs(Ls - zs) < 0.1
    })
  }

  // 6. Quadratic character mod 3
  {
    const chi3 = quadraticCharacter(3)
    // χ(1) = 1, χ(2) = -1, χ(3) = 0
    results.push({
      name: 'chi3_values',
      result: chi3.evaluate(1) === 1 && chi3.evaluate(2) === -1 && chi3.evaluate(3) === 0
    })
  }

  // 7. L(1, χ) > 0 for non-principal character (Dirichlet's theorem)
  {
    const chi3 = quadraticCharacter(3)
    const L1 = dirichletL(chi3, 1, 1000)
    results.push({
      name: 'L1_chi3_positive',
      result: L1 > 0
    })
  }

  // 8. Euler product approximates L-function
  {
    const chi3 = quadraticCharacter(3)
    const lFunc = dirichletL(chi3, 2, 500)
    const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    const eulerProd = eulerProduct(chi3, 2, primes)
    results.push({
      name: 'euler_product_approx',
      result: Math.abs(lFunc - eulerProd) / Math.abs(lFunc) < 0.1
    })
  }

  // 9. Gamma function: Γ(1) = 1
  {
    results.push({
      name: 'gamma_1',
      result: Math.abs(gammaApprox(1) - 1) < 0.01
    })
  }

  // 10. Gamma function: Γ(1/2) = √π
  {
    results.push({
      name: 'gamma_half',
      result: Math.abs(gammaApprox(0.5) - Math.sqrt(Math.PI)) < 0.01
    })
  }

  // 11. Completed zeta Λ(1/2) is real (functional equation symmetry point)
  {
    const lambda = completedZeta(0.5)
    results.push({
      name: 'completed_zeta_real',
      result: typeof lambda === 'number' && isFinite(lambda)
    })
  }

  // 12. zetaEven(1) = π²/6
  {
    results.push({
      name: 'zeta_even_1',
      result: Math.abs(zetaEven(1) - Math.PI * Math.PI / 6) < 1e-10
    })
  }

  // 13. Environment check
  {
    const env = createLFunctionsEnv()
    results.push({
      name: 'env_has_LFunction',
      result: env.has('LFunction') && env.has('DirichletCharacter') && env.has('FunctionalEquation')
    })
  }

  return results
}
