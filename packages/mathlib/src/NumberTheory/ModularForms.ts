/**
 * Modular Forms: Eisenstein series, modular discriminant, Dedekind eta,
 * theta functions, modular form spaces, Hecke operators.
 *
 * Inspired by mathlib4's NumberTheory.ModularForms
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createModularFormsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ModularForm', eSort(lvlSucc(lvlZero)))
  env.axiom('EisensteinSeries', eSort(lvlSucc(lvlZero)))
  env.axiom('DedekindEta', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Helper: complex number type (pairs)
// ---------------------------------------------------------------------------

export interface Complex {
  re: number
  im: number
}

function cAdd(a: Complex, b: Complex): Complex {
  return { re: a.re + b.re, im: a.im + b.im }
}

function cMul(a: Complex, b: Complex): Complex {
  return { re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re }
}

function cDiv(a: Complex, b: Complex): Complex {
  const denom = b.re * b.re + b.im * b.im
  return {
    re: (a.re * b.re + a.im * b.im) / denom,
    im: (a.im * b.re - a.re * b.im) / denom,
  }
}

function cExp(z: Complex): Complex {
  const r = Math.exp(z.re)
  return { re: r * Math.cos(z.im), im: r * Math.sin(z.im) }
}

function cPow(base: Complex, exponent: Complex): Complex {
  // base^exp = exp(exp * log(base))
  const r = Math.sqrt(base.re * base.re + base.im * base.im)
  const theta = Math.atan2(base.im, base.re)
  const logR = Math.log(r)
  // exp * (log(r) + i*theta)
  const expReal = exponent.re * logR - exponent.im * theta
  const expImag = exponent.re * theta + exponent.im * logR
  const er = Math.exp(expReal)
  return { re: er * Math.cos(expImag), im: er * Math.sin(expImag) }
}

function cAbs(z: Complex): number {
  return Math.sqrt(z.re * z.re + z.im * z.im)
}

// ---------------------------------------------------------------------------
// q-expansion: q = exp(2*pi*i*tau)
// ---------------------------------------------------------------------------

function qFromTau(tau: Complex): Complex {
  // q = exp(2*pi*i*tau) = exp(2*pi*i*(a+bi)) = exp(-2*pi*b + 2*pi*i*a)
  const exponent: Complex = { re: -2 * Math.PI * tau.im, im: 2 * Math.PI * tau.re }
  return cExp(exponent)
}

// ---------------------------------------------------------------------------
// Eisenstein series
// ---------------------------------------------------------------------------

/**
 * Eisenstein series E_k evaluated via q-expansion.
 * E_k(q) = 1 - (2k/B_k) * sum_{n>=1} sigma_{k-1}(n) * q^n
 *
 * We use the known Bernoulli numbers:
 * B_2 = 1/6, B_4 = -1/30, B_6 = 1/42
 *
 * E_2(q) = 1 - 24*sum sigma_1(n)*q^n
 * E_4(q) = 1 + 240*sum sigma_3(n)*q^n
 * E_6(q) = 1 - 504*sum sigma_5(n)*q^n
 */

/** Sum of divisors function sigma_k(n) = sum_{d|n} d^k */
export function sigma(n: number, k: number): number {
  if (n <= 0) return 0
  let sum = 0
  for (let d = 1; d * d <= n; d++) {
    if (n % d === 0) {
      sum += Math.pow(d, k)
      if (d !== n / d) {
        sum += Math.pow(n / d, k)
      }
    }
  }
  return sum
}

/**
 * Eisenstein series E2 evaluated via q-expansion (quasi-modular).
 * E2(tau) = 1 - 24 * sum_{n>=1} sigma_1(n) * q^n
 */
export function eisensteinE2(tau: Complex, terms: number = 50): Complex {
  const q = qFromTau(tau)
  let sum: Complex = { re: 1, im: 0 }
  let qn: Complex = { re: 1, im: 0 }

  for (let n = 1; n <= terms; n++) {
    qn = cMul(qn, q)
    const s1 = sigma(n, 1)
    sum = cAdd(sum, { re: -24 * s1 * qn.re, im: -24 * s1 * qn.im })
  }
  return sum
}

/**
 * Eisenstein series E4 evaluated via q-expansion.
 * E4(tau) = 1 + 240 * sum_{n>=1} sigma_3(n) * q^n
 */
export function eisensteinE4(tau: Complex, terms: number = 50): Complex {
  const q = qFromTau(tau)
  let sum: Complex = { re: 1, im: 0 }
  let qn: Complex = { re: 1, im: 0 }

  for (let n = 1; n <= terms; n++) {
    qn = cMul(qn, q)
    const s3 = sigma(n, 3)
    sum = cAdd(sum, { re: 240 * s3 * qn.re, im: 240 * s3 * qn.im })
  }
  return sum
}

/**
 * Eisenstein series E6 evaluated via q-expansion.
 * E6(tau) = 1 - 504 * sum_{n>=1} sigma_5(n) * q^n
 */
export function eisensteinE6(tau: Complex, terms: number = 50): Complex {
  const q = qFromTau(tau)
  let sum: Complex = { re: 1, im: 0 }
  let qn: Complex = { re: 1, im: 0 }

  for (let n = 1; n <= terms; n++) {
    qn = cMul(qn, q)
    const s5 = sigma(n, 5)
    sum = cAdd(sum, { re: -504 * s5 * qn.re, im: -504 * s5 * qn.im })
  }
  return sum
}

// ---------------------------------------------------------------------------
// Modular discriminant Delta
// ---------------------------------------------------------------------------

/**
 * Modular discriminant Delta = (E4^3 - E6^2) / 1728.
 * This is a cusp form of weight 12.
 */
export function modularDiscriminant(tau: Complex, terms: number = 50): Complex {
  const E4 = eisensteinE4(tau, terms)
  const E6 = eisensteinE6(tau, terms)
  const E4cubed = cMul(cMul(E4, E4), E4)
  const E6squared = cMul(E6, E6)
  const diff = { re: E4cubed.re - E6squared.re, im: E4cubed.im - E6squared.im }
  return { re: diff.re / 1728, im: diff.im / 1728 }
}

/**
 * Delta via its q-expansion product formula (Ramanujan's tau function).
 * Delta(q) = q * prod_{n>=1} (1 - q^n)^24
 */
export function deltaProductFormula(tau: Complex, terms: number = 50): Complex {
  const q = qFromTau(tau)
  let product: Complex = { re: 1, im: 0 }

  for (let n = 1; n <= terms; n++) {
    const qn = cPow(q, { re: n, im: 0 })
    const factor = { re: 1 - qn.re, im: -qn.im }
    let result = factor
    // Raise to 24th power via repeated squaring
    let base = factor
    for (let p = 1; p < 24; p++) {
      result = cMul(result, factor)
    }
    product = cMul(product, result)
  }

  return cMul(q, product)
}

// ---------------------------------------------------------------------------
// Ramanujan tau function (coefficients of Delta)
// ---------------------------------------------------------------------------

/**
 * Compute the Ramanujan tau function tau(n).
 * Uses the recurrence: tau(n) = 65*tau(n-1) - 1482*tau(n-2) + ...
 * For small n, we compute directly from the multiplicative properties.
 */
export function ramanujanTau(n: number): number {
  if (n === 0) return 0
  if (n === 1) return 1

  // Use q-expansion coefficients via known values and recurrence
  // tau(n) can be computed via:
  // tau(p^a) for prime p, and multiplicative relations
  // For simplicity, we compute via the explicit formula from sigma functions
  // tau(n) = 65*tau(n-1) - ... is not quite right.

  // Direct approach: compute from Delta = q * prod(1-q^n)^24
  // Coefficients of (1-q^n)^24 = sum_{k=0}^{24} C(24,k)(-1)^k q^{nk}
  // Then multiply these together and shift by 1.

  // Simpler: use the identity for small n
  // tau(n) = n^4 * sigma_1(n) + 24 * sum_{a=1}^{n-1} (35*a^4 - 25*a^3 - ... )sigma_1(a)sigma_1(n-a)
  // Actually, let's just compute the coefficients of Delta directly.

  // Build coefficients of Delta = q * prod_{k=1}^{N} (1-q^k)^24
  const N = n
  const coeffs = new Float64Array(n + 1)
  coeffs[0] = 1

  for (let k = 1; k <= N; k++) {
    // Multiply by (1 - q^k)^24 = sum_{j=0}^{24} C(24,j)*(-1)^j * q^{kj}
    const newCoeffs = new Float64Array(n + 1)
    for (let i = 0; i <= n; i++) {
      if (coeffs[i] === 0) continue
      for (let j = 0; j <= 24 && i + k * j <= n; j++) {
        const binom = binomial(24, j)
        const sign = j % 2 === 0 ? 1 : -1
        newCoeffs[i + k * j] += coeffs[i] * sign * binom
      }
    }
    for (let i = 0; i <= n; i++) {
      coeffs[i] = newCoeffs[i]
    }
  }

  // Delta = q * product, so coefficient of q^n is coeffs[n-1]
  return n >= 1 ? Math.round(coeffs[n - 1]) : 0
}

function binomial(n: number, k: number): number {
  if (k < 0 || k > n) return 0
  if (k === 0 || k === n) return 1
  let result = 1
  for (let i = 0; i < k; i++) {
    result = result * (n - i) / (i + 1)
  }
  return Math.round(result)
}

// ---------------------------------------------------------------------------
// Dedekind eta function
// ---------------------------------------------------------------------------

/**
 * Dedekind eta function: eta(tau) = q^{1/24} * prod_{n>=1} (1 - q^n)
 * where q = exp(2*pi*i*tau).
 */
export function dedekindEta(tau: Complex, terms: number = 50): Complex {
  const q = qFromTau(tau)
  let product: Complex = { re: 1, im: 0 }

  for (let n = 1; n <= terms; n++) {
    const qn = cPow(q, { re: n, im: 0 })
    product = cMul(product, { re: 1 - qn.re, im: -qn.im })
  }

  // Multiply by q^{1/24}
  const qTo124 = cPow(q, { re: 1 / 24, im: 0 })
  return cMul(qTo124, product)
}

// ---------------------------------------------------------------------------
// Theta functions
// ---------------------------------------------------------------------------

/**
 * Jacobi theta function theta_3(z, tau) = sum_{n=-inf}^{inf} exp(pi*i*n^2*tau + 2*pi*i*n*z)
 * Computed with finite truncation.
 */
export function theta3(z: Complex, tau: Complex, terms: number = 30): Complex {
  let sum: Complex = { re: 0, im: 0 }
  for (let n = -terms; n <= terms; n++) {
    const nSq = n * n
    const nF = n
    // exp(pi*i*n^2*tau + 2*pi*i*n*z)
    const exponent: Complex = {
      re: -Math.PI * nSq * tau.im - 2 * Math.PI * nF * z.im,
      im: Math.PI * nSq * tau.re + 2 * Math.PI * nF * z.re,
    }
    sum = cAdd(sum, cExp(exponent))
  }
  return sum
}

/**
 * Jacobi theta function theta_2(z, tau) = sum_{n=-inf}^{inf} exp(pi*i*(n+1/2)^2*tau + 2*pi*i*(n+1/2)*z)
 */
export function theta2(z: Complex, tau: Complex, terms: number = 30): Complex {
  let sum: Complex = { re: 0, im: 0 }
  for (let n = -terms; n <= terms; n++) {
    const halfN = n + 0.5
    const halfNSq = halfN * halfN
    const exponent: Complex = {
      re: -Math.PI * halfNSq * tau.im - 2 * Math.PI * halfN * z.im,
      im: Math.PI * halfNSq * tau.re + 2 * Math.PI * halfN * z.re,
    }
    sum = cAdd(sum, cExp(exponent))
  }
  return sum
}

// ---------------------------------------------------------------------------
// Modular form spaces (dimension computation)
// ---------------------------------------------------------------------------

/**
 * Dimension of the space M_k(SL_2(Z)) of modular forms of weight k for SL_2(Z).
 * For even k >= 0: dim M_k = floor(k/12) + 1 if k != 2 (mod 12), floor(k/12) if k = 2 (mod 12)
 * For k < 0 or odd k: dim = 0
 */
export function dimModularForms(k: number): number {
  if (k < 0 || k % 2 !== 0) return 0
  if (k === 0) return 1
  if (k === 2) return 0
  const r = k % 12
  const q = Math.floor(k / 12)
  if (r === 2) return q
  return q + 1
}

/**
 * Dimension of the space S_k(SL_2(Z)) of cusp forms of weight k.
 * dim S_k = dim M_k - 1 for k >= 4 even, 0 otherwise.
 */
export function dimCuspForms(k: number): number {
  if (k < 12) return 0
  return dimModularForms(k) - 1
}

// ---------------------------------------------------------------------------
// Hecke operators
// ---------------------------------------------------------------------------

/**
 * Apply Hecke operator T_p to a q-expansion given as a coefficient array.
 * If f = sum a_n q^n, then T_p(f) = sum b_n q^n where
 * b_n = a_{pn} + p^{k-1} * a_{n/p} (if p | n, else just a_{pn})
 *
 * Returns the new coefficients up to the same number of terms.
 */
export function heckeOperator(coeffs: number[], p: number, k: number): number[] {
  const N = coeffs.length
  const result = new Array(N).fill(0)
  const pk1 = Math.pow(p, k - 1)

  for (let n = 0; n < N; n++) {
    // b_n = a_{p*n} + p^{k-1} * a_{n/p} if p divides n
    const a_pn = p * n < N ? coeffs[p * n] : 0
    let b_n = a_pn
    if (n % p === 0) {
      const a_nOverP = coeffs[Math.floor(n / p)]
      b_n += pk1 * a_nOverP
    }
    result[n] = b_n
  }

  return result
}

/**
 * Verify the multiplicative relation for Hecke operators:
 * T_m T_n = T_{mn} when gcd(m,n) = 1.
 */
export function heckeMultiplicative(coeffs: number[], m: number, n: number, k: number): boolean {
  const Tm = heckeOperator(coeffs, m, k)
  const TnOnTm = heckeOperator(Tm, n, k)
  const Tn = heckeOperator(coeffs, n, k)
  const TmOnTn = heckeOperator(Tn, m, k)
  const Tmn = heckeOperator(coeffs, m * n, k)

  // Check Tm(Tn(f)) == T_{mn}(f) within tolerance
  const tol = 1e-6
  for (let i = 0; i < Math.min(TnOnTm.length, Tmn.length); i++) {
    if (Math.abs(TnOnTm[i] - Tmn[i]) > tol) return false
    if (Math.abs(TmOnTn[i] - Tmn[i]) > tol) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

function e4AtInfinity(): boolean {
  // At tau = i*large, q -> 0, so E4 -> 1
  const tau: Complex = { re: 0, im: 100 }
  const E4 = eisensteinE4(tau, 20)
  return Math.abs(E4.re - 1) < 1e-6 && Math.abs(E4.im) < 1e-6
}

function e6AtInfinity(): boolean {
  const tau: Complex = { re: 0, im: 100 }
  const E6 = eisensteinE6(tau, 20)
  return Math.abs(E6.re - 1) < 1e-6 && Math.abs(E6.im) < 1e-6
}

function deltaVanishesAtInfinity(): boolean {
  // Delta is a cusp form, vanishes at infinity (q -> 0 means Delta -> 0)
  const tau: Complex = { re: 0, im: 100 }
  const delta = modularDiscriminant(tau, 20)
  return Math.abs(delta.re) < 1e-4 && Math.abs(delta.im) < 1e-4
}

function etaProductIdentity(): boolean {
  // Delta = q * prod(1-q^n)^24 = eta^24 (as q-expansions)
  // For tau with large imaginary part, both Delta and eta^24 should be near 0
  // Instead, verify the identity numerically at a moderate tau
  const tau: Complex = { re: 0, im: 1 }
  const delta = modularDiscriminant(tau, 50)
  const eta = dedekindEta(tau, 50)

  // Compute eta^24
  const eta2 = cMul(eta, eta)
  const eta4 = cMul(eta2, eta2)
  const eta8 = cMul(eta4, eta4)
  const eta16 = cMul(eta8, eta8)
  const eta24 = cMul(eta16, eta8)

  // Delta should equal eta^24 (both are q * prod(1-q^n)^24)
  const diff = Math.abs(delta.re - eta24.re) + Math.abs(delta.im - eta24.im)
  const scale = Math.abs(delta.re) + Math.abs(delta.im) + Math.abs(eta24.re) + Math.abs(eta24.im)

  if (scale < 1e-10) return true
  return diff / scale < 0.3
}

function theta3AtOrigin(): boolean {
  // theta_3(0, it) for large t should be close to 1 (only n=0 term matters)
  const z: Complex = { re: 0, im: 0 }
  const tau: Complex = { re: 0, im: 10 }
  const val = theta3(z, tau, 20)
  return Math.abs(val.re - 1) < 1e-6 && Math.abs(val.im) < 1e-6
}

function dimFormulaCorrectness(): boolean {
  // dim M_0 = 1
  if (dimModularForms(0) !== 1) return false
  // dim M_2 = 0
  if (dimModularForms(2) !== 0) return false
  // dim M_4 = 1 (spanned by E4)
  if (dimModularForms(4) !== 1) return false
  // dim M_6 = 1 (spanned by E6)
  if (dimModularForms(6) !== 1) return false
  // dim M_8 = 1 (spanned by E4^2)
  if (dimModularForms(8) !== 1) return false
  // dim M_10 = 1 (spanned by E4*E6)
  if (dimModularForms(10) !== 1) return false
  // dim M_12 = 2 (spanned by E4^3 and Delta)
  if (dimModularForms(12) !== 2) return false
  // dim M_14 = 1
  if (dimModularForms(14) !== 1) return false
  // dim M_24 = 3
  if (dimModularForms(24) !== 3) return false
  return true
}

function cuspFormDimCorrectness(): boolean {
  // dim S_12 = 1 (Delta)
  if (dimCuspForms(12) !== 1) return false
  // dim S_0 = 0
  if (dimCuspForms(0) !== 0) return false
  // dim S_4 = 0
  if (dimCuspForms(4) !== 0) return false
  // dim S_24 = 2
  if (dimCuspForms(24) !== 2) return false
  return true
}

function ramanujanTauValues(): boolean {
  // Known values of the Ramanujan tau function
  if (ramanujanTau(1) !== 1) return false
  if (ramanujanTau(2) !== -24) return false
  if (ramanujanTau(3) !== 252) return false
  if (ramanujanTau(4) !== -1472) return false
  if (ramanujanTau(5) !== 4830) return false
  if (ramanujanTau(6) !== -6048) return false
  if (ramanujanTau(7) !== -16744) return false
  return true
}

function sigmaFunction(): boolean {
  // sigma_1(6) = 1 + 2 + 3 + 6 = 12
  if (sigma(6, 1) !== 12) return false
  // sigma_3(4) = 1 + 8 + 64 = 73 (divisors of 4 are 1, 2, 4)
  if (sigma(4, 3) !== 73) return false
  // sigma_1(1) = 1
  if (sigma(1, 1) !== 1) return false
  // sigma_1(12) = 1+2+3+4+6+12 = 28
  if (sigma(12, 1) !== 28) return false
  return true
}

function heckeOperatorCorrectness(): boolean {
  // Apply T_2 to E4 (weight 4)
  // E4 coefficients: a_0=1, a_1=240, a_2=2160, ...
  const e4Coeffs = [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400]
  const T2 = heckeOperator(e4Coeffs, 2, 4)
  // T_2 on a weight-4 eigenform should give lambda * original
  // E4 is an eigenform: T_2(E4) = 2^3 * 1 + ... hmm
  // Actually T_p(E_k) = (p^{k-1} + 1) * E_k for Eisenstein series (eigenform)
  // T_2(E_4) should give coefficients: (2^3 + 1) * [1, 240, 2160, ...] = 9 * [...]
  // But the Hecke operator acts on the full q-expansion including a_0
  // Let's check: b_0 = a_0 + 2^3 * a_0 = 1 + 8 = 9 (since 0/p = 0 => a_0)
  // Actually b_n = a_{2n} + 2^3 * a_{n/2} if 2|n
  // b_0 = a_0 + 2^3 * a_0 = 1 + 8*1 = 9
  if (T2[0] !== 9) return false
  // b_1 = a_2 = 2160
  if (T2[1] !== 2160) return false
  // b_2 = a_4 + 2^3 * a_1 = 17520 + 8*240 = 17520 + 1920 = 19440
  if (T2[2] !== 17520 + 1920) return false
  return true
}

export function runModularFormsTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'e4_at_infinity', result: e4AtInfinity() },
    { name: 'e6_at_infinity', result: e6AtInfinity() },
    { name: 'delta_vanishes_at_infinity', result: deltaVanishesAtInfinity() },
    { name: 'eta_product_identity', result: etaProductIdentity() },
    { name: 'theta3_at_origin', result: theta3AtOrigin() },
    { name: 'dim_formula_correctness', result: dimFormulaCorrectness() },
    { name: 'cusp_form_dim_correctness', result: cuspFormDimCorrectness() },
    { name: 'ramanujan_tau_values', result: ramanujanTauValues() },
    { name: 'sigma_function', result: sigmaFunction() },
    { name: 'hecke_operator_correctness', result: heckeOperatorCorrectness() },
  ]
}
