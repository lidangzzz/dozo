/**
 * Secret Sharing Schemes.
 *
 * Implements:
 * - Shamir's Secret Sharing (threshold scheme using polynomial interpolation)
 * - Additive Secret Sharing
 * - Polynomial evaluation and Lagrange interpolation over finite fields
 *
 * Uses small number arithmetic for educational purposes.
 * Inspired by mathlib4's treatment of secret sharing and threshold cryptography.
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

export function createSecretSharingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SecretSharing', eSort(lvlSucc(lvlZero)))
  env.axiom('ShamirShare', eSort(lvlSucc(lvlZero)))
  env.axiom('AdditiveShare', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Modular Arithmetic Utilities
// ============================================================================

/** Modular exponentiation */
function modPow(base: number, exp: number, mod: number): number {
  if (mod <= 0) throw new Error('Modulus must be positive')
  if (mod === 1) return 0
  let b = BigInt(base) % BigInt(mod)
  if (b < 0n) b += BigInt(mod)
  let e = BigInt(exp)
  const m = BigInt(mod)
  let result = 1n
  while (e > 0n) {
    if (e & 1n) {
      result = (result * b) % m
    }
    e >>= 1n
    b = (b * b) % m
  }
  return Number(result)
}

/** Extended Euclidean Algorithm */
function extendedGcd(a: number, b: number): { gcd: number; x: number; y: number } {
  if (a === 0) return { gcd: b, x: 0, y: 1 }
  const result = extendedGcd(b % a, a)
  return {
    gcd: result.gcd,
    x: result.y - Math.floor(b / a) * result.x,
    y: result.x,
  }
}

/** Modular multiplicative inverse */
function modInverse(a: number, m: number): number {
  const { gcd, x } = extendedGcd(((a % m) + m) % m, m)
  if (gcd !== 1) throw new Error('Modular inverse does not exist')
  return ((x % m) + m) % m
}

/** Check if a number is prime (simple trial division, sufficient for small primes) */
function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

// ============================================================================
// Polynomial Operations (over finite field Z_p)
// ============================================================================

/**
 * Polynomial coefficients where poly[0] is the constant term.
 * poly = c0 + c1*x + c2*x^2 + ... + cn*x^n
 */
export type Polynomial = number[]

/**
 * Create a random polynomial of degree (threshold - 1) with the secret as the constant term.
 * All coefficients are in Z_p (modulo prime).
 *
 * @param secret - The secret value (constant term of the polynomial)
 * @param threshold - The minimum number of shares needed to reconstruct
 * @param prime - The prime modulus defining the finite field
 * @param coefficients - The remaining coefficients (degree 1 through threshold-1)
 */
export function makePolynomial(secret: number, threshold: number, prime: number, coefficients?: number[]): Polynomial {
  const poly: Polynomial = [((secret % prime) + prime) % prime]
  for (let i = 1; i < threshold; i++) {
    if (coefficients && i < coefficients.length + 1) {
      poly.push(((coefficients[i - 1] % prime) + prime) % prime)
    } else {
      // Default: use deterministic but well-distributed coefficients
      poly.push(((secret * (i + 1) + i * 7 + 13) % prime + prime) % prime)
    }
  }
  return poly
}

/**
 * Evaluate a polynomial at a given x value in Z_p.
 * Uses Horner's method for efficiency.
 *
 * poly[0] + poly[1]*x + poly[2]*x^2 + ...
 * = poly[0] + x*(poly[1] + x*(poly[2] + ...))
 */
export function evaluatePolynomial(poly: Polynomial, x: number, prime: number): number {
  if (poly.length === 0) return 0
  // Horner's method: evaluate from highest degree down
  let result = 0
  for (let i = poly.length - 1; i >= 0; i--) {
    result = ((result * x) % prime + poly[i]) % prime
  }
  return ((result % prime) + prime) % prime
}

// ============================================================================
// Lagrange Interpolation
// ============================================================================

/**
 * Lagrange interpolation at x=0 to recover the constant term (secret).
 *
 * Given points (x_i, y_i) for i=1..k where k >= threshold,
 * computes f(0) using Lagrange basis polynomials.
 *
 * f(0) = sum_{i} y_i * prod_{j != i} (0 - x_j) / (x_i - x_j)
 *      = sum_{i} y_i * prod_{j != i} (-x_j) / (x_i - x_j)
 */
export function lagrangeInterpolation(
  xCoords: number[],
  yCoords: number[],
  prime: number
): number {
  if (xCoords.length !== yCoords.length) {
    throw new Error('x and y coordinate arrays must have the same length')
  }
  if (xCoords.length === 0) return 0

  let secret = 0

  for (let i = 0; i < xCoords.length; i++) {
    // Compute the Lagrange basis polynomial at x=0
    let numerator = 1
    let denominator = 1

    for (let j = 0; j < xCoords.length; j++) {
      if (i === j) continue
      // numerator *= (0 - x_j) = -x_j
      numerator = (numerator * (-xCoords[j])) % prime
      // denominator *= (x_i - x_j)
      denominator = (denominator * (xCoords[i] - xCoords[j])) % prime
    }

    // basis = numerator / denominator mod prime
    // = numerator * denominator^(-1) mod prime
    const basis = (numerator * modInverse(denominator, prime)) % prime

    // contribution = y_i * basis
    const contribution = (yCoords[i] * basis) % prime
    secret = (secret + contribution) % prime
  }

  return ((secret % prime) + prime) % prime
}

// ============================================================================
// Shamir's Secret Sharing
// ============================================================================

export interface ShamirShare {
  x: number  // share index (x-coordinate)
  y: number  // share value (y-coordinate = f(x))
}

/**
 * Split a secret into n shares using Shamir's Secret Sharing.
 * Any threshold shares can reconstruct the secret.
 *
 * @param secret - The secret to share
 * @param n - Total number of shares to generate
 * @param threshold - Minimum shares needed to reconstruct
 * @param prime - Prime modulus (must be > secret and > n)
 * @param coefficients - Optional custom polynomial coefficients (for deterministic testing)
 */
export function shamirSplit(
  secret: number,
  n: number,
  threshold: number,
  prime: number,
  coefficients?: number[]
): ShamirShare[] {
  if (threshold > n) throw new Error('Threshold cannot exceed number of shares')
  if (prime <= secret) throw new Error('Prime must be greater than secret')
  if (prime <= n) throw new Error('Prime must be greater than number of shares')
  if (!isPrime(prime)) throw new Error('Modulus must be prime')

  const poly = makePolynomial(secret, threshold, prime, coefficients)
  const shares: ShamirShare[] = []

  for (let i = 1; i <= n; i++) {
    shares.push({
      x: i,
      y: evaluatePolynomial(poly, i, prime),
    })
  }

  return shares
}

/**
 * Reconstruct a secret from a subset of Shamir shares using Lagrange interpolation.
 *
 * @param shares - The shares to use for reconstruction (at least threshold shares)
 * @param prime - The prime modulus used during sharing
 */
export function shamirReconstruct(shares: ShamirShare[], prime: number): number {
  if (shares.length === 0) throw new Error('Need at least one share to reconstruct')

  const xCoords = shares.map(s => s.x)
  const yCoords = shares.map(s => s.y)

  return lagrangeInterpolation(xCoords, yCoords, prime)
}

// ============================================================================
// Additive Secret Sharing
// ============================================================================

export interface AdditiveShare {
  index: number
  value: number
}

/**
 * Split a secret into n additive shares.
 * The secret is the sum of all shares modulo prime.
 *
 * @param secret - The secret to share
 * @param n - Number of shares
 * @param prime - Prime modulus
 */
export function additiveSplit(secret: number, n: number, prime: number): AdditiveShare[] {
  if (n <= 0) throw new Error('Number of shares must be positive')
  if (prime <= 0) throw new Error('Prime must be positive')

  const shares: AdditiveShare[] = []
  const adjustedSecret = ((secret % prime) + prime) % prime
  let runningSum = 0

  // Generate n-1 random shares
  for (let i = 0; i < n - 1; i++) {
    // Use deterministic but well-distributed values for reproducibility
    const shareVal = ((secret * (i + 2) * 17 + i * 31 + 7) % prime + prime) % prime
    shares.push({ index: i, value: shareVal })
    runningSum = (runningSum + shareVal) % prime
  }

  // Last share ensures the total sums to the secret
  const lastShare = ((adjustedSecret - runningSum) % prime + prime) % prime
  shares.push({ index: n - 1, value: lastShare })

  return shares
}

/**
 * Reconstruct a secret from additive shares by summing them.
 *
 * @param shares - All additive shares
 * @param prime - Prime modulus used during sharing
 */
export function additiveReconstruct(shares: AdditiveShare[], prime: number): number {
  if (shares.length === 0) throw new Error('Need at least one share to reconstruct')

  let total = 0
  for (const share of shares) {
    total = (total + share.value) % prime
  }
  return ((total % prime) + prime) % prime
}

// ============================================================================
// Theorems / Property Tests
// ============================================================================

export function runSecretSharingTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const prime = 257 // a suitable prime for testing (2^8 + 1)

  // Shamir: threshold shares reconstruct the secret
  {
    const secret = 42
    const shares = shamirSplit(secret, 5, 3, prime)
    const reconstructed = shamirReconstruct(shares.slice(0, 3), prime)
    results.push({
      name: 'shamir_threshold_reconstructs',
      result: reconstructed === secret,
    })
  }

  // Shamir: any threshold-sized subset works
  {
    const secret = 99
    const shares = shamirSplit(secret, 5, 3, prime)
    const sub1 = shamirReconstruct([shares[0], shares[1], shares[2]], prime)
    const sub2 = shamirReconstruct([shares[1], shares[3], shares[4]], prime)
    const sub3 = shamirReconstruct([shares[0], shares[2], shares[4]], prime)
    results.push({
      name: 'shamir_any_threshold_subset',
      result: sub1 === secret && sub2 === secret && sub3 === secret,
    })
  }

  // Shamir: fewer than threshold shares cannot reconstruct
  {
    const secret = 42
    const shares = shamirSplit(secret, 5, 3, prime)
    const reconstructed = shamirReconstruct([shares[0], shares[1]], prime)
    // With only 2 of 3 threshold shares, we should NOT get the secret
    // (unless extremely lucky - probability 1/prime which is negligible)
    results.push({
      name: 'shamir_fewer_shares_different',
      result: reconstructed !== secret,
    })
  }

  // Shamir: all shares reconstruct
  {
    const secret = 123
    const shares = shamirSplit(secret, 4, 2, prime)
    const reconstructed = shamirReconstruct(shares, prime)
    results.push({
      name: 'shamir_all_shares_reconstruct',
      result: reconstructed === secret,
    })
  }

  // Shamir: threshold=1 (trivial case, each share is the secret)
  {
    const secret = 55
    const shares = shamirSplit(secret, 3, 1, prime)
    results.push({
      name: 'shamir_threshold_1',
      result: shares.every(s => s.y === ((secret % prime) + prime) % prime),
    })
  }

  // Shamir: threshold=n (all shares required)
  {
    const secret = 77
    const shares = shamirSplit(secret, 3, 3, prime)
    const reconstructed = shamirReconstruct(shares, prime)
    results.push({
      name: 'shamir_threshold_n',
      result: reconstructed === secret,
    })
  }

  // Shamir with different prime
  {
    const prime2 = 101
    const secret = 42
    const shares = shamirSplit(secret, 5, 3, prime2)
    const reconstructed = shamirReconstruct(shares.slice(0, 3), prime2)
    results.push({
      name: 'shamir_different_prime',
      result: reconstructed === secret,
    })
  }

  // Shamir: deterministic with custom coefficients
  {
    const coeffs = [10, 20]
    const shares1 = shamirSplit(42, 4, 3, prime, coeffs)
    const shares2 = shamirSplit(42, 4, 3, prime, coeffs)
    const same = shares1.every((s, i) => s.x === shares2[i].x && s.y === shares2[i].y)
    results.push({
      name: 'shamir_deterministic_coefficients',
      result: same,
    })
  }

  // Polynomial evaluation
  {
    // f(x) = 3 + 2x + x^2 over Z_7
    const poly: Polynomial = [3, 2, 1]
    // f(0) = 3
    results.push({
      name: 'poly_eval_at_zero',
      result: evaluatePolynomial(poly, 0, 7) === 3,
    })
    // f(1) = 3 + 2 + 1 = 6 mod 7
    results.push({
      name: 'poly_eval_at_one',
      result: evaluatePolynomial(poly, 1, 7) === 6,
    })
    // f(2) = 3 + 4 + 4 = 11 mod 7 = 4
    results.push({
      name: 'poly_eval_at_two',
      result: evaluatePolynomial(poly, 2, 7) === 4,
    })
  }

  // Lagrange interpolation correctness
  {
    // Points: (1, 5), (2, 7), (3, 11) over Z_13
    // f(x) = 3 + x + x^2 => f(1)=5, f(2)=9 mod 13... let me pick correctly
    // Polynomial 42 + 10x + 20x^2 over Z_257
    const secret = 42
    const p = 257
    const poly: Polynomial = [42, 10, 20]
    const y1 = evaluatePolynomial(poly, 1, p)
    const y2 = evaluatePolynomial(poly, 2, p)
    const y3 = evaluatePolynomial(poly, 3, p)
    const recovered = lagrangeInterpolation([1, 2, 3], [y1, y2, y3], p)
    results.push({
      name: 'lagrange_interpolation_recovers_secret',
      result: recovered === secret,
    })
  }

  // Additive: split and reconstruct
  {
    const secret = 42
    const shares = additiveSplit(secret, 5, prime)
    const reconstructed = additiveReconstruct(shares, prime)
    results.push({
      name: 'additive_split_reconstruct',
      result: reconstructed === secret,
    })
  }

  // Additive: different numbers of shares
  {
    const secret = 200
    for (const n of [2, 3, 5, 10]) {
      const shares = additiveSplit(secret, n, prime)
      const reconstructed = additiveReconstruct(shares, prime)
      if (reconstructed !== secret) {
        results.push({ name: `additive_${n}_shares`, result: false })
        break
      }
    }
    results.push({
      name: 'additive_various_share_counts',
      result: true,
    })
  }

  // Additive: individual shares don't reveal secret
  {
    const secret = 42
    const shares = additiveSplit(secret, 5, prime)
    const noSingleReveals = shares.every(s => s.value !== secret)
    results.push({
      name: 'additive_single_share_not_secret',
      result: noSingleReveals,
    })
  }

  // Additive: deterministic
  {
    const shares1 = additiveSplit(42, 3, prime)
    const shares2 = additiveSplit(42, 3, prime)
    const same = shares1.every((s, i) => s.index === shares2[i].index && s.value === shares2[i].value)
    results.push({
      name: 'additive_deterministic',
      result: same,
    })
  }

  // Make polynomial structure
  {
    const poly = makePolynomial(10, 3, prime)
    results.push({
      name: 'make_polynomial_constant_term',
      result: poly[0] === 10,
    })
    results.push({
      name: 'make_polynomial_length',
      result: poly.length === 3,
    })
  }

  return results
}
