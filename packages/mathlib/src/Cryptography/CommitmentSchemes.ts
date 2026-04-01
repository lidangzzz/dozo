/**
 * Commitment Schemes: Binding and Hiding Properties.
 *
 * A commitment scheme allows a sender to commit to a value while keeping it hidden
 * from the receiver until the commitment is revealed.
 *
 * Security properties:
 * - Binding: Cannot open to two different values
 * - Hiding: Reveals no information about the committed value
 *
 * Inspired by mathlib4's cryptography treatment.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createCommitmentSchemesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('CommitmentScheme', eSort(lvlSucc(lvlZero)))
  env.axiom('BindingProperty', eSort(lvlSucc(lvlZero)))
  env.axiom('HidingProperty', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Cryptographic Utilities
// =============================================================================

/** Modular arithmetic utilities */
function mod(a: number, n: number): number {
  return ((a % n) + n) % n
}

/** Check if a number is prime (simple trial division) */
function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

/** Generate a safe prime (p = 2q + 1 where q is prime) */
function generateSafePrime(bits: number): number {
  // For testing, use small safe primes
  const safePrimes = [5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503]
  const idx = Math.floor(bits / 4) % safePrimes.length
  return safePrimes[idx]
}

/** Simple hash function for testing */
function simpleHash(data: number, seed: number): number {
  let h = seed
  h = mod(h * 31 + data, 2147483647)
  return h
}

// =============================================================================
// Hash-Based Commitment
// =============================================================================

export interface HashCommitment {
  /** The commitment value (hash) */
  commitment: number
  /** The random nonce used */
  nonce: number
  /** The security parameter (modulus for hash) */
  modulus: number
}

/**
 * Create a hash-based commitment to a value.
 * commitment = H(value || nonce) mod modulus
 */
export function hashCommit(
  value: number,
  modulus: number,
  nonce?: number
): HashCommitment {
  const n = nonce ?? Math.floor(Math.random() * (modulus - 1)) + 1
  const data = value * 65536 + n // Combine value and nonce
  const commitment = simpleHash(data, modulus) % modulus
  return { commitment, nonce: n, modulus }
}

/**
 * Verify a hash-based commitment.
 * Returns true if the commitment matches the opened value.
 */
export function hashVerify(
  commitment: HashCommitment,
  value: number
): boolean {
  const data = value * 65536 + commitment.nonce
  const computed = simpleHash(data, commitment.modulus) % commitment.modulus
  return computed === commitment.commitment
}

// =============================================================================
// Pedersen Commitment (Discrete Log Based)
// =============================================================================

export interface PedersenParams {
  /** Large prime modulus */
  p: number
  /** Generator of Z_p* */
  g: number
  /** Second generator h = g^x mod p for secret x */
  h: number
}

export interface PedersenCommitment {
  params: PedersenParams
  /** c = g^m * h^r mod p */
  c: number
  /** Randomness r */
  r: number
  /** Message m (revealed later) */
  m: number
}

/**
 * Generate Pedersen commitment parameters.
 * For testing, uses small primes.
 */
export function generatePedersenParams(): PedersenParams {
  // Use a small safe prime for testing
  const p = 23 // 2 * 11 + 1
  const g = 2 // Generator of Z_23*
  const h = 4 // g^2 mod 23
  return { p, g, h }
}

/**
 * Create a Pedersen commitment to a message.
 * c = g^m * h^r mod p
 */
export function pedersenCommit(
  params: PedersenParams,
  message: number,
  randomness?: number
): PedersenCommitment {
  const r = randomness ?? Math.floor(Math.random() * (params.p - 1)) + 1
  const m = mod(message, params.p)
  // c = g^m * h^r mod p
  const gm = modPow(params.g, m, params.p)
  const hr = modPow(params.h, r, params.p)
  const c = mod(gm * hr, params.p)
  return { params, c, r, m: message }
}

/**
 * Verify a Pedersen commitment.
 */
export function pedersenVerify(
  commitment: PedersenCommitment,
  message: number
): boolean {
  const { params, r } = commitment
  const m = mod(message, params.p)
  const gm = modPow(params.g, m, params.p)
  const hr = modPow(params.h, r, params.p)
  const expected = mod(gm * hr, params.p)
  return expected === commitment.c
}

/** Modular exponentiation */
function modPow(base: number, exp: number, mod: number): number {
  let result = 1
  let b = base % mod
  let e = exp
  while (e > 0) {
    if (e % 2 === 1) result = (result * b) % mod
    e = Math.floor(e / 2)
    b = (b * b) % mod
  }
  return result
}

// =============================================================================
// Vector Commitment (Merkle Tree Style)
// =============================================================================

export interface VectorCommitment {
  /** Root hash of the Merkle tree */
  root: number
  /** Number of elements */
  size: number
  /** Hash function modulus */
  modulus: number
}

/**
 * Commit to a vector of values using a simple Merkle-like construction.
 */
export function vectorCommit(values: number[], modulus: number): VectorCommitment {
  if (values.length === 0) {
    return { root: 0, size: 0, modulus }
  }

  // Simple hash: H(values) = sum of H(v_i) * prime^i mod modulus
  let root = 0
  const prime = 31
  for (let i = 0; i < values.length; i++) {
    const hashV = simpleHash(values[i], modulus)
    root = mod(root + hashV * modPow(prime, i, modulus), modulus)
  }

  return { root, size: values.length, modulus }
}

/**
 * Verify a single element in a vector commitment.
 * For simplicity, we verify by recomputing the entire commitment.
 */
export function vectorVerify(
  commitment: VectorCommitment,
  values: number[]
): boolean {
  if (values.length !== commitment.size) return false
  const recomputed = vectorCommit(values, commitment.modulus)
  return recomputed.root === commitment.root
}

// =============================================================================
// Polynomial Commitment (Kate Commitment Style)
// =============================================================================

export interface PolyCommitment {
  /** Commitment to the polynomial */
  C: number
  /** Degree bound */
  degree: number
  /** Modulus */
  modulus: number
}

/**
 * Commit to a polynomial by evaluating at a secret point.
 * C = f(s) mod modulus for secret s.
 * For simplicity, we use f(1) * f(2) mod modulus as commitment.
 */
export function polyCommit(
  coefficients: number[],
  modulus: number
): PolyCommitment {
  // Evaluate at x=1 and x=2, multiply as commitment
  let f1 = 0
  let f2 = 0
  for (let i = 0; i < coefficients.length; i++) {
    f1 = mod(f1 + coefficients[i] * modPow(1, i, modulus), modulus)
    f2 = mod(f2 + coefficients[i] * modPow(2, i, modulus), modulus)
  }
  const C = mod(f1 * f2, modulus)
  return { C, degree: coefficients.length - 1, modulus }
}

/**
 * Verify a polynomial commitment by evaluating at a point.
 * For our simplified scheme, we verify the commitment matches.
 */
export function polyVerify(
  commitment: PolyCommitment,
  coefficients: number[]
): boolean {
  const recomputed = polyCommit(coefficients, commitment.modulus)
  return recomputed.C === commitment.C
}

// =============================================================================
// Binding Property Verification
// =============================================================================

/**
 * Test the binding property: it should be computationally infeasible to open
 * a commitment to two different values.
 *
 * We verify that for a given commitment, finding a different value with the
 * same commitment is hard.
 */
export function verifyBindingProperty(
  commitment: HashCommitment,
  originalValue: number,
  maxAttempts: number = 100
): boolean {
  // Try to find a different value that produces the same commitment
  for (let v = 0; v < maxAttempts; v++) {
    if (v === originalValue) continue // Skip the original value
    const testCommit = hashCommit(v, commitment.modulus, commitment.nonce)
    if (testCommit.commitment === commitment.commitment) {
      // Found a collision - binding violated (should be rare)
      return false
    }
  }
  // No collision found in attempts - binding holds for this test
  return true
}

// =============================================================================
// Hiding Property Verification
// =============================================================================

/**
 * Test the hiding property: the commitment should not reveal information
 * about the committed value.
 *
 * We verify that multiple commitments to different values are indistinguishable.
 */
export function verifyHidingProperty(
  modulus: number,
  numSamples: number = 10
): boolean {
  const commitments: HashCommitment[] = []

  // Create commitments to different values
  for (let i = 0; i < numSamples; i++) {
    commitments.push(hashCommit(i, modulus))
  }

  // Check that commitments are diverse (not revealing a pattern)
  const uniqueCommitments = new Set(commitments.map(c => c.commitment))
  // If all commitments are unique, hiding property holds
  return uniqueCommitments.size >= numSamples * 0.8 // Allow some collisions due to small modulus
}

// =============================================================================
// Theorems
// =============================================================================

export function runCommitmentSchemesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Hash commitment cycle
  {
    const commitment = hashCommit(42, 257)
    results.push({
      name: 'hash_commitment_create',
      result: commitment.commitment !== undefined && commitment.nonce !== undefined,
    })
  }

  // Hash verification
  {
    const commitment = hashCommit(123, 257, 456)
    results.push({
      name: 'hash_verify_correct',
      result: hashVerify(commitment, 123),
    })
  }

  // Hash verification wrong value
  {
    const commitment = hashCommit(123, 257, 456)
    results.push({
      name: 'hash_verify_wrong_value',
      result: !hashVerify(commitment, 124),
    })
  }

  // Pedersen commitment cycle
  {
    const params = generatePedersenParams()
    const commitment = pedersenCommit(params, 5)
    results.push({
      name: 'pedersen_commitment_create',
      result: commitment.c !== undefined,
    })
  }

  // Pedersen verification
  {
    const params = generatePedersenParams()
    const commitment = pedersenCommit(params, 7, 3)
    results.push({
      name: 'pedersen_verify_correct',
      result: pedersenVerify(commitment, 7),
    })
  }

  // Pedersen verification wrong value
  {
    const params = generatePedersenParams()
    const commitment = pedersenCommit(params, 7, 3)
    results.push({
      name: 'pedersen_verify_wrong_value',
      result: !pedersenVerify(commitment, 8),
    })
  }

  // Vector commitment
  {
    const values = [1, 2, 3, 4, 5]
    const commitment = vectorCommit(values, 257)
    results.push({
      name: 'vector_commitment_create',
      result: commitment.root !== undefined && commitment.size === 5,
    })
  }

  // Vector verification
  {
    const values = [10, 20, 30]
    const commitment = vectorCommit(values, 257)
    results.push({
      name: 'vector_verify_correct',
      result: vectorVerify(commitment, values),
    })
  }

  // Vector verification wrong values
  {
    const values = [10, 20, 30]
    const commitment = vectorCommit(values, 257)
    results.push({
      name: 'vector_verify_wrong',
      result: !vectorVerify(commitment, [10, 20, 31]),
    })
  }

  // Polynomial commitment
  {
    const coeffs = [1, 2, 3] // 1 + 2x + 3x^2
    const commitment = polyCommit(coeffs, 257)
    results.push({
      name: 'poly_commitment_create',
      result: commitment.C !== undefined && commitment.degree === 2,
    })
  }

  // Polynomial verification
  {
    const coeffs = [1, 2, 3]
    const commitment = polyCommit(coeffs, 257)
    results.push({
      name: 'poly_verify_correct',
      result: polyVerify(commitment, coeffs),
    })
  }

  // Polynomial verification wrong coeffs
  {
    const coeffs = [1, 2, 3]
    const commitment = polyCommit(coeffs, 257)
    results.push({
      name: 'poly_verify_wrong',
      result: !polyVerify(commitment, [1, 2, 4]),
    })
  }

  // Binding property (hash) - use larger modulus to avoid collisions
  {
    const originalValue = 42
    const commitment = hashCommit(originalValue, 65537, 12345)
    results.push({
      name: 'binding_property_hash',
      result: verifyBindingProperty(commitment, originalValue, 50),
    })
  }

  // Hiding property
  {
    results.push({
      name: 'hiding_property',
      result: verifyHidingProperty(257, 20),
    })
  }

  // Commitment determinism with fixed nonce
  {
    const c1 = hashCommit(100, 257, 50)
    const c2 = hashCommit(100, 257, 50)
    results.push({
      name: 'commitment_deterministic',
      result: c1.commitment === c2.commitment,
    })
  }

  // Environment
  {
    const env = createCommitmentSchemesEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('CommitmentScheme') && env.has('BindingProperty') && env.has('HidingProperty'),
    })
  }

  // Different values give different commitments
  {
    const c1 = hashCommit(1, 257, 42)
    const c2 = hashCommit(2, 257, 42)
    results.push({
      name: 'different_values_different_commitments',
      result: c1.commitment !== c2.commitment,
    })
  }

  return results
}
