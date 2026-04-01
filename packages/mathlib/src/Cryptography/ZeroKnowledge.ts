/**
 * Zero-Knowledge Proofs module.
 *
 * Implements:
 * - Fiat-Shamir heuristic (non-interactive zero-knowledge)
 * - Schnorr protocol (identification protocol with simulator)
 * - Commitment schemes (Pedersen commitments)
 * - Interactive proof systems (Sigma protocols)
 * - ZK-SNARK basics (polynomial commitments via KZG-style)
 *
 * Inspired by mathlib4's Cryptography and formal verification of ZK protocols.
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

export function createZeroKnowledgeEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ZeroKnowledge', eSort(lvlSucc(lvlZero)))
  env.axiom('CommitmentScheme', eSort(lvlSucc(lvlZero)))
  env.axiom('SigmaProtocol', eSort(lvlSucc(lvlZero)))
  env.axiom('PolynomialCommitment', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Hash function (deterministic, for Fiat-Shamir)
// ============================================================================

/** Simple deterministic hash for Fiat-Shamir heuristic */
function fiatShamirHash(...inputs: bigint[]): bigint {
  let h = 0x6a09e667bb67ae85n
  for (const x of inputs) {
    h = ((h ^ x) * 0x100000001b3n) & 0xFFFFFFFFFFFFFFFFn
  }
  return h
}

// ============================================================================
// Schnorr Protocol
// ============================================================================

/**
 * Schnorr protocol parameters: cyclic group of prime order q,
 * embedded in Z_p* via generator g with ord(g) = q.
 */
export interface SchnorrParams {
  p: bigint  // prime modulus
  g: bigint  // generator of subgroup of order q
  q: bigint  // order of g (prime)
}

/** Schnorr proof: commitment (r = g^k mod p), challenge e, response s */
export interface SchnorrProof {
  r: bigint  // commitment
  e: bigint  // challenge
  s: bigint  // response
}

/**
 * Schnorr protocol prover: given secret x, public key y = g^x mod p,
 * produce a proof of knowledge of x using Fiat-Shamir heuristic.
 */
export function schnorrProve(
  params: SchnorrParams,
  secret: bigint,
  nonce: bigint
): SchnorrProof {
  const { p, g, q } = params
  // Commitment: r = g^k mod p
  const r = modPow(g, nonce, p)
  // Public key: y = g^x mod p
  const y = modPow(g, secret, p)
  // Fiat-Shamir challenge: e = H(g, y, r) mod q
  const e = fiatShamirHash(g, y, r) % q
  // Response: s = k + e * x mod q
  const s = ((nonce % q) + (e * secret % q)) % q
  return { r, e, s }
}

/**
 * Schnorr protocol verifier: check that g^s = r * y^e mod p.
 */
export function schnorrVerify(
  params: SchnorrParams,
  publicKey: bigint,
  proof: SchnorrProof
): boolean {
  const { p, g } = params
  const { r, e, s } = proof
  const lhs = modPow(g, s, p)
  const rhs = (r * modPow(publicKey, e, p)) % p
  return lhs === rhs
}

/**
 * Schnorr simulator: produces a valid-looking proof without knowing the secret.
 * Demonstrates the zero-knowledge property (simulator produces indistinguishable transcripts).
 */
export function schnorrSimulate(
  params: SchnorrParams,
  publicKey: bigint,
  challengeOverride: bigint
): SchnorrProof {
  const { p, g, q } = params
  const s = 987654321n % q
  const eVal = challengeOverride % q
  // r = g^s * y^{-e} mod p
  const yInvE = modPow(publicKey, q - eVal, p)
  const r = (modPow(g, s, p) * yInvE) % p
  return { r, e: eVal, s }
}

// ============================================================================
// Commitment Schemes (Pedersen)
// ============================================================================

/**
 * Pedersen commitment: C = g^value * h^randomness mod p
 * Computationally binding, information-theoretically hiding.
 */
export function pedersenCommit(
  params: SchnorrParams,
  h: bigint,
  value: bigint,
  randomness: bigint
): bigint {
  const { p, g } = params
  const gValue = modPow(g, value, p)
  const hRand = modPow(h, randomness, p)
  return (gValue * hRand) % p
}

/**
 * Verify a Pedersen commitment opening.
 */
export function pedersenVerify(
  params: SchnorrParams,
  h: bigint,
  commitment: bigint,
  value: bigint,
  randomness: bigint
): boolean {
  return commitment === pedersenCommit(params, h, value, randomness)
}

/**
 * Check the homomorphic property of Pedersen commitments:
 * C(a+b, r1+r2) = C(a, r1) * C(b, r2) mod p
 */
export function pedersenHomomorphic(
  params: SchnorrParams,
  h: bigint,
  a: bigint,
  b: bigint,
  r1: bigint,
  r2: bigint
): boolean {
  const c1 = pedersenCommit(params, h, a, r1)
  const c2 = pedersenCommit(params, h, b, r2)
  const cSum = pedersenCommit(params, h, a + b, r1 + r2)
  const product = (c1 * c2) % params.p
  return cSum === product
}

// ============================================================================
// Interactive Proof Systems (Sigma Protocol)
// ============================================================================

/** Sigma protocol transcript: commitment, challenge, response */
export interface SigmaTranscript {
  commitment: bigint
  challenge: bigint
  response: bigint
}

/**
 * Generic Sigma protocol for discrete log knowledge.
 * Prover knows x such that y = g^x mod p.
 */
export function sigmaProve(
  params: SchnorrParams,
  secret: bigint,
  nonce: bigint,
  challenge: bigint
): SigmaTranscript {
  const { p, g, q } = params
  const commitment = modPow(g, nonce, p)
  const response = ((nonce % q) + (challenge * secret % q)) % q
  return { commitment, challenge, response }
}

/**
 * Verify a Sigma protocol transcript.
 */
export function sigmaVerify(
  params: SchnorrParams,
  publicKey: bigint,
  transcript: SigmaTranscript
): boolean {
  const { p, g } = params
  const { commitment, challenge, response } = transcript
  const lhs = modPow(g, response, p)
  const rhs = (commitment * modPow(publicKey, challenge, p)) % p
  return lhs === rhs
}

/**
 * Special soundness: given two accepting transcripts with the same commitment
 * but different challenges, extract the witness.
 */
export function sigmaExtractWitness(
  params: SchnorrParams,
  t1: SigmaTranscript,
  t2: SigmaTranscript
): bigint | null {
  if (t1.commitment !== t2.commitment) return null
  if (t1.challenge === t2.challenge) return null

  const { q } = params
  const deltaE = ((t2.challenge - t1.challenge) % q + q) % q
  const deltaS = ((t2.response - t1.response) % q + q) % q
  const invDeltaE = modInverse(deltaE, q)
  if (invDeltaE === null) return null
  return (deltaS * invDeltaE) % q
}

// ============================================================================
// ZK-SNARK Basics: Polynomial Commitments (KZG-style simplified)
// ============================================================================

/** Polynomial represented as coefficient array */
export type Polynomial = number[]

/** Evaluate polynomial at a point */
export function polyEval(p: Polynomial, x: number): number {
  let result = 0
  let xPow = 1
  for (let i = 0; i < p.length; i++) {
    result += p[i] * xPow
    xPow *= x
  }
  return result
}

/**
 * Simplified KZG polynomial commitment.
 * Commits by evaluating the polynomial at a trusted setup point.
 */
export function kzgCommit(p: Polynomial, secretPoint: number): number {
  return polyEval(p, secretPoint)
}

/**
 * KZG opening proof: compute the quotient polynomial q(x) = (p(x) - v) / (x - z).
 * Uses synthetic division.
 */
export function kzgOpen(p: Polynomial, z: number, v: number): Polynomial {
  // Shift: p'(x) = p(x) - v, then divide p'(x) by (x - z)
  const shifted = p.map((c, i) => i === 0 ? c - v : c)
  return polyDivByLinear(shifted, z)
}

/**
 * Divide polynomial by (x - a) using synthetic division.
 * Returns the quotient polynomial.
 */
function polyDivByLinear(p: Polynomial, a: number): Polynomial {
  if (p.length <= 1) return []
  const quotient: number[] = []
  let carry = 0
  // Process from highest degree down
  for (let i = p.length - 1; i >= 1; i--) {
    carry = p[i] + carry
    quotient.unshift(carry)
    carry = carry * a
  }
  return quotient
}

/**
 * Verify polynomial commitment by checking that quotient(x) * (x - z) + v = p(x).
 */
export function polyCommitmentVerify(
  p: Polynomial,
  z: number,
  v: number,
  quotient: Polynomial
): boolean {
  // Verify at a deterministic test point
  const testPoint = 7
  const lhs = polyEval(quotient, testPoint) * (testPoint - z) + v
  const rhs = polyEval(p, testPoint)
  return Math.abs(lhs - rhs) < 1e-6
}

// ============================================================================
// Modular Arithmetic Helpers
// ============================================================================

/** Modular exponentiation */
function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod === 1n) return 0n
  let b = ((base % mod) + mod) % mod
  let e = exp
  let result = 1n
  while (e > 0n) {
    if (e & 1n) {
      result = (result * b) % mod
    }
    e >>= 1n
    b = (b * b) % mod
  }
  return result
}

/** Modular inverse via extended Euclidean algorithm */
function modInverse(a: bigint, m: bigint): bigint | null {
  a = ((a % m) + m) % m
  let oldR = a, r = m
  let oldS = 1n, s = 0n
  while (r !== 0n) {
    const q = oldR / r
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
  }
  if (oldR !== 1n) return null
  return ((oldS % m) + m) % m
}

// ============================================================================
// Theorems
// ============================================================================

export function runZeroKnowledgeTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Group: Z_23*, generator g=2 with prime order q=11
  // (2 is a generator of the order-11 subgroup of Z_23*)
  const params: SchnorrParams = { p: 23n, g: 2n, q: 11n }

  // ========================================================================
  // Theorem 1: Schnorr protocol completeness
  // ========================================================================
  {
    const secret = 7n
    const nonce = 3n
    const publicKey = modPow(params.g, secret, params.p)
    const proof = schnorrProve(params, secret, nonce)
    results.push({
      name: 'Schnorr protocol completeness: valid proofs verify',
      result: schnorrVerify(params, publicKey, proof),
    })
  }

  // ========================================================================
  // Theorem 2: Schnorr protocol soundness (wrong secret fails)
  // ========================================================================
  {
    const secret = 7n
    const nonce = 3n
    const publicKey = modPow(params.g, secret, params.p)
    const proof = schnorrProve(params, secret, nonce)
    const wrongKey = modPow(params.g, 11n % params.q, params.p)
    results.push({
      name: 'Schnorr protocol soundness: wrong key fails verification',
      result: !schnorrVerify(params, wrongKey, proof),
    })
  }

  // ========================================================================
  // Theorem 3: Schnorr simulator produces valid transcripts
  // ========================================================================
  {
    const secret = 7n
    const publicKey = modPow(params.g, secret, params.p)
    const simulated = schnorrSimulate(params, publicKey, 42n)
    results.push({
      name: 'Schnorr simulator: simulated transcript verifies correctly',
      result: schnorrVerify(params, publicKey, simulated),
    })
  }

  // ========================================================================
  // Theorem 4: Schnorr with multiple secrets
  // ========================================================================
  {
    let allPass = true
    for (const secret of [1n, 3n, 5n, 7n, 9n]) {
      const nonce = secret + 2n
      const publicKey = modPow(params.g, secret, params.p)
      const proof = schnorrProve(params, secret, nonce)
      if (!schnorrVerify(params, publicKey, proof)) allPass = false
    }
    results.push({
      name: 'Schnorr: multiple secrets produce valid proofs',
      result: allPass,
    })
  }

  // ========================================================================
  // Theorem 5: Pedersen commitment binding
  // ========================================================================
  {
    const h = modPow(params.g, 3n, params.p) // second generator
    const value = 5n
    const randomness = 7n
    const commitment = pedersenCommit(params, h, value, randomness)
    results.push({
      name: 'Pedersen commitment: opening verifies correctly',
      result: pedersenVerify(params, h, commitment, value, randomness),
    })
  }

  // ========================================================================
  // Theorem 6: Pedersen commitment fails for wrong opening
  // ========================================================================
  {
    const h = modPow(params.g, 3n, params.p)
    const value = 5n
    const randomness = 7n
    const commitment = pedersenCommit(params, h, value, randomness)
    results.push({
      name: 'Pedersen commitment: wrong value fails verification',
      result: !pedersenVerify(params, h, commitment, 6n, randomness),
    })
  }

  // ========================================================================
  // Theorem 7: Pedersen homomorphic property
  // ========================================================================
  {
    const h = modPow(params.g, 3n, params.p)
    results.push({
      name: 'Pedersen commitment: homomorphic property holds',
      result: pedersenHomomorphic(params, h, 3n, 4n, 5n, 6n),
    })
  }

  // ========================================================================
  // Theorem 8: Sigma protocol completeness
  // ========================================================================
  {
    const secret = 7n
    const nonce = 3n
    const challenge = 3n
    const publicKey = modPow(params.g, secret, params.p)
    const transcript = sigmaProve(params, secret, nonce, challenge)
    results.push({
      name: 'Sigma protocol: completeness',
      result: sigmaVerify(params, publicKey, transcript),
    })
  }

  // ========================================================================
  // Theorem 9: Sigma protocol witness extraction (special soundness)
  // ========================================================================
  {
    const secret = 7n
    const nonce = 3n
    const t1 = sigmaProve(params, secret, nonce, 3n)
    const t2 = sigmaProve(params, secret, nonce, 5n)
    const extracted = sigmaExtractWitness(params, t1, t2)
    results.push({
      name: 'Sigma protocol: special soundness witness extraction',
      result: extracted !== null && extracted % params.q === secret % params.q,
    })
  }

  // ========================================================================
  // Theorem 10: Polynomial commitment (KZG-style) correctness
  // ========================================================================
  {
    const poly: Polynomial = [3, 2, 1]
    const z = 5
    const v = polyEval(poly, z) // 3 + 10 + 25 = 38
    const quotient = kzgOpen(poly, z, v)
    results.push({
      name: 'KZG polynomial commitment: quotient verifies',
      result: polyCommitmentVerify(poly, z, v, quotient),
    })
  }

  // ========================================================================
  // Theorem 11: Polynomial evaluation correctness
  // ========================================================================
  {
    const poly: Polynomial = [1, 0, 1] // 1 + x^2
    results.push({
      name: 'Polynomial: 1 + x^2 at x=3 equals 10',
      result: Math.abs(polyEval(poly, 3) - 10) < 1e-10,
    })
  }

  // ========================================================================
  // Theorem 12: Fiat-Shamir hash determinism
  // ========================================================================
  {
    const h1 = fiatShamirHash(1n, 2n, 3n)
    const h2 = fiatShamirHash(1n, 2n, 3n)
    results.push({
      name: 'Fiat-Shamir hash is deterministic',
      result: h1 === h2,
    })
  }

  // ========================================================================
  // Theorem 13: Fiat-Shamir hash sensitivity
  // ========================================================================
  {
    const h1 = fiatShamirHash(1n, 2n, 3n)
    const h2 = fiatShamirHash(1n, 2n, 4n)
    results.push({
      name: 'Fiat-Shamir hash is input-sensitive',
      result: h1 !== h2,
    })
  }

  // ========================================================================
  // Theorem 14: Commitment hiding (different openings, same value)
  // ========================================================================
  {
    const h = modPow(params.g, 3n, params.p)
    const value = 5n
    const c1 = pedersenCommit(params, h, value, 1n)
    const c2 = pedersenCommit(params, h, value, 2n)
    results.push({
      name: 'Pedersen commitment: different randomness gives different commitments',
      result: c1 !== c2,
    })
  }

  // ========================================================================
  // Theorem 15: Environment has all axioms
  // ========================================================================
  {
    const env = createZeroKnowledgeEnv()
    results.push({
      name: 'Zero-knowledge environment has all axioms',
      result: env.has('ZeroKnowledge') && env.has('CommitmentScheme') &&
              env.has('SigmaProtocol') && env.has('PolynomialCommitment'),
    })
  }

  return results
}
