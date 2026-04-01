/**
 * Digital Signature Schemes.
 *
 * Implements:
 * - RSA signing and verification (textbook RSA signatures)
 * - ElGamal signature scheme
 * - Schnorr signature scheme
 * - Simple message hashing
 *
 * Uses small number arithmetic for educational purposes (not production crypto).
 * Inspired by mathlib4's Cryptography and formal verification of signature schemes.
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

export function createDigitalSignatureEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DigitalSignature', eSort(lvlSucc(lvlZero)))
  env.axiom('RSASignature', eSort(lvlSucc(lvlZero)))
  env.axiom('ElGamalSignature', eSort(lvlSucc(lvlZero)))
  env.axiom('SchnorrSignature', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Modular Arithmetic Utilities
// ============================================================================

/** Modular exponentiation: (base^exp) mod m */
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

/** Greatest common divisor */
function gcd(a: number, b: number): number {
  a = Math.abs(a)
  b = Math.abs(b)
  while (b !== 0) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

// ============================================================================
// Hash Function for Signatures
// ============================================================================

const HASH_PRIME = 2147483647

/**
 * Hash a message (number) for use in digital signatures.
 * Produces a number in [0, HASH_PRIME).
 */
export function hashMessage(message: number): number {
  let h = ((message * 2654435761) >>> 0) % HASH_PRIME
  h = ((h ^ (h >>> 16)) * 0x45d9f3b) >>> 0
  h = ((h ^ (h >>> 16)) * 0x45d9f3b) >>> 0
  h = (h ^ (h >>> 16)) >>> 0
  return h % HASH_PRIME
}

// ============================================================================
// RSA Signatures
// ============================================================================

export interface RSAKeyPair {
  publicKey: { e: number; n: number }
  privateKey: { d: number; n: number }
}

export interface RSASignature {
  s: number // signature value
}

/**
 * Generate an RSA key pair from two primes p and q.
 * For educational purposes with small primes.
 */
export function generateRSAKeyPair(p: number, q: number): RSAKeyPair {
  const n = p * q
  const phi = (p - 1) * (q - 1)

  // Choose e coprime to phi
  let e = 65537
  if (e >= phi || gcd(e, phi) !== 1) {
    e = 3
    while (gcd(e, phi) !== 1) e += 2
  }

  const d = modInverse(e, phi)
  return {
    publicKey: { e, n },
    privateKey: { d, n },
  }
}

/**
 * RSA sign: s = hash(m)^d mod n
 * The hash is reduced mod n before signing to stay in Z_n.
 */
export function rsaSign(message: number, privateKey: { d: number; n: number }): RSASignature {
  const h = hashMessage(message) % privateKey.n
  const s = modPow(h, privateKey.d, privateKey.n)
  return { s }
}

/**
 * RSA verify: check that s^e mod n == hash(m) mod n
 */
export function rsaVerify(
  message: number,
  signature: RSASignature,
  publicKey: { e: number; n: number }
): boolean {
  const h = hashMessage(message) % publicKey.n
  const computed = modPow(signature.s, publicKey.e, publicKey.n)
  return computed === h
}

// ============================================================================
// ElGamal Signatures
// ============================================================================

export interface ElGamalSignature {
  r: number
  s: number
}

/**
 * ElGamal sign a message.
 * Parameters: message m, prime p, generator g, private key x, random k (coprime to p-1).
 * Returns signature (r, s) where:
 *   r = g^k mod p
 *   s = k^(-1) * (H(m) - x*r) mod (p-1)
 */
export function elGamalSign(
  message: number,
  p: number,
  g: number,
  x: number,
  k: number
): ElGamalSignature {
  const pMinus1 = p - 1
  if (gcd(k, pMinus1) !== 1) {
    throw new Error('k must be coprime to p-1')
  }

  const r = modPow(g, k, p)
  const h = hashMessage(message)
  const kInv = modInverse(k, pMinus1)
  // s = k^(-1) * (H(m) - x*r) mod (p-1)
  let s = (kInv * (h - x * r)) % pMinus1
  s = ((s % pMinus1) + pMinus1) % pMinus1

  return { r, s }
}

/**
 * ElGamal verify a signature.
 * Check: g^H(m) == y^r * r^s mod p
 * where y = g^x is the public key.
 */
export function elGamalVerify(
  message: number,
  signature: ElGamalSignature,
  p: number,
  g: number,
  y: number
): boolean {
  const h = hashMessage(message)
  const { r, s } = signature

  // g^H(m) mod p
  const lhs = modPow(g, h, p)

  // y^r * r^s mod p
  const yr = modPow(y, r, p)
  const rs = modPow(r, s, p)
  // Multiply in modular arithmetic
  const rhs = modPow(yr * rs, 1, p)

  return lhs === rhs
}

// ============================================================================
// Schnorr Signatures
// ============================================================================

export interface SchnorrSignature {
  e: number // challenge
  s: number // response
}

/**
 * Schnorr sign a message.
 * Parameters: message m, prime p, generator g, private key x, random nonce r.
 * Public key y = g^x mod p.
 *
 * Protocol:
 *   commitment R = g^r mod p
 *   challenge e = H(g, y, R, m)
 *   response s = r - x*e (mod p-1)
 *
 * For simplicity, we use a small-domain hash for the challenge.
 */
export function schnorrSign(
  message: number,
  p: number,
  g: number,
  x: number,
  nonce: number
): SchnorrSignature {
  const pMinus1 = p - 1

  // Commitment
  const R = modPow(g, nonce, p)

  // Public key
  const y = modPow(g, x, p)

  // Challenge: hash(g, y, R, message) mod (p-1)
  // Use a simple deterministic mixing
  const eRaw = hashMessage(g ^ y ^ R ^ message)
  const e = ((eRaw % pMinus1) + pMinus1) % pMinus1

  // Response: s = r - x*e mod (p-1)
  let s = (nonce - x * e) % pMinus1
  s = ((s % pMinus1) + pMinus1) % pMinus1

  return { e, s }
}

/**
 * Schnorr verify a signature.
 * Check: g^s * y^e == R = g^nonce mod p
 * Equivalently: compute R' = g^s * y^e mod p, then check challenge = H(g, y, R', m)
 */
export function schnorrVerify(
  message: number,
  signature: SchnorrSignature,
  p: number,
  g: number,
  y: number
): boolean {
  const pMinus1 = p - 1
  const { e, s } = signature

  // Recompute R' = g^s * y^e mod p
  const gs = modPow(g, s, p)
  const ye = modPow(y, e, p)
  const Rprime = modPow(gs * ye, 1, p)

  // Recompute challenge
  const eRaw = hashMessage(g ^ y ^ Rprime ^ message)
  const eComputed = ((eRaw % pMinus1) + pMinus1) % pMinus1

  return e === eComputed
}

// ============================================================================
// Theorems / Property Tests
// ============================================================================

export function runDigitalSignatureTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Hash determinism
  results.push({
    name: 'hash_determinism',
    result: hashMessage(42) === hashMessage(42),
  })

  // Hash distinctness
  results.push({
    name: 'hash_distinctness',
    result: hashMessage(1) !== hashMessage(2),
  })

  // RSA signature sign/verify roundtrip
  {
    const keys = generateRSAKeyPair(61, 53)
    const message = 42
    const sig = rsaSign(message, keys.privateKey)
    results.push({
      name: 'rsa_sign_verify_roundtrip',
      result: rsaVerify(message, sig, keys.publicKey),
    })
  }

  // RSA signature rejects tampered message
  {
    const keys = generateRSAKeyPair(61, 53)
    const message = 42
    const sig = rsaSign(message, keys.privateKey)
    results.push({
      name: 'rsa_rejects_tampered_message',
      result: !rsaVerify(99, sig, keys.publicKey),
    })
  }

  // RSA signature rejects tampered signature
  {
    const keys = generateRSAKeyPair(61, 53)
    const message = 42
    const sig = rsaSign(message, keys.privateKey)
    const tamperedSig = { s: sig.s + 1 }
    results.push({
      name: 'rsa_rejects_tampered_signature',
      result: !rsaVerify(message, tamperedSig, keys.publicKey),
    })
  }

  // RSA key pair correctness: e*d mod phi(n) = 1
  {
    const keys = generateRSAKeyPair(61, 53)
    const phi = (61 - 1) * (53 - 1)
    results.push({
      name: 'rsa_key_correctness',
      result: (keys.publicKey.e * keys.privateKey.d) % phi === 1,
    })
  }

  // ElGamal signature sign/verify roundtrip
  {
    const p = 23
    const g = 5
    const x = 7 // private key
    const y = modPow(g, x, p) // public key
    const k = 13 // random, coprime to p-1=22
    const message = 42
    const sig = elGamalSign(message, p, g, x, k)
    results.push({
      name: 'elgamal_sign_verify_roundtrip',
      result: elGamalVerify(message, sig, p, g, y),
    })
  }

  // ElGamal rejects tampered message
  {
    const p = 23
    const g = 5
    const x = 7
    const y = modPow(g, x, p)
    const k = 13
    const sig = elGamalSign(42, p, g, x, k)
    results.push({
      name: 'elgamal_rejects_tampered_message',
      result: !elGamalVerify(99, sig, p, g, y),
    })
  }

  // ElGamal with larger parameters
  {
    const p = 101
    const g = 2
    const x = 37
    const y = modPow(g, x, p)
    const k = 53
    const message = 77
    const sig = elGamalSign(message, p, g, x, k)
    results.push({
      name: 'elgamal_larger_params',
      result: elGamalVerify(message, sig, p, g, y),
    })
  }

  // Schnorr signature sign/verify roundtrip
  {
    const p = 23
    const g = 5
    const x = 7 // private key
    const y = modPow(g, x, p) // public key
    const nonce = 11
    const message = 42
    const sig = schnorrSign(message, p, g, x, nonce)
    results.push({
      name: 'schnorr_sign_verify_roundtrip',
      result: schnorrVerify(message, sig, p, g, y),
    })
  }

  // Schnorr rejects tampered message
  {
    const p = 23
    const g = 5
    const x = 7
    const y = modPow(g, x, p)
    const nonce = 11
    const sig = schnorrSign(42, p, g, x, nonce)
    results.push({
      name: 'schnorr_rejects_tampered_message',
      result: !schnorrVerify(99, sig, p, g, y),
    })
  }

  // Schnorr with larger parameters
  {
    const p = 101
    const g = 2
    const x = 37
    const y = modPow(g, x, p)
    const nonce = 59
    const message = 77
    const sig = schnorrSign(message, p, g, x, nonce)
    results.push({
      name: 'schnorr_larger_params',
      result: schnorrVerify(message, sig, p, g, y),
    })
  }

  return results
}
