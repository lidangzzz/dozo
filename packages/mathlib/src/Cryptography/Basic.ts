/**
 * Cryptography: RSA, Diffie-Hellman, ElGamal, primality testing, hash functions
 * Inspired by mathlib4's treatment of number-theoretic cryptography.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createCryptographyEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Cipher', eSort(lvlSucc(lvlZero)))
  env.axiom('PublicKey', eSort(lvlSucc(lvlZero)))
  env.axiom('Hash', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Modular Arithmetic (BigInt-based for large number crypto)
// ============================================================================

/** Modular exponentiation: (base^exp) mod m, using BigInt internally */
export function modPow(base: number, exp: number, mod: number): number {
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

/** BigInt modular exponentiation for full-precision crypto */
function bigModPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod === 1n) return 0n
  let b = base % mod
  if (b < 0n) b += mod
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

/** Extended Euclidean Algorithm: returns { gcd, x, y } such that a*x + b*y = gcd */
function extendedGcd(a: bigint, b: bigint): { gcd: bigint; x: bigint; y: bigint } {
  if (a === 0n) return { gcd: b, x: 0n, y: 1n }
  const result = extendedGcd(b % a, a)
  return {
    gcd: result.gcd,
    x: result.y - (b / a) * result.x,
    y: result.x,
  }
}

/** Modular multiplicative inverse using extended Euclidean algorithm */
export function modInverse(a: number, m: number): number {
  if (m <= 0) throw new Error('Modulus must be positive')
  const { gcd, x } = extendedGcd(BigInt(a), BigInt(m))
  if (gcd !== 1n) throw new Error('Modular inverse does not exist')
  return Number(((x % BigInt(m)) + BigInt(m)) % BigInt(m))
}

/** BigInt modular inverse */
function bigModInverse(a: bigint, m: bigint): bigint {
  const { gcd, x } = extendedGcd(a % m, m)
  if (gcd !== 1n) throw new Error('Modular inverse does not exist')
  return ((x % m) + m) % m
}

/** Euler's totient for small numbers */
function totient(n: number): number {
  if (n <= 0) return 0
  let result = n
  let remaining = n
  for (let p = 2; p * p <= remaining; p++) {
    if (remaining % p === 0) {
      while (remaining % p === 0) remaining = remaining / p
      result -= result / p
    }
  }
  if (remaining > 1) result -= result / remaining
  return result
}

/** Check if g is a primitive root modulo p */
export function isPrimitiveRoot(g: number, p: number): boolean {
  if (p <= 1) return false
  const gMod = ((g % p) + p) % p
  if (gMod <= 1) return false

  const phi = totient(p)
  // Factor phi
  const factors: number[] = []
  let temp = phi
  for (let d = 2; d * d <= temp; d++) {
    if (temp % d === 0) {
      factors.push(d)
      while (temp % d === 0) temp = temp / d
    }
  }
  if (temp > 1) factors.push(temp)

  // g is primitive root iff g^(phi/q) != 1 (mod p) for all prime factors q of phi
  for (const q of factors) {
    if (modPow(gMod, phi / q, p) === 1) return false
  }
  return true
}

// ============================================================================
// Primality Testing
// ============================================================================

/** Miller-Rabin primality test with k rounds */
export function millerRabin(n: number, k: number = 20): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0) return false

  // Write n-1 as 2^r * d where d is odd
  let d = n - 1
  let r = 0
  while (d % 2 === 0) {
    d = d / 2
    r++
  }

  // Deterministic witnesses for n < 3,317,044,064,679,887,385,961,981
  // These are sufficient for all numbers that fit in JS number precision
  const witnesses = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

  for (let i = 0; i < Math.min(k, witnesses.length); i++) {
    const a = witnesses[i]
    if (a >= n) continue

    let x = modPow(a, d, n)
    if (x === 1 || x === n - 1) continue

    let found = false
    for (let j = 0; j < r - 1; j++) {
      x = modPow(x, 2, n)
      if (x === n - 1) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

/** Fermat primality test for a single witness a */
export function fermatTest(n: number, a: number): boolean {
  if (n <= 1) return false
  if (n <= 3) return true
  if (n % 2 === 0) return false
  return modPow(a, n - 1, n) === 1
}

/** Combined probable primality test */
export function isProbablyPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  // Quick trial division for small factors
  for (let i = 5; i * i <= Math.min(n, 10000); i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return millerRabin(n, 12)
}

// ============================================================================
// RSA
// ============================================================================

/** Generate RSA key pair from two primes p and q */
export function rsaKeygen(
  p: number,
  q: number
): { public: { e: number; n: number }; private: { d: number; n: number } } {
  const n = p * q
  const phi = (p - 1) * (q - 1)

  // Choose e = 65537 (standard choice) if coprime with phi, else find one
  let e = 65537
  if (e >= phi || gcd(e, phi) !== 1) {
    e = 3
    while (gcd(e, phi) !== 1) e += 2
  }

  const d = modInverse(e, phi)
  return {
    public: { e, n },
    private: { d, n },
  }
}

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

/** RSA encrypt: c = m^e mod n */
export function rsaEncrypt(m: number, publicKey: { e: number; n: number }): number {
  return modPow(m, publicKey.e, publicKey.n)
}

/** RSA decrypt: m = c^d mod n */
export function rsaDecrypt(c: number, privateKey: { d: number; n: number }): number {
  return modPow(c, privateKey.d, privateKey.n)
}

/** Verify RSA encrypt/decrypt roundtrip */
export function rsaRoundTrip(m: number, p: number, q: number): boolean {
  const keys = rsaKeygen(p, q)
  const ciphertext = rsaEncrypt(m, keys.public)
  const decrypted = rsaDecrypt(ciphertext, keys.private)
  return decrypted === m
}

// ============================================================================
// Diffie-Hellman Key Exchange
// ============================================================================

/** Diffie-Hellman: both parties compute the same shared secret */
export function diffieHellman(
  p: number,
  g: number,
  a: number,
  b: number
): { sharedA: number; sharedB: number } {
  // Alice computes A = g^a mod p, sends to Bob
  const A = modPow(g, a, p)
  // Bob computes B = g^b mod p, sends to Alice
  const B = modPow(g, b, p)
  // Alice computes shared = B^a mod p
  const sharedA = modPow(B, a, p)
  // Bob computes shared = A^b mod p
  const sharedB = modPow(A, b, p)
  return { sharedA, sharedB }
}

// ============================================================================
// Hash Functions (simple)
// ============================================================================

/** Simple hash: polynomial rolling hash with large prime multiplier */
export function simpleHash(message: string): number {
  const P = 31n
  const M = 2147483647n // 2^31 - 1 (Mersenne prime)
  let hash = 0n
  let pPow = 1n
  for (let i = 0; i < message.length; i++) {
    const c = BigInt(message.charCodeAt(i))
    hash = (hash + c * pPow) % M
    pPow = (pPow * P) % M
  }
  return Number(hash)
}

/** Verify hash consistency: same input produces same output */
export function hashConsistency(msg: string): boolean {
  const h1 = simpleHash(msg)
  const h2 = simpleHash(msg)
  return h1 === h2
}

/** Avalanche effect: small input change causes large hash change */
export function hashAvalanche(msg1: string, msg2: string): boolean {
  const h1 = simpleHash(msg1)
  const h2 = simpleHash(msg2)
  // Count how many bits differ (using 31-bit hashes)
  const XOR = h1 ^ h2
  let bits = 0
  let x = XOR
  while (x !== 0) {
    bits += x & 1
    x = x >>> 1
  }
  // Expect at least 5 bits to differ for an avalanche effect
  return bits >= 5
}

// ============================================================================
// ElGamal Encryption
// ============================================================================

/** ElGamal encryption: returns (c1, c2) ciphertext pair */
export function elGamalEncrypt(
  m: number,
  p: number,
  g: number,
  y: number,
  k: number
): { c1: number; c2: number } {
  // c1 = g^k mod p
  const c1 = modPow(g, k, p)
  // c2 = m * y^k mod p
  const yk = modPow(y, k, p)
  const c2 = modPow(m * yk, 1, p)
  return { c1, c2 }
}

/** ElGamal decryption: recover message from (c1, c2) using private key x */
export function elGamalDecrypt(c1: number, c2: number, p: number, x: number): number {
  // s = c1^x mod p
  const s = modPow(c1, x, p)
  // s_inv = s^(p-2) mod p (by Fermat's little theorem)
  const sInv = modPow(s, p - 2, p)
  // m = c2 * s_inv mod p
  const m = modPow(c2 * sInv, 1, p)
  return m
}

// ============================================================================
// Theorems
// ============================================================================

export function runCryptographyTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Modular Arithmetic ---
  results.push({
    name: 'modPow_identity',
    result: modPow(5, 1, 13) === 5,
  })
  results.push({
    name: 'modPow_fermat',
    result: modPow(4, 10, 11) === 1,
  })
  results.push({
    name: 'modInverse_inverse',
    result: (() => {
      const inv = modInverse(3, 7)
      return (3 * inv) % 7 === 1
    })(),
  })
  results.push({
    name: 'modInverse_coprime',
    result: (() => {
      const inv = modInverse(17, 43)
      return (17 * inv) % 43 === 1
    })(),
  })
  results.push({
    name: 'isPrimitiveRoot_small',
    result: isPrimitiveRoot(3, 7),
  })
  results.push({
    name: 'isPrimitiveRoot_rejects',
    result: !isPrimitiveRoot(2, 7),
  })

  // --- Primality Testing ---
  results.push({
    name: 'millerRabin_prime',
    result: millerRabin(7919, 20),
  })
  results.push({
    name: 'millerRabin_composite',
    result: !millerRabin(7917, 20),
  })
  results.push({
    name: 'fermatTest_prime',
    result: fermatTest(7, 2),
  })
  results.push({
    name: 'fermatTest_composite',
    result: !fermatTest(15, 2),
  })
  results.push({
    name: 'isProbablyPrime_small_primes',
    result: isProbablyPrime(2) && isProbablyPrime(3) && isProbablyPrime(5) && isProbablyPrime(97),
  })
  results.push({
    name: 'isProbablyPrime_composites',
    result: !isProbablyPrime(4) && !isProbablyPrime(9) && !isProbablyPrime(100),
  })

  // --- RSA ---
  results.push({
    name: 'rsa_roundtrip_small',
    result: rsaRoundTrip(42, 61, 53),
  })
  results.push({
    name: 'rsa_roundtrip_boundary',
    result: rsaRoundTrip(100, 11, 13),
  })
  results.push({
    name: 'rsa_keygen_correctness',
    result: (() => {
      const keys = rsaKeygen(61, 53)
      return (keys.public.e * keys.private.d) % ((61 - 1) * (53 - 1)) === 1
    })(),
  })

  // --- Diffie-Hellman ---
  results.push({
    name: 'diffieHellman_shared_secret',
    result: diffieHellman(23, 5, 6, 15).sharedA === diffieHellman(23, 5, 6, 15).sharedB,
  })
  results.push({
    name: 'diffieHellman_larger_prime',
    result: diffieHellman(107, 2, 37, 71).sharedA === diffieHellman(107, 2, 37, 71).sharedB,
  })

  // --- Hash Functions ---
  results.push({
    name: 'hash_consistency',
    result: hashConsistency('hello world'),
  })
  results.push({
    name: 'hash_deterministic',
    result: simpleHash('test') === simpleHash('test'),
  })
  results.push({
    name: 'hash_different_inputs',
    result: simpleHash('foo') !== simpleHash('bar'),
  })
  results.push({
    name: 'hash_avalanche',
    result: hashAvalanche('hello', 'hella'),
  })

  // --- ElGamal ---
  results.push({
    name: 'elGamal_roundtrip',
    result: (() => {
      const p = 23
      const g = 5
      const x = 6  // private key
      const y = modPow(g, x, p) // public key
      const k = 3  // ephemeral key
      const m = 7
      const { c1, c2 } = elGamalEncrypt(m, p, g, y, k)
      const decrypted = elGamalDecrypt(c1, c2, p, x)
      return decrypted === m
    })(),
  })

  results.push({
    name: 'elGamal_roundtrip_larger',
    result: (() => {
      const p = 101
      const g = 2
      const x = 37
      const y = modPow(g, x, p)
      const k = 53
      const m = 42
      const { c1, c2 } = elGamalEncrypt(m, p, g, y, k)
      const decrypted = elGamalDecrypt(c1, c2, p, x)
      return decrypted === m
    })(),
  })

  return results
}
