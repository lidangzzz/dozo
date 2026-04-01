/**
 * Advanced Cryptography: RSA with BigInt, Elliptic Curve, SHA-256, HMAC
 * Extends the basic cryptography module with full-precision operations.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createAdvancedCryptoEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RSA', eSort(lvlSucc(lvlZero)))
  env.axiom('EllipticCurve', eSort(lvlSucc(lvlZero)))
  env.axiom('HashFunction', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// BigInt Modular Arithmetic Helpers
// ============================================================================

/** BigInt modular exponentiation: (base^exp) mod mod */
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

/** BigInt modular inverse using extended Euclidean algorithm */
function bigModInverse(a: bigint, m: bigint): bigint {
  const { gcd, x } = extendedGcd(a % m, m)
  if (gcd !== 1n) throw new Error('Modular inverse does not exist')
  return ((x % m) + m) % m
}

/** BigInt GCD */
function bigGcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a
  b = b < 0n ? -b : b
  while (b !== 0n) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

// ============================================================================
// Primality Testing
// ============================================================================

/** Miller-Rabin primality test with k rounds (number-based) */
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

  // Deterministic witnesses sufficient for all numbers that fit in JS number precision
  const witnesses = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

  for (let i = 0; i < Math.min(k, witnesses.length); i++) {
    const a = witnesses[i]
    if (a >= n) continue

    let x = Number(bigModPow(BigInt(a), BigInt(d), BigInt(n)))
    if (x === 1 || x === n - 1) continue

    let found = false
    for (let j = 0; j < r - 1; j++) {
      x = Number(bigModPow(BigInt(x), 2n, BigInt(n)))
      if (x === n - 1) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

/** Primality test combining trial division and Miller-Rabin */
export function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  // Trial division for small factors
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return millerRabin(n, 20)
}

/** Find the next prime after n */
export function nextPrime(n: number): number {
  if (n < 2) return 2
  let candidate = n + 1
  if (candidate % 2 === 0) candidate++
  while (!isPrime(candidate)) {
    candidate += 2
  }
  return candidate
}

// ============================================================================
// SHA-256 (Simplified)
// ============================================================================

/** Right-rotate a 32-bit number */
function rotr(x: number, n: number): number {
  return ((x >>> n) | (x << (32 - n))) >>> 0
}

/** SHA-256 choice: (x & y) ^ (~x & z) */
function ch(x: number, y: number, z: number): number {
  return ((x & y) ^ (~x & z)) >>> 0
}

/** SHA-256 majority: (x & y) ^ (x & z) ^ (y & z) */
function maj(x: number, y: number, z: number): number {
  return ((x & y) ^ (x & z) ^ (y & z)) >>> 0
}

/** SHA-256 Sigma0: ROTR(2) ^ ROTR(13) ^ ROTR(22) */
function sigma0(x: number): number {
  return (rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)) >>> 0
}

/** SHA-256 Sigma1: ROTR(6) ^ ROTR(11) ^ ROTR(25) */
function sigma1(x: number): number {
  return (rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)) >>> 0
}

/** SHA-256 sigma0 (small): ROTR(7) ^ ROTR(18) ^ SHR(3) */
function smallSigma0(x: number): number {
  return (rotr(x, 7) ^ rotr(x, 18) ^ (x >>> 3)) >>> 0
}

/** SHA-256 sigma1 (small): ROTR(17) ^ ROTR(19) ^ SHR(10) */
function smallSigma1(x: number): number {
  return (rotr(x, 17) ^ rotr(x, 19) ^ (x >>> 10)) >>> 0
}

const SHA256_K: number[] = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]

const SHA256_H0: number[] = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]

/**
 * Simplified SHA-256 hash implementation.
 * Returns a hex string of the 256-bit hash.
 */
export function sha256(message: string): string {
  // Encode message to bytes (UTF-8)
  const bytes: number[] = []
  for (let i = 0; i < message.length; i++) {
    const code = message.charCodeAt(i)
    if (code < 0x80) {
      bytes.push(code)
    } else if (code < 0x800) {
      bytes.push(0xc0 | (code >> 6))
      bytes.push(0x80 | (code & 0x3f))
    } else {
      bytes.push(0xe0 | (code >> 12))
      bytes.push(0x80 | ((code >> 6) & 0x3f))
      bytes.push(0x80 | (code & 0x3f))
    }
  }

  // Pre-processing: adding padding bits
  const msgLen = bytes.length
  bytes.push(0x80)
  while (bytes.length % 64 !== 56) {
    bytes.push(0)
  }

  // Append original length in bits as 64-bit big-endian
  const bitLen = msgLen * 8
  for (let i = 56; i >= 0; i -= 8) {
    bytes.push((bitLen / Math.pow(2, i)) & 0xff)
  }

  // Initialize hash values
  const h = [...SHA256_H0]

  // Process each 512-bit (64-byte) block
  for (let offset = 0; offset < bytes.length; offset += 64) {
    const w: number[] = new Array(64)

    // Copy chunk into first 16 words of message schedule
    for (let i = 0; i < 16; i++) {
      w[i] =
        ((bytes[offset + i * 4] || 0) << 24) |
        ((bytes[offset + i * 4 + 1] || 0) << 16) |
        ((bytes[offset + i * 4 + 2] || 0) << 8) |
        (bytes[offset + i * 4 + 3] || 0)
      w[i] = w[i] >>> 0
    }

    // Extend the first 16 words into the remaining 48 words
    for (let i = 16; i < 64; i++) {
      w[i] = (smallSigma1(w[i - 2]) + w[i - 7] + smallSigma0(w[i - 15]) + w[i - 16]) >>> 0
    }

    // Initialize working variables
    let [a, b, c, d, e, f, g, hh] = h

    // Compression function
    for (let i = 0; i < 64; i++) {
      const T1 = (hh + sigma1(e) + ch(e, f, g) + SHA256_K[i] + w[i]) >>> 0
      const T2 = (sigma0(a) + maj(a, b, c)) >>> 0
      hh = g
      g = f
      f = e
      e = (d + T1) >>> 0
      d = c
      c = b
      b = a
      a = (T1 + T2) >>> 0
    }

    // Add compressed chunk to current hash value
    h[0] = (h[0] + a) >>> 0
    h[1] = (h[1] + b) >>> 0
    h[2] = (h[2] + c) >>> 0
    h[3] = (h[3] + d) >>> 0
    h[4] = (h[4] + e) >>> 0
    h[5] = (h[5] + f) >>> 0
    h[6] = (h[6] + g) >>> 0
    h[7] = (h[7] + hh) >>> 0
  }

  // Produce final hash value (big-endian)
  return h.map(v => v.toString(16).padStart(8, '0')).join('')
}

// ============================================================================
// HMAC
// ============================================================================

/**
 * HMAC using the simplified SHA-256 hash.
 * HMAC(K, m) = SHA256((K' ^ opad) || SHA256((K' ^ ipad) || m))
 */
export function hmac(key: string, message: string): string {
  const blockSize = 64 // SHA-256 block size in bytes

  // Convert key to byte array
  let keyBytes: number[] = []
  for (let i = 0; i < key.length; i++) {
    keyBytes.push(key.charCodeAt(i) & 0xff)
  }

  // If key is longer than block size, hash it
  if (keyBytes.length > blockSize) {
    const hashedKey = sha256(key)
    keyBytes = []
    for (let i = 0; i < hashedKey.length; i += 2) {
      keyBytes.push(parseInt(hashedKey.substring(i, i + 2), 16))
    }
  }

  // Pad key to block size
  while (keyBytes.length < blockSize) {
    keyBytes.push(0)
  }

  // Create ipad and opad
  const ipad: number[] = keyBytes.map(b => b ^ 0x36)
  const opad: number[] = keyBytes.map(b => b ^ 0x5c)

  // Convert byte arrays to strings for hashing
  const ipadStr = String.fromCharCode(...ipad)
  const opadStr = String.fromCharCode(...opad)

  // Inner hash
  const innerHash = sha256(ipadStr + message)

  // Convert inner hash hex to string
  let innerHashStr = ''
  for (let i = 0; i < innerHash.length; i += 2) {
    innerHashStr += String.fromCharCode(parseInt(innerHash.substring(i, i + 2), 16))
  }

  // Outer hash
  return sha256(opadStr + innerHashStr)
}

// ============================================================================
// RSA (BigInt-based, small primes for testing)
// ============================================================================

/**
 * Generate RSA key pair from a given bit size (using small primes for testing).
 * Returns { e, d, n } where e is public exponent, d is private exponent, n is modulus.
 */
export function rsaKeygen(bits: number): { e: bigint; d: bigint; n: bigint } {
  // Generate two small primes of approximately bits/2 each
  const halfBits = Math.max(4, Math.floor(bits / 2))
  const minPrime = 1 << (halfBits - 1)
  const maxPrime = (1 << halfBits) - 1

  // Find a prime in range
  let p = nextPrime(minPrime)
  let q = nextPrime(p + 2)

  // Ensure q is also in range; if not, find another
  if (q > maxPrime) {
    q = nextPrime(minPrime + 1)
    p = nextPrime(q + 2)
  }

  const n = BigInt(p) * BigInt(q)
  const phi = BigInt(p - 1) * BigInt(q - 1)

  // Choose e
  let e = 65537n
  if (e >= phi || bigGcd(e, phi) !== 1n) {
    e = 3n
    while (bigGcd(e, phi) !== 1n) e += 2n
  }

  const d = bigModInverse(e, phi)
  return { e, d, n }
}

/** RSA encrypt: c = m^e mod n */
export function rsaEncrypt(message: bigint, e: bigint, n: bigint): bigint {
  if (message < 0n || message >= n) throw new Error('Message must be in [0, n)')
  return bigModPow(message, e, n)
}

/** RSA decrypt: m = c^d mod n */
export function rsaDecrypt(ciphertext: bigint, d: bigint, n: bigint): bigint {
  return bigModPow(ciphertext, d, n)
}

// ============================================================================
// Elliptic Curve Cryptography
// ============================================================================

/** Point on an elliptic curve y^2 = x^3 + ax + b (mod p) */
interface ECPoint {
  x: bigint
  y: bigint
}

/** Identity (point at infinity) represented as null */
type ECPointOrInfinity = ECPoint | null

/**
 * Elliptic curve point addition.
 * Returns null if the result is the point at infinity.
 */
function ecAdd(
  P: ECPointOrInfinity,
  Q: ECPointOrInfinity,
  a: bigint,
  p: bigint
): ECPointOrInfinity {
  if (P === null) return Q
  if (Q === null) return P

  if (P.x === Q.x && P.y === p - Q.y) return null // P + (-P) = O

  let lambda: bigint
  if (P.x === Q.x && P.y === Q.y) {
    // Point doubling
    if (P.y === 0n) return null
    const num = (3n * P.x * P.x + a) % p
    const den = (2n * P.y) % p
    lambda = (num * bigModInverse(den, p)) % p
  } else {
    const num = (Q.y - P.y) % p
    const den = (Q.x - P.x) % p
    lambda = (num * bigModInverse(den, p)) % p
  }

  lambda = ((lambda % p) + p) % p
  let x3 = (lambda * lambda - P.x - Q.x) % p
  x3 = ((x3 % p) + p) % p
  let y3 = (lambda * (P.x - x3) - P.y) % p
  y3 = ((y3 % p) + p) % p

  return { x: x3, y: y3 }
}

/**
 * Elliptic curve scalar multiplication using double-and-add.
 */
function ecMul(
  k: bigint,
  P: ECPointOrInfinity,
  a: bigint,
  p: bigint
): ECPointOrInfinity {
  if (k === 0n || P === null) return null

  let result: ECPointOrInfinity = null
  let addend: ECPointOrInfinity = { ...P }
  let scalar = k

  while (scalar > 0n) {
    if (scalar & 1n) {
      result = ecAdd(result, addend, a, p)
    }
    addend = ecAdd(addend, addend, a, p)
    scalar >>= 1n
  }

  return result
}

/**
 * Generate an elliptic curve key pair.
 * Given a curve y^2 = x^3 + ax + b (mod p) and generator point G,
 * picks a random-ish private key and computes the public key.
 */
export function ellipticCurveKeygen(
  curve: { a: bigint; b: bigint; p: bigint },
  G: { x: bigint; y: bigint }
): { private: bigint; public: { x: bigint; y: bigint } } {
  // Use a deterministic private key for testing purposes
  // In practice this would be a cryptographically random number
  const order = curve.p // simplified; real EC would use the actual group order
  const privateKey = 12345n % (order - 1n) + 1n

  const pub = ecMul(privateKey, G, curve.a, curve.p)
  if (pub === null) throw new Error('Invalid generator or private key')

  return {
    private: privateKey,
    public: { x: pub.x, y: pub.y },
  }
}

/**
 * Elliptic curve point multiplication (exported for testing).
 */
export function ecScalarMul(
  k: bigint,
  P: { x: bigint; y: bigint },
  curve: { a: bigint; b: bigint; p: bigint }
): { x: bigint; y: bigint } | null {
  return ecMul(k, P, curve.a, curve.p)
}

// ============================================================================
// Theorems
// ============================================================================

export function runAdvancedCryptoTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Environment ---
  results.push({
    name: 'advanced_crypto_env_has_RSA',
    result: createAdvancedCryptoEnv().has('RSA'),
  })
  results.push({
    name: 'advanced_crypto_env_has_EllipticCurve',
    result: createAdvancedCryptoEnv().has('EllipticCurve'),
  })
  results.push({
    name: 'advanced_crypto_env_has_HashFunction',
    result: createAdvancedCryptoEnv().has('HashFunction'),
  })

  // --- Miller-Rabin ---
  results.push({
    name: 'millerRabin_identifies_primes',
    result: millerRabin(2) && millerRabin(3) && millerRabin(7919) && millerRabin(65537),
  })
  results.push({
    name: 'millerRabin_rejects_composites',
    result: !millerRabin(4) && !millerRabin(9) && !millerRabin(7917),
  })

  // --- isPrime ---
  results.push({
    name: 'isPrime_first_ten_primes',
    result: [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].every(p => isPrime(p)),
  })
  results.push({
    name: 'isPrime_rejects_composites',
    result: ![4, 6, 8, 9, 10, 12, 14, 15, 16].some(p => isPrime(p)),
  })

  // --- nextPrime ---
  results.push({
    name: 'nextPrime_after_small_numbers',
    result: nextPrime(1) === 2 && nextPrime(2) === 3 && nextPrime(4) === 5 && nextPrime(6) === 7,
  })

  // --- SHA-256 ---
  results.push({
    name: 'sha256_deterministic',
    result: sha256('hello') === sha256('hello') && sha256('') === sha256(''),
  })
  results.push({
    name: 'sha256_different_inputs',
    result: sha256('hello') !== sha256('world') && sha256('foo') !== sha256('bar'),
  })
  results.push({
    name: 'sha256_empty_string_length',
    result: sha256('').length === 64, // 256 bits = 64 hex chars
  })
  results.push({
    name: 'sha256_known_vector',
    result: sha256('') === 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
  })

  // --- HMAC ---
  results.push({
    name: 'hmac_deterministic',
    result: hmac('key', 'message') === hmac('key', 'message'),
  })
  results.push({
    name: 'hmac_key_sensitivity',
    result: hmac('key1', 'message') !== hmac('key2', 'message'),
  })
  results.push({
    name: 'hmac_message_sensitivity',
    result: hmac('key', 'msg1') !== hmac('key', 'msg2'),
  })

  // --- RSA BigInt ---
  results.push({
    name: 'rsa_bigint_roundtrip_8bit',
    result: (() => {
      const keys = rsaKeygen(8)
      const message = 42n
      const ct = rsaEncrypt(message, keys.e, keys.n)
      const pt = rsaDecrypt(ct, keys.d, keys.n)
      return pt === message
    })(),
  })
  results.push({
    name: 'rsa_bigint_roundtrip_multiple_messages',
    result: (() => {
      const keys = rsaKeygen(8)
      return [1n, 10n, 42n, 99n].every(m => {
        const ct = rsaEncrypt(m, keys.e, keys.n)
        const pt = rsaDecrypt(ct, keys.d, keys.n)
        return pt === m
      })
    })(),
  })
  results.push({
    name: 'rsa_bigint_key_relationship',
    result: (() => {
      const keys = rsaKeygen(8)
      // e * d should be congruent to 1 mod phi(n), but we don't have phi here.
      // Instead verify: (m^e)^d mod n = m for some message
      const m = 7n
      return rsaDecrypt(rsaEncrypt(m, keys.e, keys.n), keys.d, keys.n) === m
    })(),
  })

  // --- Elliptic Curve ---
  results.push({
    name: 'ec_scalar_mul_identity',
    result: (() => {
      // secp256k1-like small curve: y^2 = x^3 + 2x + 3 mod 97
      // G = (3, 6) is on the curve: 6^2 = 36, 3^3 + 2*3 + 3 = 27+6+3 = 36 mod 97
      const curve = { a: 2n, b: 3n, p: 97n }
      const G = { x: 3n, y: 6n }
      // k*G for k=1 should be G itself
      const P = ecScalarMul(1n, G, curve)
      return P !== null && P.x === 3n && P.y === 6n
    })(),
  })
  results.push({
    name: 'ec_distributive_law',
    result: (() => {
      // (a+b)*G = a*G + b*G
      const curve = { a: 2n, b: 3n, p: 97n }
      const G = { x: 3n, y: 6n }
      const aG = ecScalarMul(3n, G, curve)!
      const bG = ecScalarMul(5n, G, curve)!
      const abG = ecAdd(aG, bG, curve.a, curve.p)
      const direct = ecScalarMul(8n, G, curve)
      return abG !== null && direct !== null && abG.x === direct.x && abG.y === direct.y
    })(),
  })
  results.push({
    name: 'ec_keygen_produces_valid_point',
    result: (() => {
      const curve = { a: 2n, b: 3n, p: 97n }
      const G = { x: 3n, y: 6n }
      const keypair = ellipticCurveKeygen(curve, G)
      // Public key should satisfy the curve equation: y^2 = x^3 + ax + b mod p
      const lhs = (keypair.public.y * keypair.public.y) % curve.p
      const rhs = (keypair.public.x * keypair.public.x * keypair.public.x + curve.a * keypair.public.x + curve.b) % curve.p
      return lhs === rhs
    })(),
  })
  results.push({
    name: 'ec_keygen_public_matches_private',
    result: (() => {
      const curve = { a: 2n, b: 3n, p: 97n }
      const G = { x: 3n, y: 6n }
      const keypair = ellipticCurveKeygen(curve, G)
      const expected = ecScalarMul(keypair.private, G, curve)
      return expected !== null && expected.x === keypair.public.x && expected.y === keypair.public.y
    })(),
  })

  // --- Cross-cutting theorems ---
  results.push({
    name: 'hash_then_hmac_independence',
    result: sha256('keymessage') !== hmac('key', 'message'),
  })

  return results
}
