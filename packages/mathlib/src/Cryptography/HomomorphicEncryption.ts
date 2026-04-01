/**
 * Cryptography: Homomorphic Encryption
 * Paillier-like additively homomorphic scheme, RSA multiplicative homomorphism,
 * lattice-based encryption basics, noise growth analysis.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createHomomorphicEncryptionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Ciphertext', eSort(lvlSucc(lvlZero)))
  env.axiom('PublicKey', eSort(lvlSucc(lvlZero)))
  env.axiom('NoiseBudget', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Utility helpers
// ============================================================================

/** Modular exponentiation using BigInt */
function bigModPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod === 1n) return 0n
  let b = ((base % mod) + mod) % mod
  let e = exp
  let result = 1n
  while (e > 0n) {
    if (e & 1n) result = (result * b) % mod
    e >>= 1n
    b = (b * b) % mod
  }
  return result
}

/** Extended GCD: returns { gcd, x, y } with a*x + b*y = gcd */
function extendedGcd(a: bigint, b: bigint): { gcd: bigint; x: bigint; y: bigint } {
  if (a === 0n) return { gcd: b, x: 0n, y: 1n }
  const r = extendedGcd(b % a, a)
  return { gcd: r.gcd, x: r.y - (b / a) * r.x, y: r.x }
}

/** BigInt modular inverse */
function bigModInverse(a: bigint, m: bigint): bigint {
  const { gcd, x } = extendedGcd(((a % m) + m) % m, m)
  if (gcd !== 1n) throw new Error('Modular inverse does not exist')
  return ((x % m) + m) % m
}

/** GCD */
function gcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a
  b = b < 0n ? -b : b
  while (b !== 0n) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

/** Check primality (simple trial division for small primes) */
function isPrime(n: bigint): boolean {
  if (n < 2n) return false
  if (n < 4n) return true
  if (n % 2n === 0n || n % 3n === 0n) return false
  for (let i = 5n; i * i <= n; i += 6n) {
    if (n % i === 0n || n % (i + 2n) === 0n) return false
  }
  return true
}

/** LCM */
function lcm(a: bigint, b: bigint): bigint {
  if (a === 0n || b === 0n) return 0n
  return (a / gcd(a, b)) * b
}

// ============================================================================
// Paillier Cryptosystem (Additively Homomorphic)
// ============================================================================

export interface PaillierPublicKey {
  n: bigint
  n2: bigint  // n^2
  g: bigint
}

export interface PaillierPrivateKey {
  lambda: bigint  // lcm(p-1, q-1)
  mu: bigint      // L(g^lambda mod n^2)^-1 mod n
  n: bigint
  n2: bigint
  p: bigint
  q: bigint
}

/** L function: L(x) = (x - 1) / n */
function L(x: bigint, n: bigint): bigint {
  return (x - 1n) / n
}

/**
 * Generate Paillier key pair from two primes p and q.
 * n = p*q, g = n+1 (simple generator choice), lambda = lcm(p-1, q-1).
 */
export function paillierKeygen(p: bigint, q: bigint): { public: PaillierPublicKey; private: PaillierPrivateKey } {
  const n = p * q
  const n2 = n * n
  const g = n + 1n  // g = n + 1 always satisfies gcd(g^lambda mod n^2, n) = 1

  const lambda = lcm(p - 1n, q - 1n)
  const gLambda = bigModPow(g, lambda, n2)
  const mu = bigModInverse(L(gLambda, n), n)

  return {
    public: { n, n2, g },
    private: { lambda, mu, n, n2, p, q },
  }
}

/**
 * Paillier encrypt: c = g^m * r^n mod n^2
 * @param m - plaintext (must be in [0, n))
 * @param r - random nonce (must be in [1, n) and coprime to n)
 */
export function paillierEncrypt(m: bigint, pub: PaillierPublicKey, r: bigint): bigint {
  // c = g^m * r^n mod n^2
  const gm = bigModPow(pub.g, m, pub.n2)
  const rn = bigModPow(r, pub.n, pub.n2)
  return (gm * rn) % pub.n2
}

/**
 * Paillier decrypt: m = L(c^lambda mod n^2) * mu mod n
 */
export function paillierDecrypt(c: bigint, priv: PaillierPrivateKey): bigint {
  const cLambda = bigModPow(c, priv.lambda, priv.n2)
  return (L(cLambda, priv.n) * priv.mu) % priv.n
}

/**
 * Paillier additively homomorphic property:
 * E(m1) * E(m2) mod n^2 = E(m1 + m2 mod n)
 */
export function paillierAdd(c1: bigint, c2: bigint, pub: PaillierPublicKey): bigint {
  return (c1 * c2) % pub.n2
}

/**
 * Paillier scalar multiplication:
 * c^k mod n^2 = E(k * m mod n) when c = E(m)
 */
export function paillierScalarMul(c: bigint, k: bigint, pub: PaillierPublicKey): bigint {
  return bigModPow(c, k, pub.n2)
}

// ============================================================================
// RSA Multiplicative Homomorphism
// ============================================================================

export interface RSAPublicKey {
  e: bigint
  n: bigint
}

export interface RSAPrivateKey {
  d: bigint
  n: bigint
}

/**
 * Generate RSA key pair from primes p, q and public exponent e.
 */
export function rsaKeygen(p: bigint, q: bigint, e: bigint = 65537n): { public: RSAPublicKey; private: RSAPrivateKey } {
  const n = p * q
  const phi = (p - 1n) * (q - 1n)
  const d = bigModInverse(e, phi)
  return {
    public: { e, n },
    private: { d, n },
  }
}

/** RSA encrypt: c = m^e mod n */
export function rsaEncrypt(m: bigint, pub: RSAPublicKey): bigint {
  return bigModPow(m, pub.e, pub.n)
}

/** RSA decrypt: m = c^d mod n */
export function rsaDecrypt(c: bigint, priv: RSAPrivateKey): bigint {
  return bigModPow(c, priv.d, priv.n)
}

/**
 * RSA multiplicative homomorphism:
 * E(m1) * E(m2) mod n = E(m1 * m2 mod n)
 */
export function rsaMultiply(c1: bigint, c2: bigint, n: bigint): bigint {
  return (c1 * c2) % n
}

// ============================================================================
// Lattice-Based Encryption Basics (Simple GSW-like)
// ============================================================================

/**
 * A toy lattice-based encryption scheme based on Learning With Errors (LWE).
 * Secret key s, public key A, b = A*s + e where e is small noise.
 */

export interface LWEParams {
  n: number      // dimension
  q: number      // modulus
  noiseBound: number  // max absolute noise
}

export interface LWESecretKey {
  s: number[]    // secret vector of length n
  params: LWEParams
}

export interface LWEPublicKey {
  A: number[][]  // m x n matrix
  b: number[]    // m-vector, b = A*s + e mod q
  params: LWEParams
}

/** Generate random vector with entries in [0, q) */
function randomVector(n: number, q: number, seed: number): number[] {
  const v: number[] = []
  let s = seed
  for (let i = 0; i < n; i++) {
    s = (s * 1103515245 + 12345) & 0x7fffffff
    v.push(s % q)
  }
  return v
}

/** Generate small noise vector with entries in [-noiseBound, noiseBound] */
function noiseVector(m: number, bound: number, seed: number): number[] {
  const v: number[] = []
  let s = seed
  for (let i = 0; i < m; i++) {
    s = (s * 1103515245 + 12345) & 0x7fffffff
    v.push((s % (2 * bound + 1)) - bound)
  }
  return v
}

/**
 * Generate LWE key pair.
 */
export function lweKeygen(params: LWEParams, seed: number = 42): { public: LWEPublicKey; private: LWESecretKey } {
  const { n, q, noiseBound } = params
  const m = n * 2 // number of LWE samples

  // Secret key: random vector
  const s = randomVector(n, q, seed)

  // Public key: A is m x n, b = A*s + e mod q
  const A: number[][] = []
  let currentSeed = seed + 1000
  for (let i = 0; i < m; i++) {
    A.push(randomVector(n, q, currentSeed))
    currentSeed += 100
  }

  const e = noiseVector(m, noiseBound, seed + 2000)

  // b = A*s + e mod q
  const b: number[] = []
  for (let i = 0; i < m; i++) {
    let dot = 0
    for (let j = 0; j < n; j++) {
      dot += A[i][j] * s[j]
    }
    b.push(((dot + e[i]) % q + q) % q)
  }

  return {
    public: { A, b, params },
    private: { s, params },
  }
}

/**
 * LWE encrypt a single bit.
 * c = (a, b') where a is random row selection, b' = a*s + m*floor(q/2) + e' mod q
 */
export function lweEncryptBit(bit: number, pub: LWEPublicKey, seed: number = 999): { a: number[]; b: number } {
  const { n, q, noiseBound } = pub.params
  const m = pub.b.length

  // Pick a random combination of public key rows
  const coefficients: number[] = []
  let s = seed
  for (let i = 0; i < m; i++) {
    s = (s * 1103515245 + 12345) & 0x7fffffff
    coefficients.push(s % 2) // binary coefficients
  }

  // a = sum of selected rows of A
  const a: number[] = new Array(n).fill(0)
  for (let i = 0; i < m; i++) {
    if (coefficients[i] === 1) {
      for (let j = 0; j < n; j++) {
        a[j] = (a[j] + pub.A[i][j]) % q
      }
    }
  }

  // b' = sum of selected b_i + bit * floor(q/2) + small noise
  let bPrime = 0
  for (let i = 0; i < m; i++) {
    if (coefficients[i] === 1) {
      bPrime = (bPrime + pub.b[i]) % q
    }
  }
  const smallNoise = (seed % 3) - 1 // noise in {-1, 0, 1}
  bPrime = (bPrime + bit * Math.floor(q / 2) + smallNoise + q) % q

  return { a, b: bPrime }
}

/**
 * LWE decrypt: compute <a, s> mod q, compare to b.
 * If b - <a,s> is closer to 0 than to q/2, bit = 0; else bit = 1.
 */
export function lweDecryptBit(cipher: { a: number[]; b: number }, priv: LWESecretKey): number {
  const { q } = priv.params
  let dot = 0
  for (let j = 0; j < priv.s.length; j++) {
    dot += cipher.a[j] * priv.s[j]
  }
  const diff = ((cipher.b - dot) % q + q) % q
  // If diff is closer to q/2 than to 0, bit is 1
  return diff > q / 4 && diff < (3 * q) / 4 ? 1 : 0
}

// ============================================================================
// Noise Growth Analysis
// ============================================================================

/**
 * Compute the noise in a Paillier ciphertext after homomorphic operations.
 * After k additions, noise grows as O(k * n) approximately.
 * After scalar multiplication by s, noise grows as O(s).
 */
export function estimatePaillierNoise(numAdditions: number, scalarFactor: number, n: bigint): bigint {
  // Rough estimate: noise is bounded by numAdditions * n * scalarFactor
  return BigInt(numAdditions) * n * BigInt(scalarFactor)
}

/**
 * Compute the noise budget for LWE.
 * Returns the number of operations possible before noise exceeds the decryption threshold.
 */
export function lweNoiseBudget(params: LWEParams): number {
  // Decryption works if |noise| < q/4
  // Each homomorphic add doubles noise roughly, each multiply squares it.
  // Budget = log2(q / (4 * initialNoise))
  const threshold = params.q / 4
  const initialNoise = params.noiseBound
  if (initialNoise <= 0) return Infinity
  return Math.floor(Math.log2(threshold / initialNoise))
}

/**
 * Compute L1 norm of noise vector.
 */
export function noiseNorm(noise: number[]): number {
  return noise.reduce((sum, x) => sum + Math.abs(x), 0)
}

/**
 * Check if noise is within decryption threshold.
 */
export function noiseWithinThreshold(noise: number[], q: number): boolean {
  const maxNoise = Math.max(...noise.map(x => Math.abs(x)))
  return maxNoise < q / 4
}

// ============================================================================
// Theorems
// ============================================================================

export function runHomomorphicEncryptionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Paillier: encrypt/decrypt roundtrip ---
  {
    const { public: pub, private: priv } = paillierKeygen(61n, 53n)
    const m = 42n
    const r = 7n // random nonce coprime to n
    const c = paillierEncrypt(m, pub, r)
    const decrypted = paillierDecrypt(c, priv)
    results.push({
      name: 'paillier_roundtrip',
      result: decrypted === m,
    })
  }

  // --- Paillier: additive homomorphism ---
  {
    const { public: pub, private: priv } = paillierKeygen(61n, 53n)
    const m1 = 10n
    const m2 = 20n
    const r1 = 7n
    const r2 = 11n
    const c1 = paillierEncrypt(m1, pub, r1)
    const c2 = paillierEncrypt(m2, pub, r2)
    const cSum = paillierAdd(c1, c2, pub)
    const decryptedSum = paillierDecrypt(cSum, priv)
    results.push({
      name: 'paillier_additive_homomorphism',
      result: decryptedSum === (m1 + m2) % pub.n,
    })
  }

  // --- Paillier: scalar multiplication ---
  {
    const { public: pub, private: priv } = paillierKeygen(61n, 53n)
    const m = 5n
    const k = 7n
    const r = 13n
    const c = paillierEncrypt(m, pub, r)
    const cScaled = paillierScalarMul(c, k, pub)
    const decrypted = paillierDecrypt(cScaled, priv)
    results.push({
      name: 'paillier_scalar_mul',
      result: decrypted === (k * m) % pub.n,
    })
  }

  // --- Paillier: encrypt 0 ---
  {
    const { public: pub, private: priv } = paillierKeygen(61n, 53n)
    const c = paillierEncrypt(0n, pub, 3n)
    const decrypted = paillierDecrypt(c, priv)
    results.push({
      name: 'paillier_encrypt_zero',
      result: decrypted === 0n,
    })
  }

  // --- RSA: encrypt/decrypt roundtrip ---
  {
    const { public: pub, private: priv } = rsaKeygen(61n, 53n)
    const m = 42n
    const c = rsaEncrypt(m, pub)
    const decrypted = rsaDecrypt(c, priv)
    results.push({
      name: 'rsa_roundtrip',
      result: decrypted === m,
    })
  }

  // --- RSA: multiplicative homomorphism ---
  {
    const { public: pub, private: priv } = rsaKeygen(61n, 53n)
    const m1 = 7n
    const m2 = 11n
    const c1 = rsaEncrypt(m1, pub)
    const c2 = rsaEncrypt(m2, pub)
    const cProd = rsaMultiply(c1, c2, pub.n)
    const decrypted = rsaDecrypt(cProd, priv)
    results.push({
      name: 'rsa_multiplicative_homomorphism',
      result: decrypted === (m1 * m2) % pub.n,
    })
  }

  // --- LWE: encrypt/decrypt roundtrip for bit 0 ---
  {
    const params: LWEParams = { n: 4, q: 97, noiseBound: 2 }
    const { public: pub, private: priv } = lweKeygen(params, 42)
    const cipher = lweEncryptBit(0, pub, 123)
    const decrypted = lweDecryptBit(cipher, priv)
    results.push({
      name: 'lwe_roundtrip_bit0',
      result: decrypted === 0,
    })
  }

  // --- LWE: encrypt/decrypt roundtrip for bit 1 ---
  {
    const params: LWEParams = { n: 4, q: 97, noiseBound: 2 }
    const { public: pub, private: priv } = lweKeygen(params, 42)
    const cipher = lweEncryptBit(1, pub, 456)
    const decrypted = lweDecryptBit(cipher, priv)
    results.push({
      name: 'lwe_roundtrip_bit1',
      result: decrypted === 1,
    })
  }

  // --- Noise budget is positive for reasonable parameters ---
  {
    const params: LWEParams = { n: 4, q: 97, noiseBound: 2 }
    const budget = lweNoiseBudget(params)
    results.push({
      name: 'lwe_noise_budget_positive',
      result: budget > 0,
    })
  }

  // --- Noise within threshold ---
  {
    const noise = [1, -1, 2, 0, -2, 1]
    results.push({
      name: 'noise_within_threshold',
      result: noiseWithinThreshold(noise, 97),
    })
  }

  // --- Noise norm ---
  {
    const noise = [1, -2, 3]
    results.push({
      name: 'noise_norm',
      result: noiseNorm(noise) === 6,
    })
  }

  return results
}
