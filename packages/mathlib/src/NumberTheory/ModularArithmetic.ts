/**
 * Modular Arithmetic: advanced modular operations, CRT, discrete log, etc.
 * Inspired by mathlib4's NumberTheory.ModularArithmetic
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createModularArithmeticEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ModRing', eSort(lvlSucc(lvlZero)))
  env.axiom('ChineseRemainder', eSort(lvlSucc(lvlZero)))
  env.axiom('EulerTotient', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Helper: GCD for bigint
// ---------------------------------------------------------------------------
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

// ---------------------------------------------------------------------------
// Helper: primality test (number)
// ---------------------------------------------------------------------------
function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Helper: prime factorization (number)
// ---------------------------------------------------------------------------
function primeFactors(n: number): Map<number, number> {
  const factors = new Map<number, number>()
  if (n <= 1) return factors
  let remaining = n
  for (let d = 2; d * d <= remaining; d++) {
    while (remaining % d === 0) {
      factors.set(d, (factors.get(d) ?? 0) + 1)
      remaining = remaining / d
    }
  }
  if (remaining > 1) {
    factors.set(remaining, (factors.get(remaining) ?? 0) + 1)
  }
  return factors
}

// ---------------------------------------------------------------------------
// Modular exponentiation: base^exp mod m
// ---------------------------------------------------------------------------
export function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod === 1n) return 0n
  let result = 1n
  base = ((base % mod) + mod) % mod
  while (exp > 0n) {
    if (exp % 2n === 1n) {
      result = (result * base) % mod
    }
    exp = exp / 2n
    base = (base * base) % mod
  }
  return result
}

// ---------------------------------------------------------------------------
// Extended Euclidean algorithm: returns [gcd, x, y] with a*x + b*y = gcd
// ---------------------------------------------------------------------------
function extendedGcd(a: bigint, b: bigint): [bigint, bigint, bigint] {
  if (a === 0n) return [b, 0n, 1n]
  const [g, x1, y1] = extendedGcd(b % a, a)
  return [g, y1 - (b / a) * x1, x1]
}

// ---------------------------------------------------------------------------
// Modular inverse: returns a^(-1) mod m, or null if it does not exist
// ---------------------------------------------------------------------------
export function modInverse(a: bigint, m: bigint): bigint | null {
  a = ((a % m) + m) % m
  const [g, x] = extendedGcd(a, m)
  if (g !== 1n) return null
  return ((x % m) + m) % m
}

// ---------------------------------------------------------------------------
// Euler's totient function phi(n)
// ---------------------------------------------------------------------------
export function eulerTotient(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1
  let result = n
  let remaining = n
  for (let p = 2; p * p <= remaining; p++) {
    if (remaining % p === 0) {
      while (remaining % p === 0) {
        remaining = remaining / p
      }
      result -= result / p
    }
  }
  if (remaining > 1) {
    result -= result / remaining
  }
  return result
}

// ---------------------------------------------------------------------------
// Carmichael function lambda(n): smallest m > 0 such that a^m = 1 (mod n)
// for all a coprime to n.
// ---------------------------------------------------------------------------
export function carmichael(n: number): number {
  if (n <= 0) return 0
  if (n === 1) return 1

  const factors = primeFactors(n)
  let lambda = 1

  for (const [p, k] of factors) {
    let lambdaP: number
    if (p === 2 && k >= 3) {
      // lambda(2^k) = 2^(k-2) for k >= 3
      lambdaP = Math.pow(2, k - 2)
    } else if (p === 2 && k === 2) {
      lambdaP = 2
    } else if (p === 2 && k === 1) {
      lambdaP = 1
    } else {
      // lambda(p^k) = p^(k-1) * (p - 1) for odd primes
      lambdaP = Math.pow(p, k - 1) * (p - 1)
    }
    // lambda = lcm(lambda, lambdaP)
    const g = Number(bigGcd(BigInt(lambda), BigInt(lambdaP)))
    lambda = lambda * lambdaP / g
  }

  return lambda
}

// ---------------------------------------------------------------------------
// Chinese Remainder Theorem
// Given remainders r_i and moduli m_i, find x such that x = r_i (mod m_i).
// Returns null if the system is inconsistent.
// ---------------------------------------------------------------------------
export function chineseRemainder(remainders: bigint[], moduli: bigint[]): bigint | null {
  if (remainders.length !== moduli.length || remainders.length === 0) return null

  let currentRemainder = remainders[0]
  let currentModulus = moduli[0]

  for (let i = 1; i < remainders.length; i++) {
    const [g, m1Inv] = extendedGcdInternal(currentModulus, moduli[i])
    const r2 = remainders[i]
    const m2 = moduli[i]

    if ((r2 - currentRemainder) % g !== 0n) return null

    const lcm = (currentModulus / g) * m2
    const diff = r2 - currentRemainder
    const factor = diff / g
    currentRemainder = currentRemainder + currentModulus * ((factor * m1Inv) % (m2 / g))
    currentRemainder = ((currentRemainder % lcm) + lcm) % lcm
    currentModulus = lcm
  }

  return ((currentRemainder % currentModulus) + currentModulus) % currentModulus
}

// Internal extended GCD that returns [gcd, x] (we only need x)
function extendedGcdInternal(a: bigint, b: bigint): [bigint, bigint] {
  let oldR = a, r = b
  let oldS = 1n, s = 0n
  while (r !== 0n) {
    const q = oldR / r
    const tempR = r; r = oldR - q * r; oldR = tempR
    const tempS = s; s = oldS - q * s; oldS = tempS
  }
  return [oldR, oldS]
}

// ---------------------------------------------------------------------------
// Check if g is a primitive root modulo p (p must be prime)
// ---------------------------------------------------------------------------
export function isPrimitiveRoot(g: bigint, p: bigint): boolean {
  if (p <= 1n) return false
  g = ((g % p) + p) % p
  if (g <= 1n) return false

  const phi = BigInt(eulerTotient(Number(p)))

  // Factor phi
  const factors = primeFactors(Number(phi))
  for (const q of factors.keys()) {
    if (modPow(g, phi / BigInt(q), p) === 1n) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Baby-step Giant-step: discrete logarithm
// Find x such that g^x = h (mod p)
// Returns null if no solution exists
// ---------------------------------------------------------------------------
export function discreteLog(g: bigint, h: bigint, p: bigint): bigint | null {
  if (p <= 1n) return null
  g = ((g % p) + p) % p
  h = ((h % p) + p) % p

  const n = sqrtFloor(p) + 1n

  // Baby step: build table of g^j -> j
  const table = new Map<bigint, bigint>()
  let power = 1n
  for (let j = 0n; j < n; j++) {
    if (!table.has(power)) {
      table.set(power, j)
    }
    power = (power * g) % p
  }

  // Giant step: g^(-n)
  const gInvN = modPow(g, p - 1n - n % (p - 1n), p) // g^(-n) mod p via Fermat
  let gamma = h

  for (let i = 0n; i < n; i++) {
    const j = table.get(gamma)
    if (j !== undefined) {
      const x = i * n + j
      // Verify
      if (modPow(g, x, p) === h) return x
    }
    gamma = (gamma * gInvN) % p
  }

  return null
}

function sqrtFloor(n: bigint): bigint {
  if (n < 0n) return 0n
  let x = n
  let y = (x + 1n) / 2n
  while (y < x) {
    x = y
    y = (x + n / x) / 2n
  }
  return x
}

// ---------------------------------------------------------------------------
// Check if a is a quadratic residue modulo p (p must be prime)
// ---------------------------------------------------------------------------
export function quadraticResidue(a: bigint, p: bigint): boolean {
  if (p <= 2n) return true
  a = ((a % p) + p) % p
  if (a === 0n) return true
  // Euler's criterion: a is QR mod p iff a^((p-1)/2) = 1 (mod p)
  return modPow(a, (p - 1n) / 2n, p) === 1n
}

// ---------------------------------------------------------------------------
// Jacobi symbol (a/n) for odd positive n
// ---------------------------------------------------------------------------
export function jacobiSymbol(a: bigint, n: bigint): number {
  if (n <= 0n || n % 2n === 0n) {
    throw new Error('n must be odd and positive')
  }

  a = ((a % n) + n) % n
  let result = 1

  while (a !== 0n) {
    // Remove factors of 2
    while (a % 2n === 0n) {
      a = a / 2n
      if (n % 8n === 3n || n % 8n === 5n) {
        result = -result
      }
    }

    // Swap a and n
    const tmp = a; a = n; n = tmp

    // Apply quadratic reciprocity
    if (a % 4n === 3n && n % 4n === 3n) {
      result = -result
    }

    a = a % n
  }

  return n === 1n ? result : 0
}

// ---------------------------------------------------------------------------
// Tonelli-Shanks algorithm: modular square root
// Find x such that x^2 = a (mod p), p prime
// Returns null if a is not a QR mod p
// ---------------------------------------------------------------------------
export function modSqrt(a: bigint, p: bigint): bigint | null {
  if (p === 2n) return ((a % 2n) + 2n) % 2n
  a = ((a % p) + p) % p
  if (a === 0n) return 0n

  // Check if a is a QR
  if (!quadraticResidue(a, p)) return null

  // Simple case: p = 3 (mod 4)
  if (p % 4n === 3n) {
    return modPow(a, (p + 1n) / 4n, p)
  }

  // Factor out powers of 2 from p - 1: p - 1 = Q * 2^S
  let S = 0n
  let Q = p - 1n
  while (Q % 2n === 0n) {
    Q = Q / 2n
    S++
  }

  // Find a quadratic non-residue z
  let z = 2n
  while (quadraticResidue(z, p)) {
    z++
  }

  let M = S
  let c = modPow(z, Q, p)
  let t = modPow(a, Q, p)
  let R = modPow(a, (Q + 1n) / 2n, p)

  while (true) {
    if (t === 1n) return R

    // Find the least i such that t^(2^i) = 1 (mod p)
    let i = 0n
    let temp = t
    while (temp !== 1n) {
      temp = (temp * temp) % p
      i++
    }

    const b = modPow(c, modPow(2n, M - i - 1n, p - 1n), p)
    M = i
    c = (b * b) % p
    t = (t * c) % p
    R = (R * b) % p
  }
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

function fermatLittleTheorem(p: number, a: number): boolean {
  if (!isPrime(p) || a % p === 0) return true
  const pb = BigInt(p)
  const ab = BigInt(a)
  return modPow(ab, pb - 1n, pb) === 1n
}

function eulerTheorem(n: number, a: number): boolean {
  const g = bigGcd(BigInt(a), BigInt(n))
  if (g !== 1n) return true
  const phi = BigInt(eulerTotient(n))
  return modPow(BigInt(a), phi, BigInt(n)) === 1n
}

function carmichaelTheorem(n: number, a: number): boolean {
  const g = bigGcd(BigInt(a), BigInt(n))
  if (g !== 1n) return true
  const lambda = BigInt(carmichael(n))
  return modPow(BigInt(a), lambda, BigInt(n)) === 1n
}

function crtCorrectness(): boolean {
  // x = 2 (mod 3), x = 3 (mod 5), x = 2 (mod 7) => x = 23
  const result = chineseRemainder([2n, 3n, 2n], [3n, 5n, 7n])
  if (result === null) return false
  return result === 23n
}

function crtConsistency(): boolean {
  // x = 1 (mod 2), x = 2 (mod 4) is inconsistent since 2 mod 2 != 1
  const result = chineseRemainder([1n, 2n], [2n, 4n])
  return result === null
}

function primitiveRootCorrectness(): boolean {
  // 3 is a primitive root mod 7
  if (!isPrimitiveRoot(3n, 7n)) return false
  // 2 is a primitive root mod 5
  if (!isPrimitiveRoot(2n, 5n)) return false
  // 2 is a primitive root mod 11
  if (!isPrimitiveRoot(2n, 11n)) return false
  // 1 is never a primitive root
  if (isPrimitiveRoot(1n, 7n)) return false
  return true
}

function discreteLogCorrectness(): boolean {
  // 3^x = 2 (mod 7) => x = 2
  const x = discreteLog(3n, 2n, 7n)
  if (x !== 2n) return false
  // Verify: 3^2 = 9 = 2 (mod 7) ✓

  // 2^x = 3 (mod 5) => x = 3
  const y = discreteLog(2n, 3n, 5n)
  if (y !== 3n) return false

  return true
}

function tonelliShanksCorrectness(): boolean {
  // sqrt(2) mod 7: 3^2 = 9 = 2 (mod 7) or 4^2 = 16 = 2 (mod 7)
  const r1 = modSqrt(2n, 7n)
  if (r1 === null) return false
  if ((r1 * r1) % 7n !== 2n) return false

  // sqrt(4) mod 13: 11^2 = 121 = 4 (mod 13) or 2^2 = 4
  const r2 = modSqrt(4n, 13n)
  if (r2 === null) return false
  if ((r2 * r2) % 13n !== 4n) return false

  return true
}

function jacobiConsistency(): boolean {
  // (2/15) = 1
  if (jacobiSymbol(2n, 15n) !== 1) return false
  // (5/3) = (2/3) = -1
  if (jacobiSymbol(5n, 3n) !== -1) return false
  // (1/n) = 1 for any odd n > 0
  if (jacobiSymbol(1n, 9n) !== 1) return false
  // (0/n) = 0
  if (jacobiSymbol(0n, 7n) !== 0) return false
  return true
}

function modInverseIdentity(): boolean {
  // 3^(-1) mod 7 = 5 because 3*5 = 15 = 1 (mod 7)
  const inv = modInverse(3n, 7n)
  if (inv !== 5n) return false
  // 7^(-1) mod 11 = 8 because 7*8 = 56 = 1 (mod 11)
  const inv2 = modInverse(7n, 11n)
  if (inv2 !== 8n) return false
  // No inverse for 2 mod 4
  if (modInverse(2n, 4n) !== null) return false
  return true
}

function eulerTotientValues(): boolean {
  // phi(1) = 1
  if (eulerTotient(1) !== 1) return false
  // phi(7) = 6 (prime)
  if (eulerTotient(7) !== 6) return false
  // phi(12) = 4
  if (eulerTotient(12) !== 4) return false
  // phi(30) = 8
  if (eulerTotient(30) !== 8) return false
  return true
}

function carmichaelValues(): boolean {
  // lambda(8) = 2
  if (carmichael(8) !== 2) return false
  // lambda(15) = 4 = lcm(lambda(3), lambda(5)) = lcm(2, 4) = 4
  if (carmichael(15) !== 4) return false
  // lambda(7) = 6 (prime, same as phi)
  if (carmichael(7) !== 6) return false
  // lambda(12) = 2 = lcm(lambda(4), lambda(3)) = lcm(2, 2) = 2
  if (carmichael(12) !== 2) return false
  return true
}

function quadraticResidueCorrectness(): boolean {
  // 2 is QR mod 7: 3^2 = 9 = 2 (mod 7)
  if (!quadraticResidue(2n, 7n)) return false
  // 3 is not QR mod 7
  if (quadraticResidue(3n, 7n)) return false
  // 4 is QR mod 13: 2^2 = 4 (mod 13)
  if (!quadraticResidue(4n, 13n)) return false
  return true
}

export function runModularArithmeticTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'fermat_little_7_3', result: fermatLittleTheorem(7, 3) },
    { name: 'fermat_little_11_2', result: fermatLittleTheorem(11, 2) },
    { name: 'euler_theorem_15_7', result: eulerTheorem(15, 7) },
    { name: 'euler_theorem_12_5', result: eulerTheorem(12, 5) },
    { name: 'carmichael_theorem_15_7', result: carmichaelTheorem(15, 7) },
    { name: 'crt_correctness', result: crtCorrectness() },
    { name: 'crt_consistency', result: crtConsistency() },
    { name: 'primitive_root', result: primitiveRootCorrectness() },
    { name: 'discrete_log', result: discreteLogCorrectness() },
    { name: 'tonelli_shanks', result: tonelliShanksCorrectness() },
    { name: 'jacobi_consistency', result: jacobiConsistency() },
    { name: 'mod_inverse_identity', result: modInverseIdentity() },
    { name: 'euler_totient_values', result: eulerTotientValues() },
    { name: 'carmichael_values', result: carmichaelValues() },
    { name: 'quadratic_residue', result: quadraticResidueCorrectness() },
  ]
}
