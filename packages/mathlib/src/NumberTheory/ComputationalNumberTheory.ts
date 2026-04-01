/**
 * Computational Number Theory: primality testing, factoring algorithms,
 * discrete logarithm, modular square root, Chinese Remainder Theorem
 * Inspired by mathlib4's NumberTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createComputationalNumberTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Prime', eSort(lvlSucc(lvlZero)))
  env.axiom('Factorization', eSort(lvlSucc(lvlZero)))
  env.axiom('DiscreteLog', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Modular arithmetic helpers
// ---------------------------------------------------------------------------

function mod(a: number, n: number): number {
  return ((a % n) + n) % n
}

function modPow(base: number, exp: number, n: number): number {
  if (n === 1) return 0
  let result = 1
  base = mod(base, n)
  while (exp > 0) {
    if (exp % 2 === 1) result = mod(result * base, n)
    exp = Math.floor(exp / 2)
    base = mod(base * base, n)
  }
  return result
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

function extendedGcd(a: number, b: number): { gcd: number; x: number; y: number } {
  if (a === 0) return { gcd: b, x: 0, y: 1 }
  const r = extendedGcd(b % a, a)
  return { gcd: r.gcd, x: r.y - Math.floor(b / a) * r.x, y: r.x }
}

function modInverse(a: number, n: number): number {
  const r = extendedGcd(mod(a, n), n)
  if (r.gcd !== 1) throw new Error('modular inverse does not exist')
  return mod(r.x, n)
}

// ---------------------------------------------------------------------------
// Trial division primality test
// ---------------------------------------------------------------------------

export function isPrimeTrialDivision(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Miller-Rabin primality test
// ---------------------------------------------------------------------------

export function millerRabinTest(n: number, k: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0) return false

  // Write n-1 = 2^r * d with d odd
  let r = 0
  let d = n - 1
  while (d % 2 === 0) {
    d /= 2
    r++
  }

  // Deterministic witnesses for small n
  const witnesses: number[] = n < 2047
    ? [2]
    : n < 1373653
      ? [2, 3]
      : n < 25326001
        ? [2, 3, 5]
        : n < 3215031751
          ? [2, 3, 5, 7]
          : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

  const toTest = witnesses.slice(0, Math.min(k, witnesses.length))

  for (const a of toTest) {
    if (a >= n) continue
    let x = modPow(a, d, n)
    if (x === 1 || x === n - 1) continue
    let composite = true
    for (let j = 0; j < r - 1; j++) {
      x = modPow(x, 2, n)
      if (x === n - 1) {
        composite = false
        break
      }
    }
    if (composite) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Pollard's rho factorization
// ---------------------------------------------------------------------------

export function pollardRho(n: number): number {
  if (n <= 1) return n
  if (n % 2 === 0) return 2

  for (let c = 1; c < 100; c++) {
    let x = 2
    let y = 2
    const f = (val: number) => mod(val * val + c, n)
    let d = 1
    while (d === 1) {
      x = f(x)
      y = f(f(y))
      d = gcd(Math.abs(x - y), n)
    }
    if (d !== n) return d
  }
  return n // failed to find factor
}

// ---------------------------------------------------------------------------
// Trial division factorization
// ---------------------------------------------------------------------------

export function trialDivision(n: number): { factor: number; exponent: number }[] {
  if (n <= 1) return []
  const factors: { factor: number; exponent: number }[] = []
  let remaining = n

  for (let p = 2; p * p <= remaining; p++) {
    if (remaining % p === 0) {
      let exp = 0
      while (remaining % p === 0) {
        exp++
        remaining = Math.floor(remaining / p)
      }
      factors.push({ factor: p, exponent: exp })
    }
  }
  if (remaining > 1) {
    factors.push({ factor: remaining, exponent: 1 })
  }
  return factors
}

// ---------------------------------------------------------------------------
// Discrete logarithm (baby-step giant-step)
// ---------------------------------------------------------------------------

export function discreteLogarithm(g: number, h: number, p: number): number {
  const n = p - 1
  const m = Math.ceil(Math.sqrt(n))

  // Baby step: g^j mod p for j = 0..m-1
  const table = new Map<number, number>()
  let power = 1
  for (let j = 0; j < m; j++) {
    table.set(power, j)
    power = mod(power * g, p)
  }

  // Giant step: g^{-m}
  const gInvM = modPow(modInverse(g, p), m, p)

  let gamma = h
  for (let i = 0; i < m; i++) {
    const j = table.get(gamma)
    if (j !== undefined) {
      const result = i * m + j
      if (modPow(g, result, p) === mod(h, p)) {
        return result
      }
    }
    gamma = mod(gamma * gInvM, p)
  }

  return -1 // no solution found
}

// ---------------------------------------------------------------------------
// Modular square root (Tonelli-Shanks)
// ---------------------------------------------------------------------------

export function modularSquareRoot(a: number, p: number): number {
  a = mod(a, p)
  if (a === 0) return 0

  // Check if a is a quadratic residue
  if (modPow(a, (p - 1) / 2, p) !== 1) return -1

  // Simple case: p ≡ 3 (mod 4)
  if (p % 4 === 3) {
    return modPow(a, (p + 1) / 4, p)
  }

  // Tonelli-Shanks algorithm
  let Q = p - 1
  let S = 0
  while (Q % 2 === 0) {
    Q /= 2
    S++
  }

  // Find a non-residue z
  let z = 2
  while (modPow(z, (p - 1) / 2, p) !== p - 1) z++

  let M = S
  let c = modPow(z, Q, p)
  let t = modPow(a, Q, p)
  let R = modPow(a, (Q + 1) / 2, p)

  while (true) {
    if (t === 1) return R
    let i = 1
    let temp = mod(t * t, p)
    while (temp !== 1) {
      temp = mod(temp * temp, p)
      i++
    }
    const b = modPow(c, modPow(2, M - i - 1, p - 1), p)
    M = i
    c = mod(b * b, p)
    t = mod(t * c, p)
    R = mod(R * b, p)
  }
}

// ---------------------------------------------------------------------------
// Chinese Remainder Theorem
// ---------------------------------------------------------------------------

export function chineseRemainderTheorem(remainders: number[], moduli: number[]): number {
  if (remainders.length !== moduli.length || remainders.length === 0) {
    throw new Error('arrays must be non-empty and same length')
  }

  let result = mod(remainders[0], moduli[0])
  let currentMod = moduli[0]

  for (let i = 1; i < remainders.length; i++) {
    const r = extendedGcd(currentMod, moduli[i])
    if (r.gcd !== 1) throw new Error('moduli must be coprime')
    const combined = currentMod * moduli[i]
    result = mod(remainders[i] * currentMod * r.x + result * moduli[i] * r.y, combined)
    currentMod = combined
  }

  return result
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runComputationalNumberTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Trial division correctly identifies small primes
  results.push({
    name: 'trial_division_primes',
    result: [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].every(p => isPrimeTrialDivision(p)),
  })

  // 2. Trial division correctly rejects composites
  results.push({
    name: 'trial_division_composites',
    result: [4, 6, 8, 9, 10, 12, 15, 21, 25, 27].every(n => !isPrimeTrialDivision(n)),
  })

  // 3. Miller-Rabin agrees with trial division for small numbers
  let mrAgree = true
  for (let n = 2; n < 200; n++) {
    if (isPrimeTrialDivision(n) !== millerRabinTest(n, 10)) {
      mrAgree = false
      break
    }
  }
  results.push({ name: 'miller_rabin_agrees', result: mrAgree })

  // 4. Miller-Rabin correctly identifies large primes
  results.push({
    name: 'miller_rabin_large_primes',
    result: millerRabinTest(7919, 10) && millerRabinTest(104729, 10),
  })

  // 5. Pollard's rho finds a factor of 91 = 7 * 13
  const factor91 = pollardRho(91)
  results.push({
    name: 'pollard_rho_91',
    result: factor91 === 7 || factor91 === 13,
  })

  // 6. Pollard's rho finds a factor of 221 = 13 * 17
  const factor221 = pollardRho(221)
  results.push({
    name: 'pollard_rho_221',
    result: factor221 === 13 || factor221 === 17,
  })

  // 7. Trial division factors 360 correctly
  const factors360 = trialDivision(360)
  const product360 = factors360.reduce((s, f) => s * Math.pow(f.factor, f.exponent), 1)
  results.push({
    name: 'trial_division_360',
    result: product360 === 360 && factors360.length === 3 &&
      factors360.some(f => f.factor === 2 && f.exponent === 3) &&
      factors360.some(f => f.factor === 3 && f.exponent === 2) &&
      factors360.some(f => f.factor === 5 && f.exponent === 1),
  })

  // 8. Trial division factors a prime
  const factors17 = trialDivision(17)
  results.push({
    name: 'trial_division_prime',
    result: factors17.length === 1 && factors17[0].factor === 17 && factors17[0].exponent === 1,
  })

  // 9. Discrete logarithm: 2^x ≡ 8 (mod 11) => x = 3
  const dl1 = discreteLogarithm(2, 8, 11)
  results.push({
    name: 'discrete_log_basic',
    result: dl1 === 3,
  })

  // 10. Discrete logarithm: verify g^dl ≡ h (mod p)
  const g = 3, h = 13, p = 17
  const dl2 = discreteLogarithm(g, h, p)
  results.push({
    name: 'discrete_log_verify',
    result: dl2 >= 0 && modPow(g, dl2, p) === h,
  })

  // 11. Modular square root: sqrt(4) mod 7 = 2
  const sqrt4mod7 = modularSquareRoot(4, 7)
  results.push({
    name: 'mod_sqrt_basic',
    result: sqrt4mod7 === 2,
  })

  // 12. Modular square root: result squared ≡ a (mod p)
  const sqrtTest = modularSquareRoot(6, 23)
  results.push({
    name: 'mod_sqrt_verify',
    result: sqrtTest >= 0 && modPow(sqrtTest, 2, 23) === mod(6, 23),
  })

  // 13. CRT: classic example x ≡ 2 (mod 3), x ≡ 3 (mod 5), x ≡ 2 (mod 7)
  const crtResult = chineseRemainderTheorem([2, 3, 2], [3, 5, 7])
  results.push({
    name: 'crt_basic',
    result: crtResult % 3 === 2 && crtResult % 5 === 3 && crtResult % 7 === 2,
  })

  // 14. CRT: two congruences
  const crtResult2 = chineseRemainderTheorem([1, 2], [3, 5])
  results.push({
    name: 'crt_two_congruences',
    result: crtResult2 === 7,
  })

  // 15. Modular square root: non-residue returns -1
  // 3 is a non-residue mod 7: 3^3 = 27 ≡ 6 (mod 7) ≠ 1
  const sqrtNR = modularSquareRoot(3, 7)
  results.push({
    name: 'mod_sqrt_non_residue',
    result: sqrtNR === -1,
  })

  return results
}
