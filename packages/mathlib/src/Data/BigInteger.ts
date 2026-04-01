/**
 * Big Integer Arithmetic: arbitrary precision addition, subtraction,
 * multiplication (Karatsuba), division, modular exponentiation, GCD,
 * primality testing (Miller-Rabin).
 * Inspired by mathlib4's Data.Num and number-theoretic foundations.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createBigIntegerEnv(): Environment {
  const env = Environment.empty()
  env.axiom('BigInteger', eSort(lvlSucc(lvlZero)))
  env.axiom('BigPrime', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Core Representation: sign-magnitude using base 10^9 digits
// ============================================================================

export interface BigInteger {
  sign: 1 | -1
  digits: number[] // least significant first, base 10^9
}

const BASE = 1000000000 // 10^9

/** Create a BigInteger from a number */
export function fromNumber(n: number): BigInteger {
  if (n === 0) return { sign: 1, digits: [0] }
  const sign: 1 | -1 = n >= 0 ? 1 : -1
  let abs = Math.abs(n)
  const digits: number[] = []
  while (abs > 0) {
    digits.push(abs % BASE)
    abs = Math.floor(abs / BASE)
  }
  return { sign, digits }
}

/** Create a BigInteger from a string */
export function fromString(s: string): BigInteger {
  if (s === '0' || s === '-0') return { sign: 1, digits: [0] }
  const sign: 1 | -1 = s.startsWith('-') ? -1 : 1
  const abs = s.startsWith('-') ? s.slice(1) : s
  const digits: number[] = []
  for (let i = abs.length; i > 0; i -= 9) {
    const start = Math.max(0, i - 9)
    digits.push(parseInt(abs.slice(start, i), 10))
  }
  return { sign, digits: normalize(digits) }
}

/** Convert BigInteger to string */
export function toString(a: BigInteger): string {
  if (isZero(a)) return '0'
  const abs = a.digits.map(d => d.toString().padStart(9, '0')).reverse().join('').replace(/^0+/, '')
  return a.sign === -1 ? '-' + abs : abs
}

/** Normalize: remove leading zero digits */
function normalize(digits: number[]): number[] {
  while (digits.length > 1 && digits[digits.length - 1] === 0) {
    digits.pop()
  }
  return digits
}

/** Check if BigInteger is zero */
export function isZero(a: BigInteger): boolean {
  return a.digits.length === 1 && a.digits[0] === 0
}

/** Compare absolute values: returns -1, 0, or 1 */
function compareAbs(a: number[], b: number[]): number {
  if (a.length !== b.length) return a.length > b.length ? 1 : -1
  for (let i = a.length - 1; i >= 0; i--) {
    if (a[i] !== b[i]) return a[i] > b[i] ? 1 : -1
  }
  return 0
}

/** Compare two BigIntegers: returns -1, 0, or 1 */
export function compare(a: BigInteger, b: BigInteger): number {
  if (isZero(a) && isZero(b)) return 0
  if (a.sign !== b.sign) return a.sign === 1 ? 1 : -1
  const cmp = compareAbs(a.digits, b.digits)
  return a.sign === 1 ? cmp : -cmp
}

// ============================================================================
// Addition
// ============================================================================

/** Add two BigIntegers */
export function add(a: BigInteger, b: BigInteger): BigInteger {
  if (a.sign !== b.sign) {
    if (a.sign === -1) {
      return subtract({ sign: 1, digits: b.digits }, { sign: 1, digits: a.digits })
    } else {
      return subtract({ sign: 1, digits: a.digits }, { sign: 1, digits: b.digits })
    }
  }
  return { sign: a.sign, digits: addAbs(a.digits, b.digits) }
}

/** Add absolute values */
function addAbs(a: number[], b: number[]): number[] {
  const result: number[] = []
  let carry = 0
  const len = Math.max(a.length, b.length)
  for (let i = 0; i < len; i++) {
    const sum = (a[i] || 0) + (b[i] || 0) + carry
    result.push(sum % BASE)
    carry = Math.floor(sum / BASE)
  }
  if (carry > 0) result.push(carry)
  return result
}

// ============================================================================
// Subtraction
// ============================================================================

/** Subtract two BigIntegers */
export function subtract(a: BigInteger, b: BigInteger): BigInteger {
  if (a.sign !== b.sign) {
    return add(a, { sign: a.sign as 1 | -1, digits: b.digits })
  }
  const cmp = compareAbs(a.digits, b.digits)
  if (cmp === 0) return fromNumber(0)
  if (cmp > 0) {
    return { sign: a.sign, digits: subtractAbs(a.digits, b.digits) }
  } else {
    return { sign: (a.sign * -1) as 1 | -1, digits: subtractAbs(b.digits, a.digits) }
  }
}

/** Subtract absolute values (assumes a >= b) */
function subtractAbs(a: number[], b: number[]): number[] {
  const result: number[] = []
  let borrow = 0
  for (let i = 0; i < a.length; i++) {
    const diff = a[i] - (b[i] || 0) - borrow
    if (diff < 0) {
      result.push(diff + BASE)
      borrow = 1
    } else {
      result.push(diff)
      borrow = 0
    }
  }
  return normalize(result)
}

// ============================================================================
// Multiplication (Karatsuba)
// ============================================================================

/** Multiply two BigIntegers using Karatsuba for large inputs */
export function multiply(a: BigInteger, b: BigInteger): BigInteger {
  const sign: 1 | -1 = a.sign * b.sign === 1 ? 1 : -1
  const digits = karatsuba(a.digits, b.digits)
  const result = { sign, digits: normalize(digits) }
  if (isZero(result)) return { sign: 1, digits: [0] }
  return result
}

/** Karatsuba multiplication on digit arrays */
function karatsuba(a: number[], b: number[]): number[] {
  const n = Math.max(a.length, b.length)
  if (n <= 32) {
    return simpleMultiply(a, b)
  }

  const m = Math.floor(n / 2)
  const a0 = a.slice(0, m)
  const a1 = a.slice(m)
  const b0 = b.slice(0, m)
  const b1 = b.slice(m)

  const z0 = karatsuba(a0, b0)
  const z2 = karatsuba(a1, b1)
  const z1 = subtractAbs(
    subtractAbs(
      karatsuba(addAbs(a0, a1), addAbs(b0, b1)),
      z0
    ),
    z2
  )

  return addAbs(addAbs(shiftLeft(z2, 2 * m), shiftLeft(z1, m)), z0)
}

/** Simple O(n^2) multiplication using BigInt to avoid precision loss */
function simpleMultiply(a: number[], b: number[]): number[] {
  const result: bigint[] = new Array<bigint>(a.length + b.length).fill(0n)
  const BASEn = BigInt(BASE)
  for (let i = 0; i < a.length; i++) {
    const ai = BigInt(a[i])
    for (let j = 0; j < b.length; j++) {
      result[i + j] += ai * BigInt(b[j])
    }
  }
  // Carry propagation
  let carry = 0n
  for (let i = 0; i < result.length; i++) {
    result[i] += BigInt(carry)
    carry = result[i] / BASEn
    result[i] = result[i] % BASEn
  }
  return normalize(result.map(Number))
}

/** Shift digits left by n positions (multiply by BASE^n) */
function shiftLeft(digits: number[], n: number): number[] {
  if (digits.length === 1 && digits[0] === 0) return [0]
  const result = new Array(n).fill(0)
  return result.concat(digits)
}

// ============================================================================
// Division
// ============================================================================

/** Divide two BigIntegers, returning quotient and remainder */
export function divide(a: BigInteger, b: BigInteger): { quotient: BigInteger; remainder: BigInteger } {
  if (isZero(b)) throw new Error('Division by zero')

  const signQ: 1 | -1 = a.sign * b.sign === 1 ? 1 : -1
  const absA = a.digits
  const absB = b.digits

  const { q, r } = divideAbs(absA, absB)

  let quotient = { sign: signQ, digits: normalize(q) }
  let remainder = { sign: a.sign, digits: normalize(r) }

  if (isZero(quotient)) quotient = { sign: 1, digits: [0] }
  if (isZero(remainder)) remainder = { sign: 1, digits: [0] }

  return { quotient, remainder }
}

/** Absolute value division using long division algorithm */
function divideAbs(a: number[], b: number[]): { q: number[]; r: number[] } {
  const cmp = compareAbs(a, b)
  if (cmp < 0) return { q: [0], r: [...a] }
  if (cmp === 0) return { q: [1], r: [0] }

  const q: number[] = new Array(a.length).fill(0)
  let remainder: number[] = []

  for (let i = a.length - 1; i >= 0; i--) {
    remainder = [a[i], ...remainder]
    remainder = normalize(remainder)
    let lo = 0
    let hi = BASE - 1
    while (lo < hi) {
      const mid = Math.ceil((lo + hi) / 2)
      const product = simpleMultiply([mid], b)
      if (compareAbs(product, remainder) <= 0) {
        lo = mid
      } else {
        hi = mid - 1
      }
    }
    q[i] = lo
    if (lo > 0) {
      remainder = subtractAbs(remainder, simpleMultiply([lo], b))
    }
  }

  return { q: normalize(q), r: normalize(remainder) }
}

// ============================================================================
// Modular Exponentiation
// ============================================================================

/** Compute (base^exp) mod modulus using binary exponentiation */
export function modPow(
  base: BigInteger,
  exp: BigInteger,
  modulus: BigInteger
): BigInteger {
  if (isZero(exp)) return fromNumber(1)
  if (compare(exp, fromNumber(0)) < 0) throw new Error('Negative exponent')

  let result = fromNumber(1)
  let b = mod(base, modulus)
  let eNum = BigInt(toString(exp))

  while (eNum > 0n) {
    if (eNum & 1n) {
      result = mod(multiply(result, b), modulus)
    }
    eNum >>= 1n
    b = mod(multiply(b, b), modulus)
  }

  return result
}

/** Compute a mod m (always non-negative) */
export function mod(a: BigInteger, m: BigInteger): BigInteger {
  const { remainder } = divide(abs(a), abs(m))
  if (a.sign === -1 && !isZero(remainder)) {
    return subtract(abs(m), remainder)
  }
  return remainder
}

/** Absolute value */
export function abs(a: BigInteger): BigInteger {
  return { sign: 1, digits: [...a.digits] }
}

// ============================================================================
// GCD
// ============================================================================

/** Compute GCD using Euclidean algorithm */
export function gcd(a: BigInteger, b: BigInteger): BigInteger {
  let x = abs(a)
  let y = abs(b)
  while (!isZero(y)) {
    const temp = y
    y = divide(x, y).remainder
    x = temp
  }
  return x
}

/** Extended GCD: returns { gcd, x, y } such that a*x + b*y = gcd */
export function extendedGcd(
  a: BigInteger,
  b: BigInteger
): { gcd: BigInteger; x: BigInteger; y: BigInteger } {
  if (isZero(b)) {
    return { gcd: abs(a), x: fromNumber(a.sign), y: fromNumber(0) }
  }
  const { quotient, remainder } = divide(a, b)
  const result = extendedGcd(b, remainder)
  const newY = subtract(result.x, multiply(quotient, result.y))
  return { gcd: result.gcd, x: result.y, y: newY }
}

/** Modular inverse: find x such that a*x = 1 (mod m) */
export function modInverse(a: BigInteger, m: BigInteger): BigInteger {
  const { gcd: g, x } = extendedGcd(a, m)
  if (!isZero(subtract(g, fromNumber(1))) && !isZero(subtract(g, fromNumber(-1)))) {
    throw new Error('Modular inverse does not exist: gcd(a, m) != 1')
  }
  return mod(x, m)
}

// ============================================================================
// Primality Testing (Miller-Rabin)
// ============================================================================

/** Miller-Rabin primality test for BigInteger */
export function millerRabin(n: BigInteger, k: number = 20): boolean {
  const nStr = toString(n)
  if (nStr === '0' || nStr === '1') return false
  if (nStr === '2' || nStr === '3') return true
  if (n.digits[0] % 2 === 0) return false

  const one = fromNumber(1)
  const two = fromNumber(2)
  const nMinusOne = subtract(n, one)

  // Write n-1 as 2^r * d where d is odd
  let d = nMinusOne
  let r = 0
  while (d.digits[0] % 2 === 0) {
    d = divide(d, two).quotient
    r++
  }

  const witnesses = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

  for (let i = 0; i < Math.min(k, witnesses.length); i++) {
    const a = fromNumber(witnesses[i])
    if (compare(n, a) <= 0) continue

    let x = modPow(a, d, n)
    if (compare(x, one) === 0 || compare(x, nMinusOne) === 0) continue

    let found = false
    for (let j = 0; j < r - 1; j++) {
      x = mod(multiply(x, x), n)
      if (compare(x, nMinusOne) === 0) {
        found = true
        break
      }
    }
    if (!found) return false
  }

  return true
}

/** Check if a small number is prime */
export function isSmallPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runBigIntegerTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Addition ---
  results.push({
    name: 'add_identity',
    result: toString(add(fromNumber(42), fromNumber(0))) === '42',
  })

  results.push({
    name: 'add_commutative',
    result: toString(add(fromNumber(123), fromNumber(456))) === toString(add(fromNumber(456), fromNumber(123))),
  })

  results.push({
    name: 'add_large',
    result: toString(add(fromString('999999999'), fromNumber(1))) === '1000000000',
  })

  // --- Subtraction ---
  results.push({
    name: 'subtract_self',
    result: isZero(subtract(fromNumber(42), fromNumber(42))),
  })

  results.push({
    name: 'subtract_inverse_of_add',
    result: (() => {
      const a = fromString('123456789012345')
      const b = fromString('98765432109876')
      return compare(subtract(add(a, b), b), a) === 0
    })(),
  })

  // --- Multiplication ---
  results.push({
    name: 'multiply_identity',
    result: toString(multiply(fromNumber(42), fromNumber(1))) === '42',
  })

  results.push({
    name: 'multiply_zero',
    result: isZero(multiply(fromNumber(42), fromNumber(0))),
  })

  results.push({
    name: 'multiply_commutative',
    result: toString(multiply(fromNumber(123), fromNumber(456))) === toString(multiply(fromNumber(456), fromNumber(123))),
  })

  results.push({
    name: 'multiply_large_karatsuba',
    result: (() => {
      const a = fromString('12345678901234567890')
      const b = fromString('98765432109876543210')
      const product = multiply(a, b)
      return toString(product) === '1219326311370217952237463801111263526900'
    })(),
  })

  results.push({
    name: 'multiply_negative',
    result: toString(multiply(fromNumber(-3), fromNumber(5))) === '-15',
  })

  // --- Division ---
  results.push({
    name: 'divide_exact',
    result: (() => {
      const { quotient, remainder } = divide(fromNumber(42), fromNumber(7))
      return toString(quotient) === '6' && isZero(remainder)
    })(),
  })

  results.push({
    name: 'divide_with_remainder',
    result: (() => {
      const { quotient, remainder } = divide(fromNumber(17), fromNumber(5))
      return toString(quotient) === '3' && toString(remainder) === '2'
    })(),
  })

  results.push({
    name: 'divide_large',
    result: (() => {
      const a = fromString('1000000000000000000')
      const b = fromString('1000000000')
      const { quotient } = divide(a, b)
      return toString(quotient) === '1000000000'
    })(),
  })

  // --- Modular Exponentiation ---
  results.push({
    name: 'mod_pow_identity',
    result: toString(modPow(fromNumber(5), fromNumber(1), fromNumber(13))) === '5',
  })

  results.push({
    name: 'mod_pow_fermat',
    result: toString(modPow(fromNumber(4), fromNumber(10), fromNumber(11))) === '1',
  })

  results.push({
    name: 'mod_pow_large',
    result: (() => {
      // 2^100 mod 17: 100 = 16*6 + 4, so 2^100 = (2^16)^6 * 2^4 = 1 * 16 = 16 mod 17
      const result = modPow(fromNumber(2), fromNumber(100), fromNumber(17))
      return toString(result) === '16'
    })(),
  })

  // --- GCD ---
  results.push({
    name: 'gcd_basic',
    result: toString(gcd(fromNumber(12), fromNumber(8))) === '4',
  })

  results.push({
    name: 'gcd_coprime',
    result: toString(gcd(fromNumber(17), fromNumber(13))) === '1',
  })

  results.push({
    name: 'gcd_large',
    result: toString(gcd(fromNumber(100), fromNumber(75))) === '25',
  })

  // --- Primality ---
  results.push({
    name: 'miller_rabin_prime_small',
    result: millerRabin(fromNumber(7919), 20),
  })

  results.push({
    name: 'miller_rabin_composite',
    result: !millerRabin(fromNumber(7917), 20),
  })

  results.push({
    name: 'miller_rabin_prime_large',
    result: millerRabin(fromNumber(104729), 20),
  })

  results.push({
    name: 'miller_rabin_mersenne_31',
    result: millerRabin(fromNumber(2147483647), 20),
  })

  // --- Extended GCD ---
  results.push({
    name: 'extended_gcd_bezout',
    result: (() => {
      const a = fromNumber(35)
      const b = fromNumber(15)
      const { gcd: g, x, y } = extendedGcd(a, b)
      const lhs = add(multiply(a, x), multiply(b, y))
      return compare(g, fromNumber(5)) === 0 && compare(lhs, fromNumber(5)) === 0
    })(),
  })

  return results
}
