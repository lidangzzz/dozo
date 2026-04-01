/**
 * Valuation Theory: Valuations on fields, completion, p-adic numbers
 * Inspired by mathlib4's NumberTheory.Valuation.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createValuationTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Valuation', eSort(lvlSucc(lvlZero)))
  env.axiom('ValuedField', eSort(lvlSucc(lvlZero)))
  env.axiom('Completion', eSort(lvlSucc(lvlZero)))
  env.axiom('Ostrowski', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Valuations
// ============================================================================

/**
 * A valuation on a field K is a map v: K → Γ ∪ {∞} where Γ is a totally ordered abelian group,
 * satisfying:
 * 1. v(x) = ∞ iff x = 0
 * 2. v(xy) = v(x) + v(y)
 * 3. v(x + y) ≥ min(v(x), v(y))
 */
export interface Valuation<T> {
  val: (x: T) => number
  isZero: (x: T) => boolean
  add: (x: T, y: T) => T
  mul: (x: T, y: T) => T
  zero: T
  one: T
}

/**
 * Check if a map satisfies the valuation axioms for given test elements
 */
export function isValidValuation<T>(
  v: Valuation<T>,
  elements: T[]
): boolean {
  // Axiom 1: v(x) = Infinity iff x = 0 (we use Infinity for ∞)
  for (const x of elements) {
    const vx = v.val(x)
    if (v.isZero(x) && !Number.isFinite(vx) && vx !== Infinity) return false
    // Non-zero elements should have finite valuation
    if (!v.isZero(x) && !Number.isFinite(vx)) return false
  }

  // Axiom 2: v(xy) = v(x) + v(y)
  for (const x of elements) {
    for (const y of elements) {
      if (v.isZero(x) || v.isZero(y)) continue
      const vxy = v.val(v.mul(x, y))
      const vxpy = v.val(x) + v.val(y)
      if (Math.abs(vxy - vxpy) > 1e-10) return false
    }
  }

  // Axiom 3: v(x + y) ≥ min(v(x), v(y))
  for (const x of elements) {
    for (const y of elements) {
      if (v.isZero(x) || v.isZero(y)) continue
      const vSum = v.val(v.add(x, y))
      const vMin = Math.min(v.val(x), v.val(y))
      if (vSum < vMin - 1e-10) return false
    }
  }

  return true
}

/**
 * The trivial valuation: v(x) = 0 for x ≠ 0
 */
export function createTrivialValuation<T>(
  zero: T,
  one: T,
  isZero: (x: T) => boolean,
  add: (x: T, y: T) => T,
  mul: (x: T, y: T) => T
): Valuation<T> {
  return {
    val: (x) => isZero(x) ? Infinity : 0,
    isZero,
    add,
    mul,
    zero,
    one
  }
}

/**
 * The p-adic valuation on integers/rationals
 * v_p(n) = exponent of the largest power of p dividing n
 */
export function createPadicValuation(p: number): Valuation<number> {
  if (p < 2 || !isPrime(p)) {
    throw new Error('p must be a prime number')
  }

  return {
    val: (n: number) => {
      if (n === 0) return Infinity
      let count = 0
      let absN = Math.abs(n)
      while (absN % p === 0) {
        count++
        absN = Math.floor(absN / p)
      }
      return count
    },
    isZero: (n) => n === 0,
    add: (a, b) => a + b,
    mul: (a, b) => a * b,
    zero: 0,
    one: 1
  }
}

/**
 * The ordinary absolute value as a valuation (archimedean)
 */
export function createArchimedeanValuation(): Valuation<number> {
  return {
    val: (x) => x === 0 ? Infinity : -Math.log(Math.abs(x)),
    isZero: (x) => x === 0,
    add: (a, b) => a + b,
    mul: (a, b) => a * b,
    zero: 0,
    one: 1
  }
}

// ============================================================================
// Absolute Values (Multiplicative Valuations)
// ============================================================================

/**
 * An absolute value is a map |·|: K → ℝ satisfying:
 * 1. |x| ≥ 0, with |x| = 0 iff x = 0
 * 2. |xy| = |x||y|
 * 3. |x + y| ≤ |x| + |y| (triangle inequality)
 * or the stronger ultrametric inequality:
 * 3'. |x + y| ≤ max(|x|, |y|)
 */
export interface AbsoluteValue<T> {
  abs: (x: T) => number
  isZero: (x: T) => boolean
  add: (x: T, y: T) => T
  mul: (x: T, y: T) => T
  zero: T
  one: T
  isUltrametric: boolean
}

/**
 * Check if a map satisfies absolute value axioms
 */
export function isValidAbsoluteValue<T>(
  av: AbsoluteValue<T>,
  elements: T[]
): boolean {
  // Non-negativity and zero condition
  for (const x of elements) {
    if (av.abs(x) < 0) return false
    if (av.isZero(x) && av.abs(x) !== 0) return false
    if (!av.isZero(x) && av.abs(x) === 0) return false
  }

  // Multiplicativity
  for (const x of elements) {
    for (const y of elements) {
      const expected = av.abs(x) * av.abs(y)
      const actual = av.abs(av.mul(x, y))
      if (Math.abs(actual - expected) > 1e-10) return false
    }
  }

  // Triangle inequality
  for (const x of elements) {
    for (const y of elements) {
      const sum = av.abs(av.add(x, y))
      const tri = av.abs(x) + av.abs(y)
      if (sum > tri + 1e-10) return false
    }
  }

  // Ultrametric check if claimed
  if (av.isUltrametric) {
    for (const x of elements) {
      for (const y of elements) {
        const sum = av.abs(av.add(x, y))
        const maxVal = Math.max(av.abs(x), av.abs(y))
        if (sum > maxVal + 1e-10) return false
      }
    }
  }

  return true
}

/**
 * The ordinary absolute value on rationals
 */
export function createOrdinaryAbsoluteValue(): AbsoluteValue<number> {
  return {
    abs: (x) => Math.abs(x),
    isZero: (x) => x === 0,
    add: (a, b) => a + b,
    mul: (a, b) => a * b,
    zero: 0,
    one: 1,
    isUltrametric: false
  }
}

/**
 * The p-adic absolute value: |x|_p = p^(-v_p(x))
 */
export function createPadicAbsoluteValue(p: number): AbsoluteValue<number> {
  const v = createPadicValuation(p)
  return {
    abs: (x) => x === 0 ? 0 : Math.pow(p, -v.val(x)),
    isZero: (x) => x === 0,
    add: (a, b) => a + b,
    mul: (a, b) => a * b,
    zero: 0,
    one: 1,
    isUltrametric: true
  }
}

// ============================================================================
// Valuation Ring
// ============================================================================

/**
 * The valuation ring of a valuation v on K is:
 * O_v = {x ∈ K : v(x) ≥ 0}
 */
export interface ValuationRing<T> {
  isInRing: (x: T) => boolean
  isUnit: (x: T) => boolean
  maximalIdealTest: (x: T) => boolean
}

/**
 * Create a valuation ring from a valuation
 */
export function createValuationRing<T>(
  v: Valuation<T>
): ValuationRing<T> {
  return {
    isInRing: (x) => !v.isZero(x) && v.val(x) >= 0,
    isUnit: (x) => v.val(x) === 0,
    maximalIdealTest: (x) => v.val(x) > 0
  }
}

/**
 * Create a valuation ring from a p-adic valuation
 */
export function createPadicValuationRing(p: number): ValuationRing<number> {
  const v = createPadicValuation(p)
  return createValuationRing(v)
}

// ============================================================================
// Completion
// ============================================================================

/**
 * Completion of a valued field.
 * For Q with p-adic valuation, the completion is Q_p (the p-adic numbers).
 * For Q with archimedean valuation, the completion is R.
 */

/**
 * Represent a p-adic number as a formal series
 * x = sum_{i>=n} a_i * p^i, where 0 ≤ a_i < p
 */
export interface PadicNumber {
  /** Start exponent (lowest power of p) */
  startExp: number
  /** Digits: a[0] is coefficient of p^startExp, a[1] of p^(startExp+1), etc. */
  digits: number[]
  prime: number
}

/**
 * Create a p-adic number from an integer
 */
export function intToPadic(n: number, p: number): PadicNumber {
  if (n === 0) {
    return { startExp: Infinity as any, digits: [], prime: p }
  }

  const v = createPadicValuation(p)
  const exp = v.val(n)
  let remaining = Math.abs(n)
  for (let i = 0; i < exp; i++) {
    remaining = Math.floor(remaining / p)
  }

  const digits: number[] = []
  while (remaining > 0) {
    digits.push(remaining % p)
    remaining = Math.floor(remaining / p)
  }

  return { startExp: exp, digits, prime: p }
}

/**
 * Compute the p-adic expansion of a rational number
 * (simplified: for integers and p-adic integers only)
 */
export function padicExpansion(n: number, p: number, maxDigits: number = 20): number[] {
  const result: number[] = []
  let remaining = Math.abs(n)
  for (let i = 0; i < maxDigits && remaining > 0; i++) {
    result.push(remaining % p)
    remaining = Math.floor(remaining / p)
  }
  return result
}

/**
 * Compute the p-adic valuation from the expansion
 */
export function padicValFromExpansion(digits: number[]): number {
  for (let i = 0; i < digits.length; i++) {
    if (digits[i] !== 0) return i
  }
  return digits.length
}

/**
 * Add two p-adic numbers (digit-wise with carry)
 */
export function addPadic(a: PadicNumber, b: PadicNumber): PadicNumber {
  if (a.prime !== b.prime) throw new Error('Different primes')

  const p = a.prime
  const minExp = Math.min(a.startExp, b.startExp)
  const maxLen = Math.max(a.digits.length + a.startExp, b.digits.length + b.startExp) - minExp

  const result: number[] = []
  let carry = 0

  for (let i = 0; i < maxLen; i++) {
    const exp = minExp + i
    const ai = exp >= a.startExp && (exp - a.startExp) < a.digits.length
      ? a.digits[exp - a.startExp] : 0
    const bi = exp >= b.startExp && (exp - b.startExp) < b.digits.length
      ? b.digits[exp - b.startExp] : 0
    const sum = ai + bi + carry
    result.push(sum % p)
    carry = Math.floor(sum / p)
  }

  if (carry > 0) {
    result.push(carry % p)
  }

  // Trim leading zeros
  let startExp = minExp
  while (startExp < minExp + result.length && result[startExp - minExp] === 0) {
    startExp++
  }

  return { startExp, digits: result.slice(startExp - minExp), prime: p }
}

/**
 * Multiply a p-adic number by a scalar
 */
export function scalePadic(a: PadicNumber, k: number): PadicNumber {
  const p = a.prime
  const result: number[] = []
  let carry = 0

  for (let i = 0; i < a.digits.length; i++) {
    const prod = a.digits[i] * k + carry
    result.push(prod % p)
    carry = Math.floor(prod / p)
  }

  while (carry > 0) {
    result.push(carry % p)
    carry = Math.floor(carry / p)
  }

  return { startExp: a.startExp, digits: result, prime: p }
}

// ============================================================================
// Hensel's Lemma
// ============================================================================

/**
 * Hensel's Lemma (simplified version):
 * If f(x) ≡ 0 (mod p) and f'(x) ≢ 0 (mod p), then there exists a unique
 * lift to a root in Z_p.
 */

/**
 * Check if Hensel's lemma conditions are satisfied
 */
export function henselConditions(
  f: (x: number) => number,
  fPrime: (x: number) => number,
  x0: number,
  p: number
): boolean {
  const fx = f(x0)
  const fpx = fPrime(x0)
  // f(x0) ≡ 0 (mod p) and f'(x0) ≢ 0 (mod p)
  return fx % p === 0 && fpx % p !== 0
}

/**
 * Lift a root modulo p to a root modulo p^n using Hensel's lemma
 */
export function henselLift(
  f: (x: number) => number,
  fPrime: (x: number) => number,
  x0: number,
  p: number,
  n: number
): number {
  let x = ((x0 % p) + p) % p
  let modulus = p

  for (let k = 1; k < n; k++) {
    const fp = fPrime(x)
    const fx = f(x)
    // Need modular inverse of f'(x) mod p
    const invFP = modInverse(((fp % p) + p) % p, p)
    if (invFP === null) break
    // x' = x - f(x) * (f'(x))^(-1) mod p^(k+1)
    const correction = (fx * invFP) % p
    x = x - correction * modulus
    x = ((x % (modulus * p)) + modulus * p) % (modulus * p)
    modulus *= p
  }

  return x
}

// ============================================================================
// Helper Functions
// ============================================================================

function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i * i <= n; i += 2) {
    if (n % i === 0) return false
  }
  return true
}

function modInverse(a: number, m: number): number | null {
  if (a === 0) return null
  let [oldR, r] = [a, m]
  let [oldS, s] = [1, 0]
  while (r !== 0) {
    const q = Math.floor(oldR / r)
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
  }
  if (oldR !== 1) return null
  return ((oldS % m) + m) % m
}

/**
 * List of small primes
 */
export function smallPrimes(upTo: number): number[] {
  const primes: number[] = []
  for (let i = 2; i <= upTo; i++) {
    if (isPrime(i)) primes.push(i)
  }
  return primes
}

/**
 * Compute the prime factorization of n
 */
export function primeFactorization(n: number): Map<number, number> {
  const factors = new Map<number, number>()
  let remaining = Math.abs(n)
  for (let p = 2; p * p <= remaining; p++) {
    while (remaining % p === 0) {
      factors.set(p, (factors.get(p) ?? 0) + 1)
      remaining = Math.floor(remaining / p)
    }
  }
  if (remaining > 1) {
    factors.set(remaining, (factors.get(remaining) ?? 0) + 1)
  }
  return factors
}

// ============================================================================
// Theorems
// ============================================================================

export function runValuationTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. p-adic valuation
  {
    const v2 = createPadicValuation(2)
    results.push({
      name: 'padic_val_2_basic',
      result: v2.val(8) === 3 && v2.val(4) === 2 && v2.val(1) === 0 && v2.val(0) === Infinity
    })
  }

  // 2. p-adic valuation for p=3
  {
    const v3 = createPadicValuation(3)
    results.push({
      name: 'padic_val_3_basic',
      result: v3.val(9) === 2 && v3.val(27) === 3 && v3.val(6) === 1 && v3.val(1) === 0
    })
  }

  // 3. p-adic valuation multiplicativity
  {
    const v5 = createPadicValuation(5)
    const val_a = v5.val(25)
    const val_b = v5.val(125)
    const val_ab = v5.val(25 * 125)
    results.push({
      name: 'padic_val_multiplicative',
      result: val_ab === val_a + val_b
    })
  }

  // 4. p-adic absolute value
  {
    const av2 = createPadicAbsoluteValue(2)
    results.push({
      name: 'padic_abs_2',
      result: Math.abs(av2.abs(8) - 0.125) < 1e-10 && av2.abs(0) === 0
    })
  }

  // 5. p-adic absolute value multiplicativity
  {
    const av = createPadicAbsoluteValue(3)
    const a = 9
    const b = 27
    results.push({
      name: 'padic_abs_multiplicative',
      result: Math.abs(av.abs(a * b) - av.abs(a) * av.abs(b)) < 1e-10
    })
  }

  // 6. p-adic absolute value is ultrametric
  {
    const av = createPadicAbsoluteValue(2)
    results.push({
      name: 'padic_abs_ultrametric',
      result: av.isUltrametric && av.abs(3 + 4) <= Math.max(av.abs(3), av.abs(4))
    })
  }

  // 7. Ordinary absolute value
  {
    const av = createOrdinaryAbsoluteValue()
    results.push({
      name: 'ordinary_abs',
      result: av.abs(-5) === 5 && av.abs(0) === 0 && av.abs(3) === 3
    })
  }

  // 8. Trivial valuation
  {
    const v = createTrivialValuation(
      0, 1,
      (x) => x === 0,
      (a, b) => a + b,
      (a, b) => a * b
    )
    results.push({
      name: 'trivial_valuation',
      result: v.val(0) === Infinity && v.val(1) === 0 && v.val(42) === 0
    })
  }

  // 9. p-adic valuation ring
  {
    const ring = createPadicValuationRing(5)
    results.push({
      name: 'padic_valuation_ring',
      result: ring.isInRing(1) && ring.isInRing(5) && ring.isUnit(1) && !ring.isUnit(5)
    })
  }

  // 10. p-adic expansion
  {
    const digits = padicExpansion(42, 2)
    // 42 = 2 + 2^3 + 2^5 = 0*1 + 1*2 + 0*4 + 1*8 + 0*16 + 1*32
    // digits: [0, 1, 0, 1, 0, 1]
    results.push({
      name: 'padic_expansion',
      result: digits.length === 6 && digits[1] === 1 && digits[3] === 1 && digits[5] === 1
    })
  }

  // 11. Int to p-adic
  {
    const p = intToPadic(8, 2)
    results.push({
      name: 'int_to_padic',
      result: p.startExp === 3 && p.digits.length === 1 && p.digits[0] === 1
    })
  }

  // 12. Prime factorization
  {
    const factors = primeFactorization(60)
    results.push({
      name: 'prime_factorization',
      result: factors.get(2) === 2 && factors.get(3) === 1 && factors.get(5) === 1
    })
  }

  // 13. Small primes
  {
    const primes = smallPrimes(20)
    results.push({
      name: 'small_primes',
      result: primes.length === 8 && primes[0] === 2 && primes[7] === 19
    })
  }

  // 14. Hensel's conditions
  {
    // f(x) = x^2 - 2, f'(x) = 2x
    // Check x=3 mod 7: f(3) = 7 ≡ 0, f'(3) = 6 ≢ 0 (mod 7)
    results.push({
      name: 'hensel_conditions',
      result: henselConditions(x => x * x - 2, x => 2 * x, 3, 7)
    })
  }

  // 15. Validation of p-adic valuation
  {
    const v = createPadicValuation(2)
    const elements = [0, 1, 2, 4, 8, 3, 6, 12]
    results.push({
      name: 'valid_padic_valuation',
      result: isValidValuation(v, elements)
    })
  }

  // 16. Validation of ordinary absolute value
  {
    const av = createOrdinaryAbsoluteValue()
    results.push({
      name: 'valid_ordinary_abs',
      result: isValidAbsoluteValue(av, [-2, -1, 0, 1, 2, 3])
    })
  }

  // 17. Validation of p-adic absolute value
  {
    const av = createPadicAbsoluteValue(2)
    results.push({
      name: 'valid_padic_abs',
      result: isValidAbsoluteValue(av, [0, 1, 2, 3, 4, 6, 8])
    })
  }

  // 18. Environment check
  {
    const env = createValuationTheoryEnv()
    results.push({
      name: 'env_has_Valuation',
      result: env.has('Valuation') && env.has('ValuedField') && env.has('Completion')
    })
  }

  return results
}
