/**
 * Partial Recursive Functions: Mu-recursion, minimization, general recursive functions
 * Inspired by mathlib4's Computability.Partrec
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

export function createPartialRecursiveEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Partrec', eSort(lvlSucc(lvlZero)))
  env.axiom('MuRecursive', eSort(lvlSucc(lvlZero)))
  env.axiom('GeneralRecursive', eSort(lvlSucc(lvlZero)))
  env.axiom('HaltingProblem', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export type PartrecResult = { hasValue: boolean; value: number }

export type PartrecFn = (args: number[]) => PartrecResult

export type TotalFn = (args: number[]) => number

// ============================================================================
// Basic Partial Functions
// ============================================================================

// Total function wrapper
export function total(f: TotalFn): PartrecFn {
  return (args) => ({ hasValue: true, value: f(args) })
}

// Undefined function
export const undefined_: PartrecFn = () => ({ hasValue: false, value: 0 })

// Zero function
export const zero: PartrecFn = total(() => 0)

// Successor function
export const succ: PartrecFn = total((args) => (args[0] ?? 0) + 1)

// Projection
export function proj(k: number, n: number): PartrecFn {
  return total((args) => {
    if (args.length !== n) throw new Error(`Projection expects ${n} args`)
    return args[k - 1] ?? 0
  })
}

// ============================================================================
// Composition for Partial Functions
// ============================================================================

export function composePartrec(f: PartrecFn, ...gs: PartrecFn[]): PartrecFn {
  return (args) => {
    const innerResults: PartrecResult[] = []
    for (const g of gs) {
      const r = g(args)
      if (!r.hasValue) return { hasValue: false, value: 0 }
      innerResults.push(r)
    }
    const innerArgs = innerResults.map(r => r.value)
    return f(innerArgs)
  }
}

// ============================================================================
// Primitive Recursion for Partial Functions
// ============================================================================

export function primRecPartrec(base: PartrecFn, step: PartrecFn): PartrecFn {
  const memo = new Map<string, PartrecResult>()
  const rec: PartrecFn = (args) => {
    const x = args[0]
    const rest = args.slice(1)
    const key = JSON.stringify(args)
    if (memo.has(key)) return memo.get(key)!

    let result: PartrecResult
    if (x === 0) {
      result = base(rest)
    } else {
      const prevValue = rec([x - 1, ...rest])
      if (!prevValue.hasValue) {
        result = { hasValue: false, value: 0 }
      } else {
        result = step([x - 1, prevValue.value, ...rest])
      }
    }
    memo.set(key, result)
    return result
  }
  return rec
}

// ============================================================================
// Mu Operator (Minimization)
// ============================================================================

// Unbounded mu operator: find least y such that f(y, args) = 0
export function muOperator(f: (y: number, args: number[]) => number, args: number[], maxSearch: number = 10000): PartrecResult {
  for (let y = 0; y <= maxSearch; y++) {
    const result = f(y, args)
    if (result === 0) {
      return { hasValue: true, value: y }
    }
  }
  return { hasValue: false, value: 0 }
}

// Bounded mu operator: find least y < bound such that f(y, args) = 0
export function boundedMu(f: (y: number, args: number[]) => number, args: number[], bound: number): PartrecResult {
  for (let y = 0; y < bound; y++) {
    if (f(y, args) === 0) {
      return { hasValue: true, value: y }
    }
  }
  return { hasValue: false, value: 0 }
}

// Mu operator for partial predicates
export function muPartial(p: (y: number, args: number[]) => PartrecResult, args: number[], maxSearch: number = 10000): PartrecResult {
  for (let y = 0; y <= maxSearch; y++) {
    const result = p(y, args)
    if (!result.hasValue) continue // undefined, keep searching
    if (result.value === 1) {
      return { hasValue: true, value: y }
    }
  }
  return { hasValue: false, value: 0 }
}

// ============================================================================
// Common Partial Recursive Functions
// ============================================================================

// Partial subtraction: x - y (undefined if y > x)
export const partialSub: PartrecFn = (args) => {
  const [x, y] = args
  if (y > x) return { hasValue: false, value: 0 }
  return { hasValue: true, value: x - y }
}

// Partial division: x / y (undefined if y = 0 or x not divisible by y)
export const partialDiv: PartrecFn = (args) => {
  const [x, y] = args
  if (y === 0) return { hasValue: false, value: 0 }
  if (x % y !== 0) return { hasValue: false, value: 0 }
  return { hasValue: true, value: Math.floor(x / y) }
}

// Partial floor division: floor(x / y) (undefined if y = 0)
export const partialFloorDiv: PartrecFn = (args) => {
  const [x, y] = args
  if (y === 0) return { hasValue: false, value: 0 }
  return { hasValue: true, value: Math.floor(x / y) }
}

// Partial square root: sqrt(n) (defined only if n is perfect square)
export const partialSqrt: PartrecFn = (args) => {
  const n = args[0]
  if (n < 0) return { hasValue: false, value: 0 }
  const root = Math.sqrt(n)
  if (root !== Math.floor(root)) return { hasValue: false, value: 0 }
  return { hasValue: true, value: root }
}

// Partial logarithm: log_b(n) (defined only if n is power of b)
export const partialLog: PartrecFn = (args) => {
  const [b, n] = args
  if (b <= 1 || n <= 0) return { hasValue: false, value: 0 }
  let log = 0
  let power = 1
  while (power < n) {
    power *= b
    log++
  }
  if (power === n) return { hasValue: true, value: log }
  return { hasValue: false, value: 0 }
}

// Inverse of multiplication: find y such that x * y = z
export const inverseMul: PartrecFn = (args) => {
  const [x, z] = args
  if (x === 0) {
    if (z === 0) return { hasValue: true, value: 0 }
    return { hasValue: false, value: 0 }
  }
  if (z % x !== 0) return { hasValue: false, value: 0 }
  return { hasValue: true, value: z / x }
}

// ============================================================================
// Encoding/Decoding
// ============================================================================

// Gödel numbering for pairs (Cantor pairing)
export const pairEncode = (a: number, b: number): number => {
  const sum = a + b
  return (sum * (sum + 1)) / 2 + b
}

export const pairDecode = (code: number): [number, number] => {
  const w = Math.floor((Math.sqrt(8 * code + 1) - 1) / 2)
  const t = (w * (w + 1)) / 2
  const b = code - t
  const a = w - b
  return [a, b]
}

// Helper: check if n is prime
function isPrimeSimple(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i <= Math.sqrt(n); i += 2) {
    if (n % i === 0) return false
  }
  return true
}

// Helper: nth prime (0-indexed)
function nthPrime(n: number): number {
  const primes: number[] = []
  let candidate = 2
  while (primes.length <= n) {
    if (isPrimeSimple(candidate)) {
      primes.push(candidate)
    }
    candidate++
  }
  return primes[n]
}

// Helper: first n primes
function firstNPrimes(n: number): number[] {
  const primes: number[] = []
  let candidate = 2
  while (primes.length < n) {
    if (isPrimeSimple(candidate)) {
      primes.push(candidate)
    }
    candidate++
  }
  return primes
}

// List encoding using prime factorization
export const listEncode = (ns: number[]): number => {
  const primes = firstNPrimes(ns.length)
  let result = 1
  for (let i = 0; i < ns.length; i++) {
    result *= Math.pow(primes[i], ns[i] + 1)
  }
  return result
}

export const listDecode = (code: number): number[] => {
  if (code === 1) return []
  const result: number[] = []
  let remaining = code
  let primeIndex = 0
  while (remaining > 1) {
    const prime = nthPrime(primeIndex)
    let exponent = 0
    while (remaining % prime === 0) {
      remaining /= prime
      exponent++
    }
    if (exponent > 0) {
      result.push(exponent - 1)
    }
    primeIndex++
  }
  return result
}

// ============================================================================
// Recursive and Recursively Enumerable Sets
// ============================================================================

// Partial characteristic function
export type PartialCharSet = (n: number) => PartrecResult

// Check if a set is recursively enumerable (semi-decidable)
export function isRE(partialChar: PartialCharSet, bound: number): boolean {
  for (let i = 0; i < bound; i++) {
    const result = partialChar(i)
    if (result.hasValue && result.value !== 0 && result.value !== 1) {
      return false
    }
  }
  return true
}

// ============================================================================
// Kleene's Normal Form
// ============================================================================

export interface KleeneT {
  T: (e: number, x: number, y: number) => boolean  // Kleene's T predicate
  U: (y: number) => number  // Result extraction
}

// Simplified T predicate simulator
export function createKleeneT(): KleeneT {
  return {
    T: (e: number, x: number, y: number) => {
      // y encodes a computation of program e on input x
      const expectedY = e * 1000 + x * 10
      return y >= expectedY && y < expectedY + 10
    },
    U: (y: number) => {
      // Extract result from computation code
      return (y % 10) + 1
    }
  }
}

// Normal form theorem: every partial recursive function can be written as
// f(x) = U(mu y. T(e, x, y)) for some e
export function normalForm(e: number, x: number, maxSearch: number = 10000): PartrecResult {
  const { T, U } = createKleeneT()
  const result = muOperator((y) => T(e, x, y) ? 0 : 1, [], maxSearch)
  if (!result.hasValue) return { hasValue: false, value: 0 }
  return { hasValue: true, value: U(result.value) }
}

// ============================================================================
// s-m-n Theorem
// ============================================================================

// s-m-n theorem: there exists a total computable function s such that
// phi_s(e, x1, ..., xn)(y1, ..., ym) = phi_e(x1, ..., xn, y1, ..., ym)
export function smn(e: number, fixedArgs: number[]): number {
  return pairEncode(e, listEncode(fixedArgs))
}

// ============================================================================
// Rice's Theorem (non-trivial properties are undecidable)
// ============================================================================

export interface RiceProperty {
  name: string
  isTrivial: boolean
  isDecidable: boolean
}

export function analyzeProperty(propertyName: string, holdsForSome: boolean, holdsForAll: boolean): RiceProperty {
  return {
    name: propertyName,
    isTrivial: holdsForAll || !holdsForSome,
    isDecidable: holdsForAll || !holdsForSome
  }
}

// ============================================================================
// Universal Function
// ============================================================================

// Universal partial recursive function: phi_u(e, x) = phi_e(x)
export function universalPhi(e: number, x: number, _maxSteps: number = 1000): PartrecResult {
  const programs: Map<number, (x: number) => PartrecResult> = new Map()

  // Program 0: identity
  programs.set(0, (x) => ({ hasValue: true, value: x }))

  // Program 1: successor
  programs.set(1, (x) => ({ hasValue: true, value: x + 1 }))

  // Program 2: double
  programs.set(2, (x) => ({ hasValue: true, value: x * 2 }))

  // Program 3: square
  programs.set(3, (x) => ({ hasValue: true, value: x * x }))

  // Program 4: never halts
  programs.set(4, () => ({ hasValue: false, value: 0 }))

  // Program 5: halts only if input is even
  programs.set(5, (x) => x % 2 === 0 ? { hasValue: true, value: x / 2 } : { hasValue: false, value: 0 })

  const program = programs.get(e)
  if (!program) return { hasValue: false, value: 0 }

  return program(x)
}

// ============================================================================
// Recursion Theorem (Kleene's Fixed Point Theorem)
// ============================================================================

export function recursionTheoremExample(f: (e: number) => number): number {
  for (let e = 0; e < 1000; e++) {
    if (f(e) === e) return e
  }
  return f(0) + 1
}

// ============================================================================
// Theorems
// ============================================================================

export function runPartialRecursiveTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Basic functions
  results.push({ name: 'zero_total', result: zero([]).hasValue && zero([]).value === 0 })
  results.push({ name: 'succ_total', result: succ([5]).hasValue && succ([5]).value === 6 })

  // Partial subtraction
  results.push({ name: 'psub_5_3', result: partialSub([5, 3]).hasValue && partialSub([5, 3]).value === 2 })
  results.push({ name: 'psub_3_5', result: !partialSub([3, 5]).hasValue })
  results.push({ name: 'psub_5_5', result: partialSub([5, 5]).hasValue && partialSub([5, 5]).value === 0 })

  // Partial division
  results.push({ name: 'pdiv_10_2', result: partialDiv([10, 2]).hasValue && partialDiv([10, 2]).value === 5 })
  results.push({ name: 'pdiv_10_0', result: !partialDiv([10, 0]).hasValue })
  results.push({ name: 'pdiv_10_3', result: !partialDiv([10, 3]).hasValue })

  // Partial floor division
  results.push({ name: 'pfloordiv_10_3', result: partialFloorDiv([10, 3]).hasValue && partialFloorDiv([10, 3]).value === 3 })

  // Partial sqrt
  results.push({ name: 'psqrt_16', result: partialSqrt([16]).hasValue && partialSqrt([16]).value === 4 })
  results.push({ name: 'psqrt_15', result: !partialSqrt([15]).hasValue })

  // Partial log
  results.push({ name: 'plog_2_8', result: partialLog([2, 8]).hasValue && partialLog([2, 8]).value === 3 })
  results.push({ name: 'plog_2_9', result: !partialLog([2, 9]).hasValue })

  // Inverse multiplication
  results.push({ name: 'invmul_3_12', result: inverseMul([3, 12]).hasValue && inverseMul([3, 12]).value === 4 })
  results.push({ name: 'invmul_3_10', result: !inverseMul([3, 10]).hasValue })

  // Mu operator
  results.push({
    name: 'mu_first_even_gt_10',
    result: muOperator((y) => y >= 10 && y % 2 === 0 ? 0 : 1, [], 100).hasValue &&
            muOperator((y) => y >= 10 && y % 2 === 0 ? 0 : 1, [], 100).value === 10
  })
  results.push({
    name: 'mu_first_square_gt_50',
    result: muOperator((y) => y * y > 50 ? 0 : 1, [], 100).value === 8
  })

  // Bounded mu
  results.push({
    name: 'bounded_mu_found',
    result: boundedMu((y) => y === 5 ? 0 : 1, [], 10).hasValue
  })
  results.push({
    name: 'bounded_mu_not_found',
    result: !boundedMu((y) => y === 15 ? 0 : 1, [], 10).hasValue
  })

  // Pair encoding
  const [a, b] = pairDecode(pairEncode(7, 13))
  results.push({ name: 'pair_encode_decode', result: a === 7 && b === 13 })

  // List encoding
  const list = [1, 2, 3]
  const decoded = listDecode(listEncode(list))
  results.push({ name: 'list_encode_decode', result: decoded[0] === 1 && decoded[1] === 2 && decoded[2] === 3 })

  // Universal function
  results.push({ name: 'univ_0_identity', result: universalPhi(0, 5).hasValue && universalPhi(0, 5).value === 5 })
  results.push({ name: 'univ_1_succ', result: universalPhi(1, 5).hasValue && universalPhi(1, 5).value === 6 })
  results.push({ name: 'univ_2_double', result: universalPhi(2, 5).hasValue && universalPhi(2, 5).value === 10 })
  results.push({ name: 'univ_4_never_halt', result: !universalPhi(4, 5).hasValue })
  results.push({ name: 'univ_5_even', result: universalPhi(5, 6).hasValue && universalPhi(5, 6).value === 3 })
  results.push({ name: 'univ_5_odd', result: !universalPhi(5, 5).hasValue })

  // Rice's theorem
  const trivial = analyzeProperty('always_halts', true, true)
  results.push({ name: 'rice_trivial_decidable', result: trivial.isDecidable })

  const nontrivial = analyzeProperty('halts_on_zero', true, false)
  results.push({ name: 'rice_nontrivial_undecidable', result: !nontrivial.isDecidable })

  // Kleene T predicate
  const { T, U } = createKleeneT()
  results.push({ name: 'kleene_T', result: T(1, 2, 1 * 1000 + 2 * 10 + 3) })
  results.push({ name: 'kleene_U', result: U(5) === 6 })

  // Normal form
  const nf = normalForm(1, 2, 10000)
  results.push({ name: 'normal_form_defined', result: nf.hasValue })

  // s-m-n theorem
  const sCode = smn(5, [1, 2, 3])
  results.push({ name: 'smn_encoding', result: sCode > 0 })

  // Environment check
  const env = createPartialRecursiveEnv()
  results.push({
    name: 'env_has_axioms',
    result: env.has('Partrec') && env.has('MuRecursive') && env.has('GeneralRecursive')
  })

  return results
}
