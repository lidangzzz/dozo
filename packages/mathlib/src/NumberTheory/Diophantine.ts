/**
 * Diophantine Equations: linear Diophantine, Pell equation, sums of squares,
 * Pythagorean triples, Catalan conjecture, and related algorithms.
 * Inspired by mathlib4's NumberTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createDiophantineEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Diophantine', eSort(lvlSucc(lvlZero)))
  env.axiom('PellEquation', eSort(lvlSucc(lvlZero)))
  env.axiom('QuadraticForm', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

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

function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

function isPerfectSquare(n: number): boolean {
  if (n < 0) return false
  const s = Math.floor(Math.sqrt(n))
  return s * s === n
}

function integerSqrt(n: number): number {
  if (n < 0) return 0
  return Math.floor(Math.sqrt(n))
}

// ---------------------------------------------------------------------------
// Extended GCD: returns {gcd, x, y} such that a*x + b*y = gcd
// ---------------------------------------------------------------------------

export function extendedGCD(a: number, b: number): { gcd: number; x: number; y: number } {
  if (a === 0 && b === 0) return { gcd: 0, x: 0, y: 0 }

  let oldR = a, r = b
  let oldS = 1, s = 0
  let oldT = 0, t = 1

  while (r !== 0) {
    const q = Math.floor(oldR / r)
    const tempR = r; r = oldR - q * r; oldR = tempR
    const tempS = s; s = oldS - q * s; oldS = tempS
    const tempT = t; t = oldT - q * t; oldT = tempT
  }

  return { gcd: Math.abs(oldR), x: oldS, y: oldT }
}

// ---------------------------------------------------------------------------
// Linear Diophantine: solve a*x + b*y = c
// Returns {solutions: boolean, x, y, gcd}
// If solutions is true, x and y give one particular solution.
// ---------------------------------------------------------------------------

export function linearDiophantine(a: number, b: number, c: number): {
  solutions: boolean
  x: number
  y: number
  gcd: number
} {
  const { gcd: g, x, y } = extendedGCD(a, b)

  if (g === 0) {
    return { solutions: c === 0, x: 0, y: 0, gcd: 0 }
  }

  if (c % g !== 0) {
    return { solutions: false, x: 0, y: 0, gcd: g }
  }

  const factor = c / g
  return {
    solutions: true,
    x: x * factor,
    y: y * factor,
    gcd: g,
  }
}

// ---------------------------------------------------------------------------
// Continued fraction expansion of sqrt(D)
// Returns {a0: number, period: number[]}
// ---------------------------------------------------------------------------

export function continuedFractionSqrt(D: number): { a0: number; period: number[] } {
  if (D < 0) throw new Error('D must be non-negative')
  const a0 = integerSqrt(D)
  if (a0 * a0 === D) return { a0, period: [] }

  const period: number[] = []
  let m = 0
  let d = 1
  let a = a0

  // The period ends when we see a2 * a0
  const maxIter = 2 * D + 10
  let iter = 0
  do {
    m = d * a - m
    d = Math.floor((D - m * m) / d)
    if (d <= 0) break
    a = Math.floor((a0 + m) / d)
    period.push(a)
    iter++
  } while (a !== 2 * a0 && iter < maxIter)

  return { a0, period }
}

// ---------------------------------------------------------------------------
// Pell equation: find fundamental solution to x^2 - D*y^2 = 1
// Uses the continued fraction method.
// Returns {x, y} where x^2 - D*y^2 = 1
// ---------------------------------------------------------------------------

export function pellEquation(D: number): { x: number; y: number } {
  if (D < 0) throw new Error('D must be non-negative')
  if (isPerfectSquare(D)) throw new Error('D must not be a perfect square')

  const { a0, period } = continuedFractionSqrt(D)

  // Check if a0 alone works
  if (a0 * a0 - D === 1) {
    return { x: a0, y: 1 }
  }

  // Build convergents using recurrence
  // h_{-2} = 0, h_{-1} = 1, h_n = a_n * h_{n-1} + h_{n-2}
  // k_{-2} = 1, k_{-1} = 0, k_n = a_n * k_{n-1} + k_{n-2}
  let hM2 = 0, hM1 = 1
  let kM2 = 1, kM1 = 0

  let idx = 0
  const maxIter = period.length * 2 + 2
  while (idx < maxIter) {
    const aN = idx === 0 ? a0 : period[(idx - 1) % period.length]
    const hN = aN * hM1 + hM2
    const kN = aN * kM1 + kM2

    hM2 = hM1; hM1 = hN
    kM2 = kM1; kM1= kN

    if (hN * hN - D * kN * kN === 1) {
      return { x: hN, y: kN }
    }
    idx++
  }

  throw new Error('Could not find fundamental solution for Pell equation')
}

// ---------------------------------------------------------------------------
// Generate n solutions to x^2 - D*y^2 = 1 from fundamental solution
// ---------------------------------------------------------------------------

export function pellSolutions(D: number, n: number): { x: number; y: number }[] {
  const fundamental = pellEquation(D)
  const solutions: { x: number; y: number }[] = []

  let x = fundamental.x
  let y = fundamental.y

  for (let i = 0; i < n; i++) {
    solutions.push({ x, y })
    const newX = fundamental.x * x + D * fundamental.y * y
    const newY = fundamental.x * y + fundamental.y * x
    x = newX
    y = newY
  }

  return solutions
}

// ---------------------------------------------------------------------------
// Check if a is a a quadratic residue mod p using Euler's criterion
// ---------------------------------------------------------------------------

export function isQuadraticResidue(a: number, p: number): boolean {
  if (p <= 1) return false
  if (p === 2) return true
  if (!isPrime(p)) throw new Error('p must be prime')
  a = ((a % p) + p) % p
  if (a === 0) return true
  let result = 1
  let base = a
  let exp = (p - 1) / 2
  while (exp > 0) {
    if (exp % 2 === 1) result = (result * base) % p
    exp = Math.floor(exp / 2)
    base = (base * base) % p
  }
  return result === 1
}

// ---------------------------------------------------------------------------
// Sum of two squares: check if n = x^2 + y^2, return representation or null
// Uses the fact that n is sum of two squares iff every prime factor
// p = 3 (mod 4) appears with even exponent.
// ---------------------------------------------------------------------------

export function sumOfTwoSquares(n: number): { x: number; y: number } | null {
  if (n < 0) return null
  if (n === 0) return { x: 0, y: 0 }

  let remaining = n
  for (let p = 2; p * p <= remaining; p++) {
    if (remaining % p === 0) {
      let exp = 0
      while (remaining % p === 0) {
        exp++
        remaining /= p
      }
      if (p % 4 === 3 && exp % 2 !== 0) return null
    }
  }
  if (remaining > 1 && remaining % 4 === 3) return null

  for (let x = 0; x * x <= n; x++) {
    const ySq = n - x * x
    const y = integerSqrt(ySq)
    if (y * y === ySq) {
      return { x, y }
    }
  }

  return null
}

// ---------------------------------------------------------------------------
// Sum of three squares: check Legendre's three-square theorem condition
// n is sum of 3 squares iff n is NOT of the form 4^a * (8b + 7)
// ---------------------------------------------------------------------------

export function sumOfThreeSquares(n: number): boolean {
  if (n < 0) return false
  let m = n
  while (m % 4 === 0) {
    m = Math.floor(m / 4)
  }
  return m % 8 !== 7
}

// ---------------------------------------------------------------------------
// Sum of four squares: Lagrange's four-square theorem
// Every n >= 0 is sum of four squares. Find a representation.
// ---------------------------------------------------------------------------

export function sumOfFourSquares(n: number): { a: number; b: number; c: number; d: number } {
  if (n < 0) throw new Error('n must be non-negative')
  if (n === 0) return { a: 0, b: 0, c: 0, d: 0 }

  // 1 square
  const s1 = integerSqrt(n)
  if (s1 * s1 === n) return { a: s1, b: 0, c: 0, d: 0 }

  // 2 squares
  const twoSq = sumOfTwoSquares(n)
  if (twoSq !== null) return { a: twoSq.x, b: twoSq.y, c: 0, d: 0 }

  // 3 squares
  if (sumOfThreeSquares(n)) {
    for (let a = 0; a * a <= n; a++) {
      const rem1 = n - a * a
      const ts = sumOfTwoSquares(rem1)
      if (ts !== null) return { a, b: ts.x, c: ts.y, d: 0 }
    }
  }

  // 4 squares: try a from 0 to sqrt(n)
  for (let a = 0; a * a <= n; a++) {
    const rem = n - a * a
    const s = integerSqrt(rem)
    if (s * s === rem) return { a, b: s, c: 0, d: 0 }
    const ts = sumOfTwoSquares(rem)
    if (ts !== null) return { a, b: ts.x, c: ts.y, d: 0 }
    if (sumOfThreeSquares(rem)) {
      for (let b = 0; b * b <= rem; b++) {
        const rem2 = rem - b * b
        const ts2 = sumOfTwoSquares(rem2)
        if (ts2 !== null) return { a, b, c: ts2.x, d: ts2.y }
      }
    }
  }

  throw new Error('Could not find four-square representation')
}

// ---------------------------------------------------------------------------
// Fermat's Last Theorem: verify no solutions to a^n + b^n = c^n
// for small n and bounded search
// ---------------------------------------------------------------------------

export function fermatLastTheorem(n: number, bound: number = 50): {
  hasSolution: boolean
  a: number; b: number; c: number
} {
  if (n <= 2) return { hasSolution: true, a: 0, b: 0, c: 0 }

  for (let a = 1; a <= bound; a++) {
    for (let b = a; b <= bound; b++) {
      const lhs = Math.pow(a, n) + Math.pow(b, n)
      const cLow = b + 1
      const cHigh = Math.max(b + 2, Math.ceil(Math.pow(lhs, 1 / n)) + 1)
      for (let c = cLow; c <= cHigh; c++) {
        const cPow = Math.pow(c, n)
        if (cPow === lhs) return { hasSolution: true, a, b, c }
        if (cPow > lhs) break
      }
    }
  }

  return { hasSolution: false, a: 0, b: 0, c: 0 }
}

// ---------------------------------------------------------------------------
// Catalan conjecture (Mihăilescu's theorem): verify for small cases
// The only consecutive perfect powers are 8 and 9 (2^3 and 3^2)
// ---------------------------------------------------------------------------

export function catalanConjecture(bound: number = 100): {
  consecutivePairs: { a: number; b: number; aBase: number; aExp: number; bBase: number; bExp: number }[]
} {
  const perfectPowers = new Map<number, { base: number; exp: number }>()
  for (let base = 2; base * base <= bound; base++) {
    let val = base * base
    let exp = 2
    while (val <= bound) {
      if (!perfectPowers.has(val)) {
        perfectPowers.set(val, { base, exp })
      }
      val *= base
      exp++
    }
  }

  const consecutivePairs: { a: number; b: number; aBase: number; aExp: number; bBase: number; bExp: number }[] = []
  const powers = Array.from(perfectPowers.entries()).sort((a, b) => a[0] - b[0])

  for (let i = 0; i < powers.length - 1; i++) {
    if (powers[i + 1][0] - powers[i][0] === 1) {
      consecutivePairs.push({
        a: powers[i][0],
        b: powers[i + 1][0],
        aBase: powers[i][1].base,
        aExp: powers[i][1].exp,
        bBase: powers[i + 1][1].base,
        bExp: powers[i + 1][1].exp,
      })
    }
  }

  return { consecutivePairs }
}

// ---------------------------------------------------------------------------
// Pythagorean triples: generate primitive triples up to limit using Euclid's formula
// m > n > 0, coprime, not both odd
// a = m^2 - n^2, b = 2mn, c = m^2 + n^2
// ---------------------------------------------------------------------------

export function pythagoreanTriples(limit: number): { a: number; b: number; c: number }[] {
  const triples: { a: number; b: number; c: number }[] = []
  for (let m = 2; m * m <= limit; m++) {
    for (let n = 1; n < m; n++) {
      if (gcd(m, n) !== 1) continue
      if (m % 2 === 1 && n % 2 === 1) continue
      const a = m * m - n * n
      const b = 2 * m * n
      const c = m * m + n * n
      if (c > limit) continue
      const triple = a < b ? { a, b, c } : { a: b, b: a, c }
      triples.push(triple)
    }
  }
  return triples.sort((x, y) => x.c - y.c)
}

// ---------------------------------------------------------------------------
// Check if Pythagorean triple is primitive (gcd(a, b, c) = 1)
// ---------------------------------------------------------------------------

export function isPrimitive(a: number, b: number, c: number): boolean {
  return gcd(gcd(a, b), c) === 1
}

// ---------------------------------------------------------------------------
// Cornacchia's algorithm: solve x^2 + a*y^2 = p for prime p
// Returns {x, y} if solution exists, null otherwise
// ---------------------------------------------------------------------------

export function cornacchiaAlgorithm(a: number, p: number): { x: number; y: number } | null {
  if (!isPrime(p)) throw new Error('p must be prime')
  if (a <= 0) throw new Error('a must be positive')
  const negA = ((-a) % p + p) % p
  let r0 = -1
  for (let r = 0; r < p; r++) {
    if ((r * r) % p === negA) {
      r0 = r
      break
    }
  }
  if (r0 === -1) return null
  let rPrev = p
  let rCurr = r0
  const threshold = Math.floor(Math.sqrt(p))
  while (rCurr > threshold) {
    const temp = rCurr
    rCurr = rPrev % rCurr
    rPrev = temp
  }
  const sSq = (p - rCurr * rCurr) / a
  if (sSq !== Math.floor(sSq) || sSq < 0) return null
  const s = integerSqrt(sSq)
  if (s * s !== sSq) return null
  return { x: rCurr, y: s }
}

// ---------------------------------------------------------------------------
// Legendre equation: check solvability of a*x^2 + b*y^2 + c*z^2 = n
// ---------------------------------------------------------------------------

export function legendreEquation(a: number, b: number, c: number, n: number): {
  solvable: boolean
  x: number; y: number; z: number
} {
  const bound = Math.ceil(Math.sqrt(Math.abs(n) + 1)) + 1
  const czValues = new Map<number, number>()
  for (let z = 0; z <= bound; z++) {
    const val = c * z * z
    if (!czValues.has(val)) czValues.set(val, z)
    if (val > Math.abs(n) * 2 && z > 0) break
  }
  for (let x = 0; x <= bound; x++) {
    for (let y = 0; y <= bound; y++) {
      const partial = a * x * x + b * y * y
      const remainder = n - partial
      const z = czValues.get(remainder)
      if (z !== undefined) {
        return { solvable: true, x, y, z }
      }
    }
  }
  return { solvable: false, x: 0, y: 0, z: 0 }
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

// Theorem 1: Extended GCD - gcd(a,b) divides both a and b
function extendedGCDDividesBoth(a: number, b: number): boolean {
  const { gcd: g } = extendedGCD(a, b)
  if (g === 0) return a === 0 && b === 0
  return a % g === 0 && b % g === 0
}

// Theorem 2: Linear Diophantine - solution exists iff gcd(a,b) | c
function linearDiophantineExists(a: number, b: number, c: number): boolean {
  const result = linearDiophantine(a, b, c)
  const g = gcd(a, b)
  if (c % g === 0) {
    if (!result.solutions) return false
    return a * result.x + b * result.y === c
  } else {
    return !result.solutions
  }
}

// Theorem 3: Pell equation has nontrivial solution for non-square D
function pellNontrivialSolution(): boolean {
  const testCases = [2, 3, 5, 6, 7, 8, 10, 11, 13, 14]
  for (const D of testCases) {
    const { x, y } = pellEquation(D)
    if (y === 0) return false
    if (x * x - D * y * y !== 1) return false
  }
  return true
}

// Theorem 4: Fundamental solution of x^2 - 2*y^2 = 1 is (3, 2)
function pellFundamentalSolution2(): boolean {
  const { x, y } = pellEquation(2)
  return x === 3 && y === 2
}

// Theorem 5: Continued fraction of sqrt(2) is [1; 2, 2, 2, ...]
function continuedFractionSqrt2(): boolean {
  const { a0, period } = continuedFractionSqrt(2)
  if (a0 !== 1) return false
  if (period.length !== 1) return false
  return period[0] === 2
}

// Theorem 6: Every prime p = 1 (mod 4) is sum of two squares
function primesOneModFour(): boolean{
  for (let p = 5; p <= 50; p++) {
    if (isPrime(p) && p % 4 === 1) {
      const result = sumOfTwoSquares(p)
      if (result === null) return false
      if (result.x * result.x + result.y * result.y !== p) return false
    }
  }
  return true
}

// Theorem 7: Legendre three-square: n is sum of 3 squares iff not 4^a(8b+7)
function legendreThreeSquareTheorem(): boolean {
  // Verify the Legendre condition against brute-force for small n
  for (let n = 0; n <= 20; n++) {
    const legendreCondition = sumOfThreeSquares(n)
    // Brute-force check if n is actually a sum of 3 squares
    let bruteForce = false
    for (let x = 0; x * x <= n && !bruteForce; x++) {
      for (let y = 0; y * y <= n - x * x && !bruteForce; y++) {
        const zSq = n - x * x - y * y
        const z = integerSqrt(zSq)
        if (z * z === zSq) bruteForce = true
      }
    }
    if (legendreCondition !== bruteForce) return false
  }
  return true
}

// Theorem 8: Lagrange four-square: every n >= 0 is sum of four squares
function lagrangeFourSquareTheorem(): boolean {
  for (let n = 0; n <= 30; n++) {
    const { a, b, c, d } = sumOfFourSquares(n)
    if (a * a + b * b + c * c + d * d !== n) return false
  }
  return true
}

// Theorem 9: Pythagorean triple generation via Euclid's formula
function pythagoreanTripleEuclid(): boolean {
  const triples = pythagoreanTriples(100)
  for (const t of triples) {
    if (t.a * t.a + t.b * t.b !== t.c * t.c) return false
    if (!isPrimitive(t.a, t.b, t.c)) return false
  }
  const has345 = triples.some(t => t.a === 3 && t.b === 4 && t.c === 5)
  const has51213 = triples.some(t => t.a === 5 && t.b === 12 && t.c === 13)
  const has81517 = triples.some(t => t.a === 8 && t.b === 15 && t.c === 17)
  return has345 && has51213 && has81517
}

// Theorem 10: Catalan conjecture - only 8 and 9 differ by 1 among perfect powers
function catalanConjectureTheorem(): boolean {
  const { consecutivePairs } = catalanConjecture(200)
  if (consecutivePairs.length !== 1) return false
  const pair = consecutivePairs[0]
  return pair.a === 8 && pair.b === 9 && pair.aBase === 2 && pair.aExp === 3 &&
    pair.bBase === 3 && pair.bExp === 2
}

// Theorem 11: Bezout's identity from extended GCD
function bezoutIdentity(): boolean {
  const testCases = [
    [12, 18],
    [35, 15],
    [240, 46],
    [13, 7],
    [100, 75],
    [17, 0],
    [0, 13],
  ]
  for (const [a, b] of testCases) {
    const { gcd: g, x, y } = extendedGCD(a, b)
    if (a === 0 && b === 0) continue
    if (a * x + b * y !== g) return false
    if (g !== gcd(a, b)) return false
  }
  return true
}

// Theorem 12: Sum of two squares characterization
function sumOfTwoSquaresCharacterization(): boolean {
  const yesCases = [1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29]
  for (const n of yesCases) {
    const result = sumOfTwoSquares(n)
    if (result === null) return false
    if (result.x * result.x + result.y * result.y !== n) return false
  }
  const noCases = [3, 6, 7, 11, 12, 14, 15, 19, 21, 22, 23, 24, 27, 28]
  for (const n of noCases) {
    if (sumOfTwoSquares(n) !== null) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Run all theorems
// ---------------------------------------------------------------------------

export function runDiophantineTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  results.push({ name: 'extended_gcd_divides_both', result: extendedGCDDividesBoth(12, 18) && extendedGCDDividesBoth(35, 15) && extendedGCDDividesBoth(240, 46) })
  results.push({ name: 'linear_diophantine_exists', result: linearDiophantineExists(12, 18, 30) && linearDiophantineExists(12, 18, 7) === false && linearDiophantineExists(35, 15, 10) })
  results.push({ name: 'pell_nontrivial_solution', result: pellNontrivialSolution() })
  results.push({ name: 'pell_fundamental_sqrt2', result: pellFundamentalSolution2() })
  results.push({ name: 'continued_fraction_sqrt2', result: continuedFractionSqrt2() })
  results.push({ name: 'primes_1_mod_4_sum_two_squares', result: primesOneModFour() })
  results.push({ name: 'legendre_three_square_theorem', result: legendreThreeSquareTheorem() })
  results.push({ name: 'lagrange_four_square_theorem', result: lagrangeFourSquareTheorem() })
  results.push({ name: 'pythagorean_triple_euclid', result: pythagoreanTripleEuclid() })
  results.push({ name: 'catalan_conjecture', result: catalanConjectureTheorem() })
  results.push({ name: 'bezout_identity', result: bezoutIdentity() })
  results.push({ name: 'sum_of_two_squares_characterization', result: sumOfTwoSquaresCharacterization() })

  return results
}
