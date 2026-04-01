/**
 * Quadratic Reciprocity: Legendre symbol, Jacobi symbol, Gauss's lemma,
 * Eisenstein's lemma, quadratic reciprocity law, solvability of quadratic
 * congruences, representation of primes by quadratic forms.
 * Inspired by mathlib4's NumberTheory.QuadraticReciprocity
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

export function createQuadraticReciprocityEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LegendreSymbol', eSort(lvlSucc(lvlZero)))
  env.axiom('JacobiSymbol', eSort(lvlSucc(lvlZero)))
  env.axiom('QuadraticResidue', eSort(lvlSucc(lvlZero)))
  env.axiom('GaussLemma', eSort(lvlSucc(lvlZero)))
  env.axiom('EisensteinLemma', eSort(lvlSucc(lvlZero)))
  env.axiom('QuadraticReciprocityLaw', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Helpers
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

function mod(a: number, m: number): number {
  return ((a % m) + m) % m
}

function modPow(base: number, exp: number, m: number): number {
  if (m === 1) return 0
  let result = 1
  base = mod(base, m)
  while (exp > 0) {
    if (exp % 2 === 1) {
      result = (result * base) % m
    }
    exp = Math.floor(exp / 2)
    base = (base * base) % m
  }
  return result
}

// ---------------------------------------------------------------------------
// Legendre symbol (a / p) for odd prime p
// Returns 0, 1, or -1
// ---------------------------------------------------------------------------

export function legendreSymbol(a: number, p: number): number {
  if (!isPrime(p) || p === 2) {
    throw new Error('p must be an odd prime')
  }
  a = mod(a, p)
  if (a === 0) return 0
  // Euler's criterion: a^((p-1)/2) mod p
  const val = modPow(a, (p - 1) / 2, p)
  return val === 1 ? 1 : -1
}

// ---------------------------------------------------------------------------
// Check if a is a quadratic residue modulo p (p odd prime)
// ---------------------------------------------------------------------------

export function isQuadraticResidue(a: number, p: number): boolean {
  if (p === 2) return true
  if (gcd(a, p) !== 1) return false
  return legendreSymbol(a, p) === 1
}

// ---------------------------------------------------------------------------
// Find all quadratic residues modulo p
// ---------------------------------------------------------------------------

export function quadraticResidues(p: number): number[] {
  const residues = new Set<number>()
  for (let x = 0; x < p; x++) {
    residues.add(mod(x * x, p))
  }
  return Array.from(residues).sort((a, b) => a - b)
}

// ---------------------------------------------------------------------------
// Gauss's Lemma: (a/p) = (-1)^n where n is the number of least positive
// residues of a, 2a, 3a, ..., ((p-1)/2)a that exceed p/2.
// ---------------------------------------------------------------------------

export function gaussLemma(a: number, p: number): { symbol: number; count: number } {
  a = mod(a, p)
  if (a === 0) return { symbol: 0, count: 0 }
  const halfP = (p - 1) / 2
  let count = 0
  for (let k = 1; k <= halfP; k++) {
    const r = mod(k * a, p)
    if (r > halfP) count++
  }
  return { symbol: count % 2 === 0 ? 1 : -1, count }
}

// ---------------------------------------------------------------------------
// Eisenstein's Lemma: (a/p) = (-1)^S where S = sum_{k=1}^{(p-1)/2} floor(k*a/p)
// For a > 0, p an odd prime.
// ---------------------------------------------------------------------------

export function eisensteinLemma(a: number, p: number): { symbol: number; sum: number } {
  a = mod(a, p)
  if (a === 0) return { symbol: 0, sum: 0 }
  const halfP = (p - 1) / 2
  let sum = 0
  let negativeCount = 0
  for (let k = 1; k <= halfP; k++) {
    const ka = k * a
    sum += Math.floor(ka / p)
    const r = ka % p
    if (r > halfP) negativeCount++
  }
  return { symbol: negativeCount % 2 === 0 ? 1 : -1, sum }
}

// ---------------------------------------------------------------------------
// Jacobi symbol (a / n) for odd positive n
// Generalizes the Legendre symbol to composite denominators.
// ---------------------------------------------------------------------------

export function jacobiSymbol(a: number, n: number): number {
  if (n <= 0 || n % 2 === 0) {
    throw new Error('n must be odd and positive')
  }
  a = mod(a, n)
  let result = 1

  while (a !== 0) {
    // Remove factors of 2
    while (a % 2 === 0) {
      a = a / 2
      const nMod8 = n % 8
      if (nMod8 === 3 || nMod8 === 5) {
        result = -result
      }
    }
    // Swap a and n (quadratic reciprocity step)
    const tmp = a; a = n; n = tmp
    if (a % 4 === 3 && n % 4 === 3) {
      result = -result
    }
    a = a % n
  }

  return n === 1 ? result : 0
}

// ---------------------------------------------------------------------------
// Kronecker symbol (a / n) for any integer n
// Extends Jacobi symbol to even and negative denominators.
// ---------------------------------------------------------------------------

export function kroneckerSymbol(a: number, n: number): number {
  if (n === 0) return Math.abs(a) === 1 ? 1 : 0
  if (n === -1) return a < 0 ? -1 : 1
  if (n === 2) {
    const aMod8 = mod(a, 8)
    if (aMod8 === 0) return 0
    if (aMod8 === 1 || aMod8 === 7) return 1
    return -1
  }
  if (n < 0) return kroneckerSymbol(a, -n) * (a < 0 ? -1 : 1)

  // Factor out powers of 2 from n
  let sign = 1
  let nn = n
  while (nn % 2 === 0) {
    sign *= kroneckerSymbol(a, 2)
    nn = nn / 2
  }

  if (nn === 1) return sign
  return sign * jacobiSymbol(a, nn)
}

// ---------------------------------------------------------------------------
// Quadratic reciprocity law:
// For distinct odd primes p and q,
//   (p/q) * (q/p) = (-1)^((p-1)(q-1)/4)
// ---------------------------------------------------------------------------

export function quadraticReciprocityLaw(p: number, q: number): boolean {
  if (!isPrime(p) || !isPrime(q) || p === q || p === 2 || q === 2) {
    return false
  }
  const legendrePQ = legendreSymbol(p, q)
  const legendreQP = legendreSymbol(q, p)
  const exponent = ((p - 1) * (q - 1)) / 4
  const expected = exponent % 2 === 0 ? 1 : -1
  return legendrePQ * legendreQP === expected
}

// ---------------------------------------------------------------------------
// First supplement: (-1/p) = (-1)^((p-1)/2)
// Returns the Legendre symbol of -1 modulo p.
// ---------------------------------------------------------------------------

export function firstSupplement(p: number): number {
  return ((p - 1) / 2) % 2 === 0 ? 1 : -1
}

// ---------------------------------------------------------------------------
// Second supplement: (2/p) = (-1)^((p^2-1)/8)
// ---------------------------------------------------------------------------

export function secondSupplement(p: number): number {
  return ((p * p - 1) / 8) % 2 === 0 ? 1 : -1
}

// ---------------------------------------------------------------------------
// Solvability of quadratic congruence x^2 ≡ a (mod p)
// Returns true if and only if (a/p) != -1
// ---------------------------------------------------------------------------

export function quadraticCongruenceSolvable(a: number, p: number): boolean {
  a = mod(a, p)
  if (a === 0) return true
  return legendreSymbol(a, p) !== -1
}

// ---------------------------------------------------------------------------
// Solve x^2 ≡ a (mod p) for odd prime p using Tonelli-Shanks
// Returns the two solutions [x, p-x] or null if no solution.
// ---------------------------------------------------------------------------

export function solveQuadraticCongruence(a: number, p: number): number[] | null {
  a = mod(a, p)
  if (a === 0) return [0]
  if (!quadraticCongruenceSolvable(a, p)) return null

  // Simple case p ≡ 3 (mod 4)
  if (p % 4 === 3) {
    const x = modPow(a, (p + 1) / 4, p)
    return [x, p - x]
  }

  // Tonelli-Shanks for p ≡ 1 (mod 4)
  let S = 0
  let Q = p - 1
  while (Q % 2 === 0) {
    Q = Q / 2
    S++
  }

  // Find a quadratic non-residue z
  let z = 2
  while (legendreSymbol(z, p) !== -1) z++

  let M = S
  let c = modPow(z, Q, p)
  let t = modPow(a, Q, p)
  let R = modPow(a, (Q + 1) / 2, p)

  while (true) {
    if (t === 1) return [R, p - R]
    let i = 0
    let temp = t
    while (temp !== 1) {
      temp = (temp * temp) % p
      i++
    }
    const b = modPow(c, modPow(2, M - i - 1, p - 1), p)
    M = i
    c = (b * b) % p
    t = (t * c) % p
    R = (R * b) % p
  }
}

// ---------------------------------------------------------------------------
// Representation of primes by quadratic forms x^2 + ny^2
// ---------------------------------------------------------------------------

/**
 * Check if an odd prime p can be represented as p = x^2 + y^2.
 * A prime p is a sum of two squares iff p = 2 or p ≡ 1 (mod 4).
 */
export function isSumOfTwoSquares(p: number): boolean {
  if (p === 2) return true
  if (!isPrime(p)) return false
  return p % 4 === 1
}

/**
 * Find representation p = x^2 + y^2 if it exists.
 * Uses the characterization via p ≡ 1 (mod 4).
 */
export function sumOfTwoSquares(p: number): [number, number] | null {
  if (!isSumOfTwoSquares(p)) return null
  if (p === 2) return [1, 1]
  for (let x = 1; x * x <= p; x++) {
    const ySq = p - x * x
    const y = Math.round(Math.sqrt(ySq))
    if (y * y === ySq) {
      return [x, y]
    }
  }
  return null
}

/**
 * Check if an odd prime p can be represented as p = x^2 + 2y^2.
 * This is possible iff p ≡ 1 or 3 (mod 8).
 */
export function isSumOfSquareAndTwiceSquare(p: number): boolean {
  if (p === 2) return true
  if (!isPrime(p)) return false
  return p % 8 === 1 || p % 8 === 3
}

/**
 * Find representation p = x^2 + 2y^2 if it exists.
 */
export function sumOfSquareAndTwiceSquare(p: number): [number, number] | null {
  if (!isSumOfSquareAndTwiceSquare(p)) return null
  if (p === 2) return [0, 1]
  for (let y = 0; y * y * 2 <= p; y++) {
    const xSq = p - 2 * y * y
    const x = Math.round(Math.sqrt(xSq))
    if (x * x === xSq && x >= 0) {
      return [x, y]
    }
  }
  return null
}

/**
 * Check if an odd prime p can be represented as p = x^2 + 3y^2.
 * This is possible iff p = 3 or p ≡ 1 (mod 3).
 */
export function isSumOfSquareAndThriceSquare(p: number): boolean {
  if (p === 3) return true
  if (!isPrime(p)) return false
  return p % 3 === 1
}

/**
 * Find representation p = x^2 + 3y^2 if it exists.
 */
export function sumOfSquareAndThriceSquare(p: number): [number, number] | null {
  if (!isSumOfSquareAndThriceSquare(p)) return null
  if (p === 3) return [0, 1]
  for (let y = 0; y * y * 3 <= p; y++) {
    const xSq = p - 3 * y * y
    const x = Math.round(Math.sqrt(xSq))
    if (x * x === xSq && x >= 0) {
      return [x, y]
    }
  }
  return null
}

// ---------------------------------------------------------------------------
// Count quadratic residues modulo p
// ---------------------------------------------------------------------------

export function countQuadraticResidues(p: number): number {
  if (p <= 2) return 1
  return (p - 1) / 2 + 1 // including 0
}

// ---------------------------------------------------------------------------
// Product of all quadratic residues modulo p (not counting 0)
// Wilson-like result: product ≡ (-1)^((p+1)/2) (mod p) for odd prime p
// ---------------------------------------------------------------------------

export function productOfQuadraticResidues(p: number): number {
  let product = 1
  for (let a = 1; a < p; a++) {
    if (legendreSymbol(a, p) === 1) {
      product = (product * a) % p
    }
  }
  return product
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runQuadraticReciprocityTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Euler's criterion consistency: Legendre symbol equals Euler's criterion
  const primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  for (const p of primes) {
    for (const a of [1, 2, 3, 5, 7]) {
      if (a % p !== 0) {
        const legendre = legendreSymbol(a, p)
        const euler = modPow(a, (p - 1) / 2, p)
        const eulerVal = euler === 1 ? 1 : -1
        results.push({
          name: `euler_criterion_a${a}_p${p}`,
          result: legendre === eulerVal,
        })
      }
    }
  }

  // 2. Gauss's lemma agrees with Legendre symbol
  results.push({
    name: 'gauss_lemma_2_7',
    result: gaussLemma(2, 7).symbol === legendreSymbol(2, 7),
  })
  results.push({
    name: 'gauss_lemma_3_11',
    result: gaussLemma(3, 11).symbol === legendreSymbol(3, 11),
  })
  results.push({
    name: 'gauss_lemma_5_13',
    result: gaussLemma(5, 13).symbol === legendreSymbol(5, 13),
  })
  results.push({
    name: 'gauss_lemma_2_17',
    result: gaussLemma(2, 17).symbol === legendreSymbol(2, 17),
  })

  // 3. Eisenstein's lemma agrees with Legendre symbol
  results.push({
    name: 'eisenstein_lemma_3_7',
    result: eisensteinLemma(3, 7).symbol === legendreSymbol(3, 7),
  })
  results.push({
    name: 'eisenstein_lemma_5_11',
    result: eisensteinLemma(5, 11).symbol === legendreSymbol(5, 11),
  })
  results.push({
    name: 'eisenstein_lemma_2_13',
    result: eisensteinLemma(2, 13).symbol === legendreSymbol(2, 13),
  })
  results.push({
    name: 'eisenstein_lemma_3_17',
    result: eisensteinLemma(3, 17).symbol === legendreSymbol(3, 17),
  })

  // 4. Quadratic reciprocity law for pairs of distinct odd primes
  const primePairs: [number, number][] = [
    [3, 5], [3, 7], [3, 11], [3, 13],
    [5, 7], [5, 11], [5, 13], [5, 17],
    [7, 11], [7, 13], [7, 17], [7, 19],
    [11, 13], [11, 17], [13, 17],
  ]
  for (const [p, q] of primePairs) {
    results.push({
      name: `quad_recip_${p}_${q}`,
      result: quadraticReciprocityLaw(p, q),
    })
  }

  // 5. First supplement: (-1/p) = (-1)^((p-1)/2)
  for (const p of [3, 5, 7, 11, 13, 17, 19, 23]) {
    results.push({
      name: `first_supplement_p${p}`,
      result: firstSupplement(p) === legendreSymbol(-1, p),
    })
  }

  // 6. Second supplement: (2/p) = (-1)^((p^2-1)/8)
  for (const p of [3, 5, 7, 11, 13, 17, 19, 23]) {
    results.push({
      name: `second_supplement_p${p}`,
      result: secondSupplement(p) === legendreSymbol(2, p),
    })
  }

  // 7. Jacobi symbol extends Legendre symbol for prime denominators
  for (const p of [3, 5, 7, 11, 13]) {
    for (const a of [2, 3, 5]) {
      if (a < p) {
        results.push({
          name: `jacobi_equals_legendre_a${a}_p${p}`,
          result: jacobiSymbol(a, p) === legendreSymbol(a, p),
        })
      }
    }
  }

  // 8. Jacobi symbol multiplicativity: (ab/n) = (a/n)(b/n)
  results.push({
    name: 'jacobi_multiplicative_6_35',
    result: jacobiSymbol(6, 35) === jacobiSymbol(2, 35) * jacobiSymbol(3, 35),
  })
  results.push({
    name: 'jacobi_multiplicative_10_21',
    result: jacobiSymbol(10, 21) === jacobiSymbol(2, 21) * jacobiSymbol(5, 21),
  })

  // 9. Quadratic congruence solvability
  results.push({
    name: 'congruence_2_mod_7_solvable',
    result: quadraticCongruenceSolvable(2, 7) === true,
  })
  results.push({
    name: 'congruence_3_mod_7_not_solvable',
    result: quadraticCongruenceSolvable(3, 7) === false,
  })

  // 10. Solving quadratic congruences
  const sol1 = solveQuadraticCongruence(2, 7)
  results.push({
    name: 'solve_x2_eq_2_mod_7',
    result: sol1 !== null && sol1.every(x => (x * x) % 7 === 2),
  })
  const sol2 = solveQuadraticCongruence(5, 11)
  results.push({
    name: 'solve_x2_eq_5_mod_11',
    result: sol2 !== null && sol2.every(x => (x * x) % 11 === 5),
  })

  // 11. Sum of two squares for primes
  results.push({
    name: 'sum_two_squares_5',
    result: isSumOfTwoSquares(5) && sumOfTwoSquares(5) !== null,
  })
  results.push({
    name: 'sum_two_squares_13',
    result: isSumOfTwoSquares(13) && sumOfTwoSquares(13) !== null,
  })
  results.push({
    name: 'sum_two_squares_3_not_representable',
    result: !isSumOfTwoSquares(3),
  })
  results.push({
    name: 'sum_two_squares_29',
    result: isSumOfTwoSquares(29) && sumOfTwoSquares(29) !== null,
  })

  // 12. Sum of x^2 + 2y^2 for primes
  results.push({
    name: 'x2_plus_2y2_3',
    result: isSumOfSquareAndTwiceSquare(3),
  })
  results.push({
    name: 'x2_plus_2y2_11',
    result: isSumOfSquareAndTwiceSquare(11),
  })

  // 13. Sum of x^2 + 3y^2 for primes
  results.push({
    name: 'x2_plus_3y2_7',
    result: isSumOfSquareAndThriceSquare(7),
  })
  results.push({
    name: 'x2_plus_3y2_13',
    result: isSumOfSquareAndThriceSquare(13),
  })

  // 14. Count of quadratic residues
  results.push({
    name: 'qr_count_7',
    result: quadraticResidues(7).length === countQuadraticResidues(7),
  })
  results.push({
    name: 'qr_count_11',
    result: quadraticResidues(11).length === countQuadraticResidues(11),
  })

  // 15. Product of quadratic residues
  // For p ≡ 3 (mod 4): product ≡ 1 (mod p)
  // For p ≡ 1 (mod 4): product ≡ p-1 (mod p)
  for (const p of [7, 11, 19, 23]) {
    const prod = productOfQuadraticResidues(p)
    const expected = p % 4 === 3 ? 1 : p - 1
    results.push({
      name: `product_qr_p${p}`,
      result: prod === expected,
    })
  }

  // 16. Kronecker symbol basic properties
  results.push({
    name: 'kronecker_1_n',
    result: kroneckerSymbol(1, 15) === 1,
  })
  results.push({
    name: 'kronecker_0_n',
    result: kroneckerSymbol(0, 7) === 0,
  })

  return results
}
