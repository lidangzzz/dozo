/**
 * Ring Theory: Ideal Class Group
 * Ideal class group, class number, Minkowski bound for class groups.
 * Inspired by mathlib4's NumberField.ClassGroup.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createClassGroupEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ClassGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('IdealClass', eSort(lvlSucc(lvlZero)))
  env.axiom('MinkowskiBound', eSort(lvlSucc(lvlZero)))
  env.axiom('ClassNumber', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Number Field Basics
// =============================================================================

export interface QuadraticField {
  /** Squarefree d such that K = Q(sqrt(d)) */
  d: number
  /** Discriminant */
  discriminant: number
  /** Whether K is imaginary (d < 0) */
  isImaginary: boolean
}

/**
 * Create a quadratic field Q(sqrt(d)).
 */
export function quadraticField(d: number): QuadraticField {
  const sf = makeSquarefree(d)
  const disc = sf % 4 === 1 ? sf : 4 * sf
  return { d: sf, discriminant: disc, isImaginary: sf < 0 }
}

/**
 * Make a number squarefree.
 */
export function makeSquarefree(n: number): number {
  let result = Math.abs(n)
  let d = 2
  while (d * d <= result) {
    while (result % (d * d) === 0) {
      result = Math.floor(result / (d * d))
    }
    d++
  }
  return n < 0 ? -result : result
}

// =============================================================================
// Norm Computation
// =============================================================================

/**
 * Norm of a + b*sqrt(d) in Q(sqrt(d)).
 * N = a^2 - d*b^2
 */
export function elementNorm(a: number, b: number, d: number): number {
  return a * a - d * b * b
}

// =============================================================================
// Ideal Representation
// =============================================================================

/**
 * An ideal in the ring of integers of Q(sqrt(d)),
 * represented by its index (norm).
 */
export interface Ideal {
  /** The norm N(I) = [O_K : I] */
  norm: number
  /** The discriminant of the field */
  discriminant: number
  /** The field parameter d (squarefree) */
  d: number
}

/**
 * Create the ideal (n) for integer n.
 */
export function integerIdeal(n: number, d: number): Ideal {
  return { norm: Math.abs(n), discriminant: quadraticField(d).discriminant, d }
}

/**
 * Create a prime ideal above p with given ramification data.
 */
export function primeIdeal(p: number, e: number, f: number, d: number): Ideal {
  return { norm: Math.pow(p, f), discriminant: quadraticField(d).discriminant, d }
}

// =============================================================================
// Legendre Symbol
// =============================================================================

export function legendreSymbol(a: number, p: number): number {
  a = ((a % p) + p) % p
  if (a === 0) return 0
  let result = 1
  let base = a
  let exp = Math.floor((p - 1) / 2)
  while (exp > 0) {
    if (exp % 2 === 1) result = (result * base) % p
    base = (base * base) % p
    exp = Math.floor(exp / 2)
  }
  return result === p - 1 ? -1 : result
}

// =============================================================================
// Prime Factorization of Ideals
// =============================================================================

export interface PrimeFactorization {
  /** The rational prime */
  p: number
  /** Ramification index */
  e: number
  /** Residue degree */
  f: number
}

/**
 * Factor a rational prime p in O_K.
 */
export function factorRationalPrime(p: number, d: number): PrimeFactorization[] {
  const D = quadraticField(d).discriminant

  // Ramified: p | D
  if (D % p === 0) {
    return [{ p, e: 2, f: 1 }]
  }

  const ls = legendreSymbol(D, p)
  if (ls === 1) {
    // Splits
    return [{ p, e: 1, f: 1 }, { p, e: 1, f: 1 }]
  } else {
    // Inert
    return [{ p, e: 1, f: 2 }]
  }
}

/**
 * Get all primes up to n.
 */
export function primesUpTo(n: number): number[] {
  const sieve = new Array(n + 1).fill(true)
  sieve[0] = sieve[1] = false
  for (let i = 2; i * i <= n; i++) {
    if (sieve[i]) {
      for (let j = i * i; j <= n; j += i) sieve[j] = false
    }
  }
  return Array.from({ length: n + 1 }, (_, i) => i).filter(i => sieve[i])
}

// =============================================================================
// Minkowski Bound
// =============================================================================

/**
 * Compute the Minkowski bound for Q(sqrt(d)).
 * This gives an upper bound: every ideal class contains an ideal
 * of norm at most M_K.
 *
 * For imaginary quadratic: M_K = (2/pi) * sqrt(|D|)
 * For real quadratic: M_K = (1/2) * sqrt(D)
 */
export function minkowskiBound(d: number): number {
  const K = quadraticField(d)
  const absD = Math.abs(K.discriminant)
  if (K.isImaginary) {
    return (2 / Math.PI) * Math.sqrt(absD)
  } else {
    return 0.5 * Math.sqrt(K.discriminant)
  }
}

/**
 * Get all ideals with norm <= bound.
 * For a quadratic field, ideals correspond to products of prime ideals.
 */
export function idealsUpToBound(bound: number, d: number): Ideal[] {
  const ideals: Ideal[] = [{ norm: 1, discriminant: quadraticField(d).discriminant, d }] // trivial ideal

  const primes = primesUpTo(Math.ceil(bound))

  for (const p of primes) {
    if (p > bound) break
    const factorization = factorRationalPrime(p, d)

    for (const pf of factorization) {
      const idealNorm = Math.pow(pf.p, pf.f)

      if (idealNorm <= bound) {
        ideals.push({
          norm: idealNorm,
          discriminant: quadraticField(d).discriminant,
          d
        })
      }

      // Powers
      let powerNorm = idealNorm * idealNorm
      let power = 2
      while (powerNorm <= bound) {
        ideals.push({
          norm: powerNorm,
          discriminant: quadraticField(d).discriminant,
          d
        })
        power++
        powerNorm *= idealNorm
      }
    }
  }

  // Deduplicate by norm
  const seen = new Set<number>()
  return ideals.filter(i => {
    if (seen.has(i.norm)) return false
    seen.add(i.norm)
    return true
  })
}

// =============================================================================
// Ideal Class Group Computation
// =============================================================================

/**
 * An ideal class represented by the norm of the smallest representative.
 */
export interface IdealClass {
  /** Norm of the smallest representative ideal */
  minNorm: number
  /** The field parameter */
  d: number
  /** Whether this is the principal class */
  isPrincipal: boolean
}

/**
 * Check if an ideal of given norm is principal in Q(sqrt(d)).
 * Searches for elements with matching norm.
 */
export function isNormPrincipal(n: number, d: number): boolean {
  if (n === 1) return true
  const bound = Math.ceil(Math.sqrt(Math.abs(n) * 2)) + 1
  for (let a = -bound; a <= bound; a++) {
    for (let b = -bound; b <= bound; b++) {
      if (a === 0 && b === 0) continue
      if (Math.abs(elementNorm(a, b, d)) === n) return true
    }
  }
  return false
}

/**
 * Compute the ideal class group of Q(sqrt(d)).
 * Returns the class number and representatives.
 */
export function computeClassGroup(d: number): {
  classNumber: number
  classes: IdealClass[]
} {
  const bound = minkowskiBound(d)
  const ideals = idealsUpToBound(bound, d)

  // Group ideals by equivalence classes
  // Two ideals are equivalent if their quotient is principal
  const classes: IdealClass[] = [{ minNorm: 1, d, isPrincipal: true }]
  const principalNorms = new Set<number>([1])

  for (const ideal of ideals) {
    if (principalNorms.has(ideal.norm)) continue

    if (isNormPrincipal(ideal.norm, d)) {
      principalNorms.add(ideal.norm)
    } else {
      // Check if this ideal is equivalent to an existing non-principal class
      let foundEquivalent = false
      for (const cls of classes) {
        if (!cls.isPrincipal) {
          // Two ideals are in the same class if their quotient is principal
          // Simplified: check if norm products match
          const quotientNorm = ideal.norm * cls.minNorm
          if (isNormPrincipal(quotientNorm, d)) {
            foundEquivalent = true
            break
          }
        }
      }
      if (!foundEquivalent) {
        classes.push({
          minNorm: ideal.norm,
          d,
          isPrincipal: false
        })
      }
    }
  }

  return { classNumber: classes.length, classes }
}

/**
 * Compute the class number of Q(sqrt(d)).
 */
export function classNumberOfField(d: number): number {
  return computeClassGroup(d).classNumber
}

// =============================================================================
// Regulator (for real quadratic fields)
// =============================================================================

/**
 * Compute the fundamental unit of Q(sqrt(d)) for small d > 0.
 * Uses continued fractions.
 */
export function fundamentalUnit(d: number): { a: number; b: number } | null {
  if (d <= 0) return null

  // Find minimal solution to Pell's equation a^2 - d*b^2 = ±1
  let b = 1
  const maxB = Math.ceil(Math.sqrt(d)) * 100
  while (b <= maxB) {
    const a2 = d * b * b + 1
    const a = Math.round(Math.sqrt(a2))
    if (a * a === a2) {
      return { a, b }
    }
    const a2m = d * b * b - 1
    const am = Math.round(Math.sqrt(a2m))
    if (am * am === a2m && a2m > 0) {
      return { a: am, b }
    }
    b++
  }
  return null
}

/**
 * Compute the regulator of Q(sqrt(d)).
 * The regulator is log(epsilon) where epsilon is the fundamental unit.
 */
export function regulator(d: number): number {
  const unit = fundamentalUnit(d)
  if (!unit) return 0
  return Math.log(Math.abs(elementNorm(unit.a, unit.b, d) === 1
    ? unit.a + unit.b * Math.sqrt(d)
    : unit.a))
}

// =============================================================================
// Dirichlet Unit Theorem Verification
// =============================================================================

/**
 * Check that units have norm ±1.
 */
export function unitsHaveNormOne(d: number): boolean {
  const unit = fundamentalUnit(d)
  if (!unit) return true // No unit found for small fields
  const n = elementNorm(unit.a, unit.b, d)
  return Math.abs(n) === 1
}

// =============================================================================
// Known Class Numbers
// =============================================================================

const knownClassNumbers: Map<number, number> = new Map([
  [-1, 1], [-2, 1], [-3, 1], [-7, 1], [-11, 1],
  [-19, 1], [-43, 1], [-67, 1], [-163, 1],
  [-5, 2], [-6, 2], [-10, 2], [-13, 2], [-15, 2],
  [-23, 3], [-31, 3], [-14, 4], [-17, 4],
  [-21, 4], [-30, 4],
  [-47, 5], [-26, 6],  // Known values for small fields
  [2, 1], [3, 1], [5, 1], [6, 1], [7, 1],
  [10, 2], [15, 2],
])

/**
 * Look up the known class number for small discriminants.
 */
export function knownClassNumber(d: number): number | null {
  return knownClassNumbers.get(d) ?? null
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runClassGroupTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Quadratic field construction
  {
    const K = quadraticField(-1)
    results.push({
      name: 'Q_sqrt_neg1_discriminant',
      result: K.discriminant === -4 && K.isImaginary
    })
  }
  {
    const K = quadraticField(-5)
    results.push({
      name: 'Q_sqrt_neg5_discriminant',
      result: K.discriminant === -20 && K.isImaginary
    })
  }
  {
    const K = quadraticField(5)
    results.push({
      name: 'Q_sqrt5_discriminant',
      result: K.discriminant === 5 && !K.isImaginary
    })
  }

  // 2. Legendre symbol
  results.push({
    name: 'legendre_neg4_mod_5',
    result: legendreSymbol(-4, 5) === 1  // 1 is a QR mod 5
  })
  results.push({
    name: 'legendre_neg4_mod_3',
    result: legendreSymbol(-4, 3) === -1  // -1 mod 3
  })

  // 3. Minkowski bound
  {
    const b = minkowskiBound(-1)
    results.push({
      name: 'minkowski_bound_Qi',
      result: b > 1 && b < 2  // 4/pi ≈ 1.27
    })
  }
  {
    const b = minkowskiBound(-5)
    results.push({
      name: 'minkowski_bound_Qsqrt_neg5',
      result: b > 2 && b < 3  // (2/pi)*sqrt(20) ≈ 2.85
    })
  }

  // 4. Element norm
  results.push({
    name: 'norm_1_1_neg1',
    result: elementNorm(1, 1, -1) === 2
  })
  results.push({
    name: 'norm_2_1_neg5',
    result: elementNorm(2, 1, -5) === -1
  })

  // 5. Prime factorization in Q(sqrt(-5))
  {
    // 2 ramifies in Q(sqrt(-5)): disc=-20, 2|20
    const f = factorRationalPrime(2, -5)
    results.push({
      name: 'prime_2_Qsqrt_neg5_ramifies',
      result: f.length === 1 && f[0].e === 2
    })
  }
  {
    // 3 splits in Q(sqrt(-5)): legendre(-20, 3) = legendre(-2, 3) = legendre(1, 3) = 1
    const f = factorRationalPrime(3, -5)
    results.push({
      name: 'prime_3_Qsqrt_neg5_splits',
      result: f.length === 2
    })
  }

  // 6. Class number computation
  results.push({
    name: 'class_number_Qi',
    result: classNumberOfField(-1) === 1
  })

  // 7. Known class numbers
  results.push({
    name: 'known_class_number_neg1',
    result: knownClassNumber(-1) === 1
  })
  results.push({
    name: 'known_class_number_neg5',
    result: knownClassNumber(-5) === 2
  })
  results.push({
    name: 'known_class_number_neg23',
    result: knownClassNumber(-23) === 3
  })

  // 8. Fundamental unit for real quadratic fields
  {
    const unit = fundamentalUnit(2)
    results.push({
      name: 'fundamental_unit_Qsqrt2',
      result: unit !== null && elementNorm(unit.a, unit.b, 2) === -1
    })
  }
  {
    const unit = fundamentalUnit(3)
    results.push({
      name: 'fundamental_unit_Qsqrt3',
      result: unit !== null && Math.abs(elementNorm(unit.a, unit.b, 3)) === 1
    })
  }

  // 9. Units have norm ±1
  results.push({
    name: 'units_norm_1_Qsqrt2',
    result: unitsHaveNormOne(2)
  })
  results.push({
    name: 'units_norm_1_Qsqrt5',
    result: unitsHaveNormOne(5)
  })

  // 10. isNormPrincipal
  results.push({
    name: 'norm_1_is_principal',
    result: isNormPrincipal(1, -1)
  })
  results.push({
    name: 'norm_2_is_principal_Zi',
    result: isNormPrincipal(2, -1)  // 1+i has norm 2
  })

  // 11. Compute class group
  {
    const cg = computeClassGroup(-1)
    results.push({
      name: 'class_group_Qi_trivial',
      result: cg.classNumber === 1
    })
  }

  // 12. Regulator
  {
    const r = regulator(2)
    results.push({
      name: 'regulator_Qsqrt2_positive',
      result: r > 0
    })
  }

  // 13. Primes up to
  results.push({
    name: 'primes_up_to_10',
    result: primesUpTo(10).length === 4
  })

  // 14. Ideals up to bound
  {
    const ideals = idealsUpToBound(3, -1)
    results.push({
      name: 'ideals_up_to_3_Qi',
      result: ideals.length >= 2  // At least norm 1 and norm 2
    })
  }

  // 15. Environment
  {
    const env = createClassGroupEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('ClassGroup') && env.has('IdealClass') &&
        env.has('MinkowskiBound') && env.has('ClassNumber')
    })
  }

  return results
}
