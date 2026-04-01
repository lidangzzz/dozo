/**
 * Legendre Symbol and Quadratic Reciprocity
 * Inspired by mathlib4's NumberTheory.LegendreSymbol
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createLegendreEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LegendreSymbol', eSort(lvlSucc(lvlZero)))
  env.axiom('QuadraticResidue', eSort(lvlSucc(lvlZero)))
  return env
}

// GCD helper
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

// Check if a is a quadratic residue modulo p
export function isQuadraticResidue(a: number, p: number): boolean {
  if (p === 2) return true
  if (gcd(a, p) !== 1) return false // a must be coprime to p
  // Check if x^2 ≡ a (mod p) has a solution
  for (let x = 1; x < p; x++) {
    if ((x * x) % p === a % p) return true
  }
  return false
}

// Legendre symbol (a/p)
export function legendreSymbol(a: number, p: number): number {
  if (a % p === 0) return 0
  return isQuadraticResidue(a, p) ? 1 : -1
}

// Compute a^((p-1)/2) mod p (should equal Legendre symbol by Euler's criterion)
export function eulerCriterion(a: number, p: number): number {
  if (a % p === 0) return 0
  const exp = (p - 1) / 2
  let result = 1
  let base = ((a % p) + p) % p
  for (let i = 0; i < exp; i++) {
    result = (result * base) % p
  }
  return result === 1 ? 1 : -1
}

// Jacobi symbol (a/n) for odd n
export function jacobiSymbol(a: number, n: number): number {
  if (n <= 0 || n % 2 === 0) {
    throw new Error('n must be odd and positive')
  }

  a = ((a % n) + n) % n
  let result = 1

  while (a !== 0) {
    // Remove factors of 2
    while (a % 2 === 0) {
      a = a / 2
      if (n % 8 === 3 || n % 8 === 5) {
        result = -result
      }
    }

    // Swap a and n
    [a, n] = [n, a]

    // Apply quadratic reciprocity
    if (a % 4 === 3 && n % 4 === 3) {
      result = -result
    }

    a = a % n
  }

  return n === 1 ? result : 0
}

// Quadratic reciprocity law
export function quadraticReciprocity(p: number, q: number): boolean {
  if (!isPrime(p) || !isPrime(q) || p === q || p === 2 || q === 2) return true

  // (p/q) * (q/p) = (-1)^((p-1)(q-1)/4)
  const legendrePQ = legendreSymbol(p, q)
  const legendreQP = legendreSymbol(q, p)
  const expected = ((p - 1) * (q - 1) / 4) % 2 === 0 ? 1 : -1

  return legendrePQ * legendreQP === expected
}

// Helper: primality test
function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i * i <= n; i += 2) {
    if (n % i === 0) return false
  }
  return true
}

// Wilson's theorem: (p-1)! ≡ -1 (mod p) iff p is prime
export function wilsonTheorem(p: number): boolean {
  if (!isPrime(p)) return false
  let factorial = 1
  for (let i = 2; i < p; i++) {
    factorial = (factorial * i) % p
  }
  return factorial === p - 1
}

// Fermat's little theorem: a^(p-1) ≡ 1 (mod p) for a not divisible by p
export function fermatLittleTheorem(a: number, p: number): boolean {
  if (!isPrime(p)) return false
  if (a % p === 0) return true // 0 ≡ 0 (mod p)
  let result = 1
  for (let i = 0; i < p - 1; i++) {
    result = (result * (a % p)) % p
  }
  return result === 1
}

// Theorems
export function runLegendreTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Legendre symbol properties
  results.push({ name: 'legendre_1', result: legendreSymbol(1, 7) === 1 })
  results.push({ name: 'legendre_2', result: legendreSymbol(2, 7) === 1 }) // 2 is QR mod 7
  results.push({ name: 'legendre_3', result: legendreSymbol(3, 7) === -1 }) // 3 is not QR mod 7

  results.push({ name: 'legendre_5', result: legendreSymbol(5, 11) === 1 }) // 5 is QR mod 11

  // Euler's criterion
  results.push({ name: 'euler_criterion_2', result: eulerCriterion(2, 7) === legendreSymbol(2, 7) })
  results.push({ name: 'euler_criterion_3', result: eulerCriterion(3, 7) === legendreSymbol(3, 7) })

  // Quadratic reciprocity
  results.push({ name: 'quad_recip_5_7', result: quadraticReciprocity(5, 7) })
  results.push({ name: 'quad_recip_3_11', result: quadraticReciprocity(3, 11) })
  results.push({ name: 'quad_recip_7_11', result: quadraticReciprocity(7, 11) })

  // Wilson's theorem
  results.push({ name: 'wilson_5', result: wilsonTheorem(5) })
  results.push({ name: 'wilson_7', result: wilsonTheorem(7) })
  results.push({ name: 'wilson_11', result: wilsonTheorem(11) })

  // Fermat's little theorem
  results.push({ name: 'fermat_2_5', result: fermatLittleTheorem(2, 5) })
  results.push({ name: 'fermat_3_7', result: fermatLittleTheorem(3, 7) })
  results.push({ name: 'fermat_2_11', result: fermatLittleTheorem(2, 11) })

  // Jacobi symbol
  results.push({ name: 'jacobi_2_15', result: jacobiSymbol(2, 15) === 1 })
  results.push({ name: 'jacobi_3_5', result: jacobiSymbol(3, 5) === -1 })
  results.push({ name: 'jacobi_5_9', result: jacobiSymbol(5, 9) === 1 })

  return results
}
