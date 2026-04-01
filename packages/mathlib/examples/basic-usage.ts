/**
 * Basic Usage Examples for @dozo/mathlib
 *
 * This file demonstrates the fundamental operations available in the library.
 */

import {
  // Number Theory
  gcd,
  lcm
  isPrime
  factorize
  modularInverse

  // Combinatorics
  choose
  factorial
  permutations
  combinations

  // Algebra
  createCyclicGroup
  isAbelian
  groupOrder

  // Analysis
  integral
  derivative

  // Linear Algebra
  Matrix
  matrixMultiply
  transpose
  dot
} from '@dozo/mathlib'

import {
  runNumberTheoryTheorems,
  runCombinatoricsTheorems
} from '@dozo/mathlib'

import { createNumberTheoryEnv } from '@dozo/mathlib'

// ============================================
// Number Theory Examples
// ============================================

console.log('=== Number Theory Examples ===\n')

// Greatest Common Divisor
console.log('gcd(48, 18) =', gcd(48, 18)) // 6
console.log('gcd(100, 35) =', gcd(100, 35)) // 5
console.log('gcd(17, 13) =', gcd(17, 13)) // 1

console.log('')

// Least Common Multiple
console.log('lcm(12, 18) =', lcm(12, 18)) // 36
console.log('lcm(4, 6) =', lcm(4, 6)) // 12
console.log('')

// Prime Testing
console.log('isPrime(17) =', isPrime(17)) // true
console.log('isPrime(18) =', isPrime(18)) // false
console.log('isPrime(97) =', isPrime(97)) // true
console.log('')

// Prime Factorization
console.log('factorize(60) =', factorize(60)) // [2, 2, 3, 5]
console.log('factorize(100) =', factorize(100)) // [2, 2, 5, 5]
console.log('')

// Modular Arithmetic
console.log('modularInverse(3, 7) =', modularInverse(3, 7)) // 5 (since 3*5 = 15 ≡ 1 mod 7)
console.log('modularInverse(2, 5) =', modularInverse(2, 5)) // 3 (since 2*3 = 6 ≡ 1 mod 5)
console.log('')

// ============================================
// Combinatorics Examples
// ============================================
console.log('=== Combinatorics Examples ===\n')

// Binomial Coefficient
console.log('choose(10, 3) =', choose(10, 3)) // 120
console.log('choose(5, 2) =', choose(5, 2)) // 10
console.log('choose(10, 0) =', choose(10, 0)) // 1
console.log('')

// Factorial
console.log('factorial(5) =', factorial(5)) // 120
console.log('factorial(10) =', factorial(10)) // 3628800
console.log('factorial(0) =', factorial(0)) // 1
console.log('')

// Permutations (P(n,k))
console.log('permutations(5, 3) =', permutations(5, 3)) // 60
console.log('permutations(4, 2) =', permutations(4, 2)) // 12
console.log('')

// Combinations (multiset)
console.log('combinations(5, 3) =', combinations(5, 3)) // 35
console.log('combinations(4, 2) =', combinations(4, 2)) // 10
console.log('')

// ============================================
// Algebra Examples
// ============================================
console.log('=== Algebra Examples ===\n')

// Cyclic Group
const Z5 = createCyclicGroup(5)
console.log('Z5 order:', groupOrder(Z5)) // 5
console.log('Z5 abelian:', isAbelian(Z5)) // true
console.log('')

// ============================================
// Analysis Examples
// ============================================
console.log('=== Analysis Examples ===\n')

// Basic Integration
const quadratic = (x: number) => x * x
console.log('integral(quadratic, 0, 2) =', integral(quadratic, 0, 2)) // 2.67

console.log('')

// Basic Differentiation
const cubic = (x: number) => x * x * x
const dCubic = derivative(cubic, 22 2)
console.log('derivative(cubic, 2) =', dCubic(2)) // 12
console.log('')

// ============================================
// Linear Algebra Examples
// ============================================
console.log('=== Linear Algebra Examples ===\n')

// Matrix Operations
const A: Matrix = [[1, 2], [3, 4]]
const B: Matrix = [[5, 6], [7, 8]]

console.log('Matrix A:', A)
console.log('Matrix B:', B)
console.log('A * B =', matrixMultiply(A, B))
console.log('A^T =', transpose(A))
console.log('dot([1,2,3], [4,5,6]) =', dot([1, 2, 3], [4, 5, 6])) // 32
console.log('')

// ============================================
// Theorem Verification
// ============================================
console.log('=== Theorem Verification ===\n')

const ntResults = runNumberTheoryTheorems()
console.log('Number Theory Theorems:')
for (const { name, result } of ntResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

const combResults = runCombinatoricsTheorems()
console.log('Combinatorics Theorems:')
for (const { name, result } of combResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}

 console.log('')

// ============================================
// Environment Check
// ============================================
console.log('=== Environment Check ===\n')
const env = createNumberTheoryEnv()
console.log('Has NumberTheory axiom:', env.has('NumberTheory')) // true
console.log('Has Divisibility axiom:', env.has('Divisibility')) // true
