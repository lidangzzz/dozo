/**
 * Tests for Modular Arithmetic (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createModularArithmeticEnv,
  modPow,
  modInverse,
  eulerTotient,
  carmichael,
  chineseRemainder,
  isPrimitiveRoot,
  discreteLog,
  quadraticResidue,
  jacobiSymbol,
  modSqrt,
  runModularArithmeticTheorems
} from '../src/NumberTheory/ModularArithmetic'

describe('Modular Arithmetic', () => {
  it('should create environment', () => {
    const env = createModularArithmeticEnv()
    expect(env.has('ModRing')).toBe(true)
    expect(env.has('ChineseRemainder')).toBe(true)
    expect(env.has('EulerTotient')).toBe(true)
  })

  // --- modPow ---

  it('should compute modular exponentiation', () => {
    expect(modPow(2n, 10n, 1000n)).toBe(24n)   // 1024 mod 1000
    expect(modPow(3n, 4n, 5n)).toBe(1n)         // 81 mod 5
    expect(modPow(2n, 3n, 7n)).toBe(1n)         // 8 mod 7
    expect(modPow(5n, 0n, 13n)).toBe(1n)        // anything^0 = 1
    expect(modPow(0n, 5n, 7n)).toBe(0n)         // 0^n = 0
    expect(modPow(7n, 2n, 1n)).toBe(0n)         // anything mod 1 = 0
  })

  it('should handle large modular exponentiation', () => {
    // 2^100 mod 101: by Fermat's little theorem, 2^100 = 1 (mod 101)
    expect(modPow(2n, 100n, 101n)).toBe(1n)
    // 3^50 mod 101
    expect(modPow(3n, 50n, 101n)).toBe(100n) // since 3 is not a QR mod 101, 3^50 = -1
  })

  // --- modInverse ---

  it('should compute modular inverse', () => {
    // 3^(-1) mod 7 = 5 because 3*5 = 15 = 1 (mod 7)
    expect(modInverse(3n, 7n)).toBe(5n)
    // 7^(-1) mod 11 = 8 because 7*8 = 56 = 1 (mod 11)
    expect(modInverse(7n, 11n)).toBe(8n)
    // 1^(-1) mod 5 = 1
    expect(modInverse(1n, 5n)).toBe(1n)
  })

  it('should return null when inverse does not exist', () => {
    expect(modInverse(2n, 4n)).toBe(null)  // gcd(2,4) = 2
    expect(modInverse(6n, 9n)).toBe(null)  // gcd(6,9) = 3
    expect(modInverse(0n, 5n)).toBe(null)  // gcd(0,5) = 5
  })

  it('should satisfy inverse identity a * a^(-1) = 1 (mod m)', () => {
    for (const m of [7n, 11n, 13n, 17n]) {
      for (let a = 1n; a < m; a++) {
        const inv = modInverse(a, m)
        expect(inv).not.toBeNull()
        expect((a * inv!) % m).toBe(1n)
      }
    }
  })

  // --- eulerTotient ---

  it('should compute Euler totient function', () => {
    expect(eulerTotient(1)).toBe(1)
    expect(eulerTotient(2)).toBe(1)
    expect(eulerTotient(3)).toBe(2)
    expect(eulerTotient(7)).toBe(6)
    expect(eulerTotient(12)).toBe(4)
    expect(eulerTotient(30)).toBe(8)
    expect(eulerTotient(0)).toBe(0)
    expect(eulerTotient(13)).toBe(12) // prime
  })

  // --- carmichael ---

  it('should compute Carmichael function', () => {
    expect(carmichael(1)).toBe(1)
    expect(carmichael(7)).toBe(6)   // prime, same as phi
    expect(carmichael(8)).toBe(2)   // 2^3
    expect(carmichael(12)).toBe(2)  // lcm(2, 2)
    expect(carmichael(15)).toBe(4)  // lcm(2, 4)
    expect(carmichael(24)).toBe(2)  // lcm(2, 2)
  })

  it('should have carmichael(n) divide eulerTotient(n)', () => {
    for (let n = 2; n <= 50; n++) {
      const phi = eulerTotient(n)
      const lambda = carmichael(n)
      expect(phi % lambda).toBe(0)
    }
  })

  // --- chineseRemainder ---

  it('should solve CRT for two congruences', () => {
    // x = 2 (mod 3), x = 3 (mod 5) => x = 8
    const result = chineseRemainder([2n, 3n], [3n, 5n])
    expect(result).toBe(8n)
  })

  it('should solve CRT for three congruences', () => {
    // x = 2 (mod 3), x = 3 (mod 5), x = 2 (mod 7) => x = 23
    const result = chineseRemainder([2n, 3n, 2n], [3n, 5n, 7n])
    expect(result).toBe(23n)
  })

  it('should return null for inconsistent CRT', () => {
    // x = 1 (mod 2) and x = 2 (mod 4) is inconsistent
    const result = chineseRemainder([1n, 2n], [2n, 4n])
    expect(result).toBe(null)
  })

  it('should handle single congruence', () => {
    const result = chineseRemainder([5n], [7n])
    expect(result).toBe(5n)
  })

  it('should handle empty arrays', () => {
    const result = chineseRemainder([], [])
    expect(result).toBe(null)
  })

  // --- isPrimitiveRoot ---

  it('should detect primitive roots', () => {
    expect(isPrimitiveRoot(3n, 7n)).toBe(true)   // 3 is primitive root mod 7
    expect(isPrimitiveRoot(2n, 5n)).toBe(true)    // 2 is primitive root mod 5
    expect(isPrimitiveRoot(2n, 11n)).toBe(true)   // 2 is primitive root mod 11
    expect(isPrimitiveRoot(1n, 7n)).toBe(false)   // 1 is never a primitive root
    expect(isPrimitiveRoot(0n, 7n)).toBe(false)   // 0 is never a primitive root
    expect(isPrimitiveRoot(2n, 7n)).toBe(false)   // 2 is not a primitive root mod 7
  })

  // --- discreteLog ---

  it('should compute discrete logarithm', () => {
    // 3^x = 2 (mod 7) => x = 2
    expect(discreteLog(3n, 2n, 7n)).toBe(2n)
    // 2^x = 3 (mod 5) => x = 3
    expect(discreteLog(2n, 3n, 5n)).toBe(3n)
    // 2^x = 1 (mod 5) => x = 0
    expect(discreteLog(2n, 1n, 5n)).toBe(0n)
  })

  it('should return null for non-existent discrete log', () => {
    // 2^x = 3 (mod 7): 2 generates {1,2,4}, so 3 is not in the group
    expect(discreteLog(2n, 3n, 7n)).toBe(null)
  })

  // --- quadraticResidue ---

  it('should detect quadratic residues', () => {
    expect(quadraticResidue(1n, 7n)).toBe(true)
    expect(quadraticResidue(2n, 7n)).toBe(true)   // 3^2 = 9 = 2 (mod 7)
    expect(quadraticResidue(3n, 7n)).toBe(false)
    expect(quadraticResidue(4n, 7n)).toBe(true)   // 2^2 = 4
    expect(quadraticResidue(0n, 7n)).toBe(true)
  })

  // --- jacobiSymbol ---

  it('should compute Jacobi symbol', () => {
    expect(jacobiSymbol(1n, 7n)).toBe(1)    // (1/n) = 1
    expect(jacobiSymbol(0n, 7n)).toBe(0)    // (0/n) = 0
    expect(jacobiSymbol(2n, 15n)).toBe(1)
    expect(jacobiSymbol(5n, 3n)).toBe(-1)
    expect(jacobiSymbol(1n, 9n)).toBe(1)
  })

  it('should throw for even n', () => {
    expect(() => jacobiSymbol(3n, 4n)).toThrow('n must be odd and positive')
  })

  // --- modSqrt (Tonelli-Shanks) ---

  it('should compute modular square roots', () => {
    // sqrt(2) mod 7: 3^2 = 9 = 2 (mod 7) or 4^2 = 16 = 2 (mod 7)
    const r1 = modSqrt(2n, 7n)
    expect(r1).not.toBeNull()
    expect((r1! * r1!) % 7n).toBe(2n)

    // sqrt(4) mod 13: 2^2 = 4 (mod 13) or 11^2 = 121 = 4 (mod 13)
    const r2 = modSqrt(4n, 13n)
    expect(r2).not.toBeNull()
    expect((r2! * r2!) % 13n).toBe(4n)
  })

  it('should handle modSqrt for p = 3 (mod 4) case', () => {
    // p = 11, sqrt(3): 5^2 = 25 = 3 (mod 11) or 6^2 = 36 = 3 (mod 11)
    const r = modSqrt(3n, 11n)
    expect(r).not.toBeNull()
    expect((r! * r!) % 11n).toBe(3n)
  })

  it('should return null for non-residues', () => {
    // 3 is not a QR mod 7
    expect(modSqrt(3n, 7n)).toBe(null)
    // 2 is not a QR mod 5
    expect(modSqrt(2n, 5n)).toBe(null)
  })

  it('should handle modSqrt for p = 2', () => {
    expect(modSqrt(0n, 2n)).toBe(0n)
    expect(modSqrt(1n, 2n)).toBe(1n)
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runModularArithmeticTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
