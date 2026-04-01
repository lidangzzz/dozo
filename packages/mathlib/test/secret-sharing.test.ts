/**
 * Tests for Secret Sharing Schemes (Cryptography)
 */

import { describe, it, expect } from 'vitest'
import {
  createSecretSharingEnv,
  shamirSplit,
  shamirReconstruct,
  additiveSplit,
  additiveReconstruct,
  makePolynomial,
  evaluatePolynomial,
  lagrangeInterpolation,
  runSecretSharingTheorems,
} from '../src/Cryptography/SecretSharing.js'

describe('SecretSharing', () => {
  it('should create environment', () => {
    const env = createSecretSharingEnv()
    expect(env.has('SecretSharing')).toBe(true)
    expect(env.has('ShamirShare')).toBe(true)
    expect(env.has('AdditiveShare')).toBe(true)
  })

  // ==========================================================================
  // Polynomial Operations
  // ==========================================================================

  describe('makePolynomial', () => {
    it('should create polynomial with correct constant term', () => {
      const poly = makePolynomial(42, 3, 257)
      expect(poly[0]).toBe(42)
    })

    it('should create polynomial of correct degree', () => {
      const poly = makePolynomial(42, 4, 257)
      expect(poly.length).toBe(4) // threshold=4 => degree 3 => 4 coefficients
    })

    it('should handle threshold=1 (constant polynomial)', () => {
      const poly = makePolynomial(42, 1, 257)
      expect(poly.length).toBe(1)
      expect(poly[0]).toBe(42)
    })

    it('should use custom coefficients when provided', () => {
      const poly = makePolynomial(42, 3, 257, [10, 20])
      expect(poly[0]).toBe(42)
      expect(poly[1]).toBe(10)
      expect(poly[2]).toBe(20)
    })

    it('should handle negative secret correctly', () => {
      const poly = makePolynomial(-5, 2, 257)
      expect(poly[0]).toBe((-5 % 257 + 257) % 257) // 252
    })

    it('should reduce coefficients modulo prime', () => {
      const poly = makePolynomial(300, 2, 257) // 300 mod 257 = 43
      expect(poly[0]).toBe(300 % 257)
    })
  })

  describe('evaluatePolynomial', () => {
    it('should evaluate constant polynomial', () => {
      const poly = [42]
      expect(evaluatePolynomial(poly, 0, 257)).toBe(42)
      expect(evaluatePolynomial(poly, 1, 257)).toBe(42)
      expect(evaluatePolynomial(poly, 100, 257)).toBe(42)
    })

    it('should evaluate linear polynomial', () => {
      // f(x) = 3 + 2x
      const poly = [3, 2]
      expect(evaluatePolynomial(poly, 0, 257)).toBe(3)
      expect(evaluatePolynomial(poly, 1, 257)).toBe(5)
      expect(evaluatePolynomial(poly, 2, 257)).toBe(7)
    })

    it('should evaluate quadratic polynomial', () => {
      // f(x) = 1 + x + x^2 over Z_7
      const poly = [1, 1, 1]
      expect(evaluatePolynomial(poly, 0, 7)).toBe(1)     // 1
      expect(evaluatePolynomial(poly, 1, 7)).toBe(3)     // 1+1+1=3
      expect(evaluatePolynomial(poly, 2, 7)).toBe(7 % 7) // 1+2+4=7=0 mod 7
      expect(evaluatePolynomial(poly, 3, 7)).toBe(13 % 7) // 1+3+9=13=6 mod 7
    })

    it('should handle modular reduction', () => {
      // f(x) = 5 + 100x over Z_7
      // f(3) = 5 + 300 = 305 mod 7 = 305 - 43*7 = 305 - 301 = 4
      const poly = [5, 100]
      expect(evaluatePolynomial(poly, 3, 7)).toBe(305 % 7)
    })

    it('should return 0 for empty polynomial', () => {
      expect(evaluatePolynomial([], 5, 257)).toBe(0)
    })
  })

  describe('lagrangeInterpolation', () => {
    it('should recover constant from single point', () => {
      const result = lagrangeInterpolation([1], [42], 257)
      expect(result).toBe(42)
    })

    it('should recover constant from two points of linear polynomial', () => {
      // f(x) = 42 + 10x over Z_257
      // f(1) = 52, f(2) = 62
      const result = lagrangeInterpolation([1, 2], [52, 62], 257)
      expect(result).toBe(42)
    })

    it('should recover constant from three points of quadratic', () => {
      // f(x) = 42 + 10x + 20x^2 over Z_257
      const f = (x: number) => (42 + 10 * x + 20 * x * x) % 257
      const result = lagrangeInterpolation(
        [1, 2, 3],
        [f(1), f(2), f(3)],
        257
      )
      expect(result).toBe(42)
    })

    it('should work regardless of which points are used', () => {
      // f(x) = 42 + 10x + 20x^2 over Z_257
      const f = (x: number) => ((42 + 10 * x + 20 * x * x) % 257 + 257) % 257
      const r1 = lagrangeInterpolation([1, 2, 3], [f(1), f(2), f(3)], 257)
      const r2 = lagrangeInterpolation([2, 4, 5], [f(2), f(4), f(5)], 257)
      const r3 = lagrangeInterpolation([1, 3, 5], [f(1), f(3), f(5)], 257)
      expect(r1).toBe(42)
      expect(r2).toBe(42)
      expect(r3).toBe(42)
    })

    it('should throw on mismatched array lengths', () => {
      expect(() => lagrangeInterpolation([1, 2], [42], 257)).toThrow()
    })

    it('should return 0 for empty arrays', () => {
      expect(lagrangeInterpolation([], [], 257)).toBe(0)
    })
  })

  // ==========================================================================
  // Shamir's Secret Sharing
  // ==========================================================================

  describe("Shamir's Secret Sharing", () => {
    const prime = 257

    it('should split secret into n shares', () => {
      const shares = shamirSplit(42, 5, 3, prime)
      expect(shares.length).toBe(5)
      // All x values should be 1, 2, 3, 4, 5
      expect(shares.map(s => s.x)).toEqual([1, 2, 3, 4, 5])
    })

    it('should reconstruct with threshold shares', () => {
      const secret = 42
      const shares = shamirSplit(secret, 5, 3, prime)
      const reconstructed = shamirReconstruct(shares.slice(0, 3), prime)
      expect(reconstructed).toBe(secret)
    })

    it('should reconstruct with any threshold-sized subset', () => {
      const secret = 99
      const shares = shamirSplit(secret, 5, 3, prime)
      // Try various subsets
      expect(shamirReconstruct([shares[0], shares[1], shares[2]], prime)).toBe(secret)
      expect(shamirReconstruct([shares[1], shares[3], shares[4]], prime)).toBe(secret)
      expect(shamirReconstruct([shares[0], shares[2], shares[4]], prime)).toBe(secret)
      expect(shamirReconstruct([shares[2], shares[3], shares[4]], prime)).toBe(secret)
    })

    it('should reconstruct with all shares', () => {
      const secret = 123
      const shares = shamirSplit(secret, 4, 2, prime)
      const reconstructed = shamirReconstruct(shares, prime)
      expect(reconstructed).toBe(secret)
    })

    it('should work with threshold=1', () => {
      const secret = 55
      const shares = shamirSplit(secret, 3, 1, prime)
      // With threshold 1, every share should be the secret
      expect(shares[0].y).toBe(secret)
      expect(shares[1].y).toBe(secret)
      expect(shares[2].y).toBe(secret)
      // Any single share reconstructs
      expect(shamirReconstruct([shares[0]], prime)).toBe(secret)
    })

    it('should work with threshold=n', () => {
      const secret = 77
      const shares = shamirSplit(secret, 3, 3, prime)
      const reconstructed = shamirReconstruct(shares, prime)
      expect(reconstructed).toBe(secret)
    })

    it('should work with different primes', () => {
      const p2 = 101
      const secret = 42
      const shares = shamirSplit(secret, 5, 3, p2)
      const reconstructed = shamirReconstruct(shares.slice(0, 3), p2)
      expect(reconstructed).toBe(secret)
    })

    it('should produce deterministic shares with custom coefficients', () => {
      const coeffs = [10, 20]
      const shares1 = shamirSplit(42, 4, 3, prime, coeffs)
      const shares2 = shamirSplit(42, 4, 3, prime, coeffs)
      shares1.forEach((s, i) => {
        expect(s.x).toBe(shares2[i].x)
        expect(s.y).toBe(shares2[i].y)
      })
    })

    it('should throw when threshold > n', () => {
      expect(() => shamirSplit(42, 3, 5, prime)).toThrow('Threshold cannot exceed number of shares')
    })

    it('should throw when prime <= secret', () => {
      expect(() => shamirSplit(300, 3, 2, 257)).toThrow('Prime must be greater than secret')
    })

    it('should throw when prime <= n', () => {
      expect(() => shamirSplit(42, 300, 2, 257)).toThrow('Prime must be greater than number of shares')
    })

    it('should throw when prime is not prime', () => {
      expect(() => shamirSplit(42, 5, 3, 100)).toThrow('Modulus must be prime')
    })

    it('should throw when reconstructing with empty shares', () => {
      expect(() => shamirReconstruct([], prime)).toThrow()
    })

    it('should handle secret = 0', () => {
      const shares = shamirSplit(0, 5, 3, prime)
      const reconstructed = shamirReconstruct(shares.slice(0, 3), prime)
      expect(reconstructed).toBe(0)
    })

    it('should handle large secrets near prime', () => {
      const secret = prime - 1 // 256
      const shares = shamirSplit(secret, 5, 3, prime)
      const reconstructed = shamirReconstruct(shares.slice(0, 3), prime)
      expect(reconstructed).toBe(secret)
    })
  })

  // ==========================================================================
  // Additive Secret Sharing
  // ==========================================================================

  describe('Additive Secret Sharing', () => {
    const prime = 257

    it('should split and reconstruct with n shares', () => {
      const secret = 42
      const shares = additiveSplit(secret, 5, prime)
      const reconstructed = additiveReconstruct(shares, prime)
      expect(reconstructed).toBe(secret)
    })

    it('should split into correct number of shares', () => {
      for (const n of [2, 3, 5, 10]) {
        const shares = additiveSplit(42, n, prime)
        expect(shares.length).toBe(n)
      }
    })

    it('should reconstruct for various share counts', () => {
      const secret = 200
      for (const n of [2, 3, 5, 10]) {
        const shares = additiveSplit(secret, n, prime)
        const reconstructed = additiveReconstruct(shares, prime)
        expect(reconstructed).toBe(secret)
      }
    })

    it('should work with 2 shares', () => {
      const secret = 100
      const shares = additiveSplit(secret, 2, prime)
      expect(shares.length).toBe(2)
      expect(additiveReconstruct(shares, prime)).toBe(secret)
    })

    it('should be deterministic', () => {
      const shares1 = additiveSplit(42, 3, prime)
      const shares2 = additiveSplit(42, 3, prime)
      shares1.forEach((s, i) => {
        expect(s.index).toBe(shares2[i].index)
        expect(s.value).toBe(shares2[i].value)
      })
    })

    it('should throw for 0 shares', () => {
      expect(() => additiveSplit(42, 0, prime)).toThrow()
    })

    it('should throw for empty reconstruct', () => {
      expect(() => additiveReconstruct([], prime)).toThrow()
    })

    it('should handle secret = 0', () => {
      const shares = additiveSplit(0, 3, prime)
      const reconstructed = additiveReconstruct(shares, prime)
      expect(reconstructed).toBe(0)
    })

    it('should handle large secret near prime', () => {
      const secret = prime - 1
      const shares = additiveSplit(secret, 3, prime)
      const reconstructed = additiveReconstruct(shares, prime)
      expect(reconstructed).toBe(secret)
    })

    it('should handle secret = prime (wraps to 0)', () => {
      const shares = additiveSplit(prime, 3, prime)
      const reconstructed = additiveReconstruct(shares, prime)
      expect(reconstructed).toBe(0)
    })
  })

  // ==========================================================================
  // Theorems
  // ==========================================================================

  it('should pass all secret sharing theorem tests', () => {
    const results = runSecretSharingTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
