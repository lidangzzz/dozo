/**
 * Tests for Commitment Schemes (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCommitmentSchemesEnv,
  hashCommit,
  hashVerify,
  generatePedersenParams,
  pedersenCommit,
  pedersenVerify,
  vectorCommit,
  vectorVerify,
  polyCommit,
  polyVerify,
  verifyBindingProperty,
  verifyHidingProperty,
  HashCommitment,
  PedersenParams,
  PedersenCommitment,
  VectorCommitment,
  PolyCommitment,
  runCommitmentSchemesTheorems
} from '../src/Cryptography/CommitmentSchemes'

describe('CommitmentSchemes', () => {
  describe('Hash Commitment', () => {
    it('should create a hash commitment', () => {
      const commitment = hashCommit(42, 257)
      expect(commitment.commitment).toBeDefined()
      expect(commitment.nonce).toBeDefined()
      expect(commitment.modulus).toBe(257)
    })

    it('should verify correct commitment', () => {
      const commitment = hashCommit(123, 257, 456)
      expect(hashVerify(commitment, 123)).toBe(true)
    })

    it('should reject wrong value', () => {
      const commitment = hashCommit(123, 257, 456)
      expect(hashVerify(commitment, 124)).toBe(false)
    })

    it('should produce deterministic commitments with fixed nonce', () => {
      const c1 = hashCommit(100, 257, 50)
      const c2 = hashCommit(100, 257, 50)
      expect(c1.commitment).toBe(c2.commitment)
    })

    it('should produce different commitments for different values', () => {
      const c1 = hashCommit(1, 257, 42)
      const c2 = hashCommit(2, 257, 42)
      expect(c1.commitment).not.toBe(c2.commitment)
    })
  })

  describe('Pedersen Commitment', () => {
    it('should generate Pedersen parameters', () => {
      const params = generatePedersenParams()
      expect(params.p).toBeDefined()
      expect(params.g).toBeDefined()
      expect(params.h).toBeDefined()
    })

    it('should create a Pedersen commitment', () => {
      const params = generatePedersenParams()
      const commitment = pedersenCommit(params, 5)
      expect(commitment.c).toBeDefined()
      expect(commitment.r).toBeDefined()
    })

    it('should verify correct Pedersen commitment', () => {
      const params = generatePedersenParams()
      const commitment = pedersenCommit(params, 7, 3)
      expect(pedersenVerify(commitment, 7)).toBe(true)
    })

    it('should reject wrong Pedersen commitment', () => {
      const params = generatePedersenParams()
      const commitment = pedersenCommit(params, 7, 3)
      expect(pedersenVerify(commitment, 8)).toBe(false)
    })

    it('should produce different commitments for same message with different randomness', () => {
      const params = generatePedersenParams()
      const c1 = pedersenCommit(params, 5, 1)
      const c2 = pedersenCommit(params, 5, 2)
      expect(c1.c).not.toBe(c2.c)
    })
  })

  describe('Vector Commitment', () => {
    it('should create a vector commitment', () => {
      const values = [1, 2, 3, 4, 5]
      const commitment = vectorCommit(values, 257)
      expect(commitment.root).toBeDefined()
      expect(commitment.size).toBe(5)
    })

    it('should verify correct vector commitment', () => {
      const values = [10, 20, 30]
      const commitment = vectorCommit(values, 257)
      expect(vectorVerify(commitment, values)).toBe(true)
    })

    it('should reject wrong vector commitment', () => {
      const values = [10, 20, 30]
      const commitment = vectorCommit(values, 257)
      expect(vectorVerify(commitment, [10, 20, 31])).toBe(false)
    })

    it('should reject commitment with wrong size', () => {
      const values = [10, 20, 30]
      const commitment = vectorCommit(values, 257)
      expect(vectorVerify(commitment, [10, 20])).toBe(false)
    })

    it('should handle empty vector', () => {
      const commitment = vectorCommit([], 257)
      expect(commitment.root).toBe(0)
      expect(commitment.size).toBe(0)
    })
  })

  describe('Polynomial Commitment', () => {
    it('should create a polynomial commitment', () => {
      const coeffs = [1, 2, 3] // 1 + 2x + 3x^2
      const commitment = polyCommit(coeffs, 257)
      expect(commitment.C).toBeDefined()
      expect(commitment.degree).toBe(2)
    })

    it('should verify correct polynomial commitment', () => {
      const coeffs = [1, 2, 3]
      const commitment = polyCommit(coeffs, 257)
      expect(polyVerify(commitment, coeffs)).toBe(true)
    })

    it('should reject wrong polynomial commitment', () => {
      const coeffs = [1, 2, 3]
      const commitment = polyCommit(coeffs, 257)
      expect(polyVerify(commitment, [1, 2, 4])).toBe(false)
    })

    it('should handle constant polynomial', () => {
      const coeffs = [5]
      const commitment = polyCommit(coeffs, 257)
      expect(commitment.degree).toBe(0)
    })
  })

  describe('Binding Property', () => {
    it('should verify binding property', () => {
      // Use larger modulus to avoid collisions
      const originalValue = 42
      const commitment = hashCommit(originalValue, 65537, 12345)
      expect(verifyBindingProperty(commitment, originalValue, 50)).toBe(true)
    })

    it('should hold for random commitments', () => {
      for (let i = 0; i < 10; i++) {
        // Use larger modulus to avoid collisions
        const commitment = hashCommit(i, 65537)
        expect(verifyBindingProperty(commitment, i, 50)).toBe(true)
      }
    })
  })

  describe('Hiding Property', () => {
    it('should verify hiding property', () => {
      expect(verifyHidingProperty(257, 20)).toBe(true)
    })

    it('should produce diverse commitments', () => {
      const commitments: HashCommitment[] = []
      for (let i = 0; i < 20; i++) {
        commitments.push(hashCommit(i, 257))
      }
      const uniqueCommitments = new Set(commitments.map(c => c.commitment))
      // At least 80% should be unique
      expect(uniqueCommitments.size).toBeGreaterThanOrEqual(16)
    })
  })

  describe('Environment', () => {
    it('should create commitment schemes environment', () => {
      const env = createCommitmentSchemesEnv()
      expect(env.has('CommitmentScheme')).toBe(true)
      expect(env.has('BindingProperty')).toBe(true)
      expect(env.has('HidingProperty')).toBe(true)
    })
  })

  describe('Theorem Tests', () => {
    it('should pass all commitment schemes theorem tests', () => {
      const results = runCommitmentSchemesTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name}`).toBe(true)
      }
    })
  })

  describe('Integration Tests', () => {
    it('should support commitment reveal workflow', () => {
      // Commit phase - use larger modulus to avoid collisions
      const secretValue = 12345
      const commitment = hashCommit(secretValue, 65537, 999)

      // Later, reveal phase
      const isVerified = hashVerify(commitment, secretValue)
      expect(isVerified).toBe(true)

      // Wrong reveal should fail
      const wrongReveal = hashVerify(commitment, 12344)
      expect(wrongReveal).toBe(false)
    })

    it('should support multiple commitment types', () => {
      // Hash commitment
      const hashC = hashCommit(42, 257)
      expect(hashVerify(hashC, 42)).toBe(true)

      // Pedersen commitment
      const params = generatePedersenParams()
      const pedersenC = pedersenCommit(params, 10, 5)
      expect(pedersenVerify(pedersenC, 10)).toBe(true)

      // Vector commitment
      const vectorC = vectorCommit([1, 2, 3], 257)
      expect(vectorVerify(vectorC, [1, 2, 3])).toBe(true)

      // Polynomial commitment
      const polyC = polyCommit([1, 2, 3], 257)
      expect(polyVerify(polyC, [1, 2, 3])).toBe(true)
    })
  })
})
