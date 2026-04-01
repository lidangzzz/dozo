/**
 * Tests for Post-Quantum Cryptography
 */

import { describe, it, expect } from 'vitest'
import {
  createPostQuantumCryptoEnv,
  latticeKeyGen,
  latticeEncrypt,
  latticeDecrypt,
  isLattice,
  hashBasedSign,
} from '../src/Cryptography/PostQuantumCrypto'

describe('Post-Quantum Cryptography', () => {
  it('should create environment', () => {
    const env = createPostQuantumCryptoEnv()
    expect(env.has('Lattice')).toBe(true)
    expect(env.has('LWE')).toBe(true)
    expect(env.has('HashBasedSignature')).toBe(true)
    expect(env.has('CodeBasedCrypto')).toBe(true)
  })

  it('should generate LWE key pair with correct dimensions', () => {
    const kp = latticeKeyGen(4, 97)
    expect(kp.publicKey.A.length).toBe(4)
    expect(kp.publicKey.A[0].length).toBe(4)
    expect(kp.secretKey.length).toBe(4)
    expect(kp.publicKey.b.length).toBe(4)
  })

  it('should generate LWE key pair for different dimensions', () => {
    const kp = latticeKeyGen(3, 53)
    expect(kp.publicKey.A.length).toBe(3)
    expect(kp.secretKey.length).toBe(3)
  })

  it('should encrypt and decrypt with LWE (roundtrip)', () => {
    const kp = latticeKeyGen(4, 97)
    const msg = [1, 0, 1, 0]
    const ct = latticeEncrypt(msg, kp.publicKey.A, kp.publicKey.b, 97)
    const pt = latticeDecrypt(ct, kp.secretKey, 97)
    expect(pt).toEqual(msg)
  })

  it('should encrypt and decrypt all-zeros message', () => {
    const kp = latticeKeyGen(4, 97)
    const msg = [0, 0, 0, 0]
    const ct = latticeEncrypt(msg, kp.publicKey.A, kp.publicKey.b, 97)
    const pt = latticeDecrypt(ct, kp.secretKey, 97)
    expect(pt).toEqual(msg)
  })

  it('should check lattice membership for integer lattice', () => {
    const basis = [[1, 0], [0, 1]]
    expect(isLattice([[3, 5], [0, 0], [-2, 7]], basis)).toBe(true)
  })

  it('should reject non-lattice points', () => {
    const basis = [[1, 0], [0, 1]]
    expect(isLattice([[0.5, 1]], basis)).toBe(false)
  })

  it('should check lattice membership for non-standard basis', () => {
    // Lattice with basis [2, 1], [1, 3]
    const basis = [[2, 1], [1, 3]]
    // Point 3*[2,1] + 2*[1,3] = [8, 9]
    expect(isLattice([[8, 9]], basis)).toBe(true)
    // Non-lattice point
    expect(isLattice([[1, 0]], basis)).toBe(false)
  })

  it('should produce hash-based signature of correct length', () => {
    const simpleHash = (x: number) => ((x * 31 + 17) % 256 + 256) % 256
    const privKey = Array.from({ length: 16 }, (_, i) => (i + 1) * 10)
    const sig = hashBasedSign([1, 0, 1, 1], privKey, simpleHash)
    expect(sig.length).toBe(8)
  })

  it('should produce deterministic hash-based signatures', () => {
    const simpleHash = (x: number) => ((x * 31 + 17) % 256 + 256) % 256
    const privKey = Array.from({ length: 16 }, (_, i) => (i + 1) * 10)
    const sig1 = hashBasedSign([1, 0, 1, 1], privKey, simpleHash)
    const sig2 = hashBasedSign([1, 0, 1, 1], privKey, simpleHash)
    expect(sig1).toEqual(sig2)
  })

  it('should produce different signatures for different messages', () => {
    const simpleHash = (x: number) => ((x * 31 + 17) % 256 + 256) % 256
    const privKey = Array.from({ length: 16 }, (_, i) => (i + 1) * 10)
    const sig1 = hashBasedSign([1, 0, 1, 1], privKey, simpleHash)
    const sig2 = hashBasedSign([0, 1, 0, 1], privKey, simpleHash)
    expect(sig1).not.toEqual(sig2)
  })
})
