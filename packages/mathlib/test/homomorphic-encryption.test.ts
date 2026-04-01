/**
 * Tests for Homomorphic Encryption (Cryptography)
 */

import { describe, it, expect } from 'vitest'
import {
  createHomomorphicEncryptionEnv,
  paillierKeygen,
  paillierEncrypt,
  paillierDecrypt,
  paillierAdd,
  paillierScalarMul,
  rsaKeygen,
  rsaEncrypt,
  rsaDecrypt,
  rsaMultiply,
  lweKeygen,
  lweEncryptBit,
  lweDecryptBit,
  lweNoiseBudget,
  noiseNorm,
  noiseWithinThreshold,
  runHomomorphicEncryptionTheorems
} from '../src/Cryptography/HomomorphicEncryption'

describe('Homomorphic Encryption', () => {
  it('should create environment', () => {
    const env = createHomomorphicEncryptionEnv()
    expect(env.has('Ciphertext')).toBe(true)
    expect(env.has('PublicKey')).toBe(true)
    expect(env.has('NoiseBudget')).toBe(true)
  })

  // --- Paillier ---
  describe('Paillier Cryptosystem', () => {
    it('should generate key pair', () => {
      const { public: pub, private: priv } = paillierKeygen(61n, 53n)
      expect(pub.n).toBe(61n * 53n)
      expect(pub.g).toBe(pub.n + 1n)
      expect(priv.lambda).toBeGreaterThan(0n)
    })

    it('should encrypt and decrypt', () => {
      const { public: pub, private: priv } = paillierKeygen(61n, 53n)
      const m = 42n
      const c = paillierEncrypt(m, pub, 7n)
      const decrypted = paillierDecrypt(c, priv)
      expect(decrypted).toBe(m)
    })

    it('should support additive homomorphism', () => {
      const { public: pub, private: priv } = paillierKeygen(61n, 53n)
      const m1 = 10n
      const m2 = 20n
      const c1 = paillierEncrypt(m1, pub, 7n)
      const c2 = paillierEncrypt(m2, pub, 11n)
      const cSum = paillierAdd(c1, c2, pub)
      const decrypted = paillierDecrypt(cSum, priv)
      expect(decrypted).toBe((m1 + m2) % pub.n)
    })

    it('should support scalar multiplication', () => {
      const { public: pub, private: priv } = paillierKeygen(61n, 53n)
      const m = 5n
      const k = 7n
      const c = paillierEncrypt(m, pub, 13n)
      const cScaled = paillierScalarMul(c, k, pub)
      const decrypted = paillierDecrypt(cScaled, priv)
      expect(decrypted).toBe((k * m) % pub.n)
    })

    it('should encrypt zero', () => {
      const { public: pub, private: priv } = paillierKeygen(61n, 53n)
      const c = paillierEncrypt(0n, pub, 3n)
      expect(paillierDecrypt(c, priv)).toBe(0n)
    })
  })

  // --- RSA ---
  describe('RSA Multiplicative Homomorphism', () => {
    it('should encrypt and decrypt', () => {
      const { public: pub, private: priv } = rsaKeygen(61n, 53n)
      const m = 42n
      const c = rsaEncrypt(m, pub)
      expect(rsaDecrypt(c, priv)).toBe(m)
    })

    it('should support multiplicative homomorphism', () => {
      const { public: pub, private: priv } = rsaKeygen(61n, 53n)
      const m1 = 7n
      const m2 = 11n
      const c1 = rsaEncrypt(m1, pub)
      const c2 = rsaEncrypt(m2, pub)
      const cProd = rsaMultiply(c1, c2, pub.n)
      const decrypted = rsaDecrypt(cProd, priv)
      expect(decrypted).toBe((m1 * m2) % pub.n)
    })
  })

  // --- LWE ---
  describe('Lattice-Based Encryption (LWE)', () => {
    it('should generate LWE key pair', () => {
      const params = { n: 4, q: 97, noiseBound: 2 }
      const { public: pub, private: priv } = lweKeygen(params, 42)
      expect(priv.s.length).toBe(4)
      expect(pub.A.length).toBe(8)
      expect(pub.b.length).toBe(8)
    })

    it('should encrypt and decrypt bit 0', () => {
      const params = { n: 4, q: 97, noiseBound: 2 }
      const { public: pub, private: priv } = lweKeygen(params, 42)
      const cipher = lweEncryptBit(0, pub, 123)
      expect(lweDecryptBit(cipher, priv)).toBe(0)
    })

    it('should encrypt and decrypt bit 1', () => {
      const params = { n: 4, q: 97, noiseBound: 2 }
      const { public: pub, private: priv } = lweKeygen(params, 42)
      const cipher = lweEncryptBit(1, pub, 456)
      expect(lweDecryptBit(cipher, priv)).toBe(1)
    })
  })

  // --- Noise Analysis ---
  describe('Noise Growth Analysis', () => {
    it('should compute noise budget', () => {
      const params = { n: 4, q: 97, noiseBound: 2 }
      const budget = lweNoiseBudget(params)
      expect(budget).toBeGreaterThan(0)
    })

    it('should compute noise norm', () => {
      expect(noiseNorm([1, -2, 3])).toBe(6)
      expect(noiseNorm([0, 0, 0])).toBe(0)
    })

    it('should check noise threshold', () => {
      expect(noiseWithinThreshold([1, -1, 2], 97)).toBe(true)
      expect(noiseWithinThreshold([50], 97)).toBe(false) // 50 > 97/4 = 24.25
    })
  })

  it('should pass all homomorphic encryption theorem tests', () => {
    const results = runHomomorphicEncryptionTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
