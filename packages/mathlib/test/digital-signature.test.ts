/**
 * Tests for Digital Signature Schemes (Cryptography)
 */

import { describe, it, expect } from 'vitest'
import {
  createDigitalSignatureEnv,
  generateRSAKeyPair,
  rsaSign,
  rsaVerify,
  elGamalSign,
  elGamalVerify,
  schnorrSign,
  schnorrVerify,
  hashMessage,
  runDigitalSignatureTheorems,
} from '../src/Cryptography/DigitalSignature.js'

describe('DigitalSignature', () => {
  it('should create environment', () => {
    const env = createDigitalSignatureEnv()
    expect(env.has('DigitalSignature')).toBe(true)
    expect(env.has('RSASignature')).toBe(true)
    expect(env.has('ElGamalSignature')).toBe(true)
    expect(env.has('SchnorrSignature')).toBe(true)
  })

  // ==========================================================================
  // hashMessage
  // ==========================================================================

  describe('hashMessage', () => {
    it('should be deterministic', () => {
      expect(hashMessage(42)).toBe(hashMessage(42))
      expect(hashMessage(0)).toBe(hashMessage(0))
    })

    it('should produce different hashes for different messages', () => {
      expect(hashMessage(1)).not.toBe(hashMessage(2))
      expect(hashMessage(0)).not.toBe(hashMessage(1))
    })

    it('should produce non-negative results', () => {
      expect(hashMessage(0)).toBeGreaterThanOrEqual(0)
      expect(hashMessage(123456789)).toBeGreaterThanOrEqual(0)
      expect(hashMessage(-1)).toBeGreaterThanOrEqual(0)
    })
  })

  // ==========================================================================
  // RSA Signatures
  // ==========================================================================

  describe('RSA signatures', () => {
    it('should generate valid key pair', () => {
      const keys = generateRSAKeyPair(61, 53)
      const n = 61 * 53
      expect(keys.publicKey.n).toBe(n)
      expect(keys.privateKey.n).toBe(n)
      // e * d ≡ 1 (mod phi(n))
      const phi = (61 - 1) * (53 - 1)
      expect((keys.publicKey.e * keys.privateKey.d) % phi).toBe(1)
    })

    it('should sign and verify a message', () => {
      const keys = generateRSAKeyPair(61, 53)
      const message = 42
      const sig = rsaSign(message, keys.privateKey)
      expect(rsaVerify(message, sig, keys.publicKey)).toBe(true)
    })

    it('should reject a tampered message', () => {
      const keys = generateRSAKeyPair(61, 53)
      const sig = rsaSign(42, keys.privateKey)
      expect(rsaVerify(99, sig, keys.publicKey)).toBe(false)
    })

    it('should reject a tampered signature', () => {
      const keys = generateRSAKeyPair(61, 53)
      const sig = rsaSign(42, keys.privateKey)
      expect(rsaVerify(42, { s: sig.s + 1 }, keys.publicKey)).toBe(false)
    })

    it('should work with different primes', () => {
      const keys = generateRSAKeyPair(11, 13)
      const message = 7
      const sig = rsaSign(message, keys.privateKey)
      expect(rsaVerify(message, sig, keys.publicKey)).toBe(true)
    })

    it('should produce different signatures for different messages', () => {
      const keys = generateRSAKeyPair(61, 53)
      const sig1 = rsaSign(42, keys.privateKey)
      const sig2 = rsaSign(99, keys.privateKey)
      expect(sig1.s).not.toBe(sig2.s)
    })

    it('should handle message = 0', () => {
      const keys = generateRSAKeyPair(61, 53)
      const sig = rsaSign(0, keys.privateKey)
      expect(rsaVerify(0, sig, keys.publicKey)).toBe(true)
    })

    it('should not verify with wrong public key', () => {
      const keys1 = generateRSAKeyPair(61, 53)
      const keys2 = generateRSAKeyPair(11, 13)
      const sig = rsaSign(42, keys1.privateKey)
      expect(rsaVerify(42, sig, keys2.publicKey)).toBe(false)
    })
  })

  // ==========================================================================
  // ElGamal Signatures
  // ==========================================================================

  describe('ElGamal signatures', () => {
    it('should sign and verify a message', () => {
      const p = 23
      const g = 5
      const x = 7 // private key
      const y = 5 // y = g^x mod p = 5^7 mod 23 = 78125 mod 23
      // Actually compute it
      const yComputed = (() => {
        let base = BigInt(g)
        let exp = BigInt(x)
        const mod = BigInt(p)
        let result = 1n
        while (exp > 0n) {
          if (exp & 1n) result = (result * base) % mod
          exp >>= 1n
          base = (base * base) % mod
        }
        return Number(result)
      })()
      const k = 13 // random, coprime to p-1=22
      const message = 42
      const sig = elGamalSign(message, p, g, x, k)
      expect(elGamalVerify(message, sig, p, g, yComputed)).toBe(true)
    })

    it('should reject a tampered message', () => {
      const p = 23
      const g = 5
      const x = 7
      // Compute y = g^x mod p
      let base = BigInt(g), exp = BigInt(x), mod = BigInt(p), yBig = 1n
      while (exp > 0n) { if (exp & 1n) yBig = (yBig * base) % mod; exp >>= 1n; base = (base * base) % mod }
      const y = Number(yBig)
      const k = 13
      const sig = elGamalSign(42, p, g, x, k)
      expect(elGamalVerify(99, sig, p, g, y)).toBe(false)
    })

    it('should throw if k is not coprime to p-1', () => {
      const p = 23
      const g = 5
      const x = 7
      const k = 2 // gcd(2, 22) = 2, not 1
      expect(() => elGamalSign(42, p, g, x, k)).toThrow('k must be coprime to p-1')
    })

    it('should work with larger parameters', () => {
      const p = 101
      const g = 2
      const x = 37
      const k = 53
      // Compute y = g^x mod p
      let base = BigInt(g), exp = BigInt(x), mod = BigInt(p), yBig = 1n
      while (exp > 0n) { if (exp & 1n) yBig = (yBig * base) % mod; exp >>= 1n; base = (base * base) % mod }
      const y = Number(yBig)
      const message = 77
      const sig = elGamalSign(message, p, g, x, k)
      expect(elGamalVerify(message, sig, p, g, y)).toBe(true)
    })
  })

  // ==========================================================================
  // Schnorr Signatures
  // ==========================================================================

  describe('Schnorr signatures', () => {
    it('should sign and verify a message', () => {
      const p = 23
      const g = 5
      const x = 7 // private key
      // Compute y = g^x mod p
      let base = BigInt(g), exp = BigInt(x), mod = BigInt(p), yBig = 1n
      while (exp > 0n) { if (exp & 1n) yBig = (yBig * base) % mod; exp >>= 1n; base = (base * base) % mod }
      const y = Number(yBig)
      const nonce = 11
      const message = 42
      const sig = schnorrSign(message, p, g, x, nonce)
      expect(schnorrVerify(message, sig, p, g, y)).toBe(true)
    })

    it('should reject a tampered message', () => {
      const p = 23
      const g = 5
      const x = 7
      let base = BigInt(g), exp = BigInt(x), mod = BigInt(p), yBig = 1n
      while (exp > 0n) { if (exp & 1n) yBig = (yBig * base) % mod; exp >>= 1n; base = (base * base) % mod }
      const y = Number(yBig)
      const nonce = 11
      const sig = schnorrSign(42, p, g, x, nonce)
      expect(schnorrVerify(99, sig, p, g, y)).toBe(false)
    })

    it('should work with larger parameters', () => {
      const p = 101
      const g = 2
      const x = 37
      const nonce = 59
      let base = BigInt(g), exp = BigInt(x), mod = BigInt(p), yBig = 1n
      while (exp > 0n) { if (exp & 1n) yBig = (yBig * base) % mod; exp >>= 1n; base = (base * base) % mod }
      const y = Number(yBig)
      const message = 77
      const sig = schnorrSign(message, p, g, x, nonce)
      expect(schnorrVerify(message, sig, p, g, y)).toBe(true)
    })

    it('should produce different signatures with different nonces', () => {
      const p = 23
      const g = 5
      const x = 7
      const sig1 = schnorrSign(42, p, g, x, 11)
      const sig2 = schnorrSign(42, p, g, x, 13)
      // At least one of e or s should differ
      expect(sig1.e !== sig2.e || sig1.s !== sig2.s).toBe(true)
    })

    it('should not verify with wrong public key', () => {
      const p = 23
      const g = 5
      const x = 7
      let base = BigInt(g), exp = BigInt(x), mod = BigInt(p), yBig = 1n
      while (exp > 0n) { if (exp & 1n) yBig = (yBig * base) % mod; exp >>= 1n; base = (base * base) % mod }
      const y = Number(yBig)
      const wrongY = (y + 1) % p
      const nonce = 11
      const sig = schnorrSign(42, p, g, x, nonce)
      expect(schnorrVerify(42, sig, p, g, wrongY)).toBe(false)
    })
  })

  // ==========================================================================
  // Theorems
  // ==========================================================================

  it('should pass all digital signature theorem tests', () => {
    const results = runDigitalSignatureTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
