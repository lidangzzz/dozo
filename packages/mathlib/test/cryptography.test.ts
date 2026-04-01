/**
 * Tests for Cryptography (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCryptographyEnv,
  modPow,
  modInverse,
  isPrimitiveRoot,
  millerRabin,
  fermatTest,
  isProbablyPrime,
  rsaKeygen,
  rsaEncrypt,
  rsaDecrypt,
  rsaRoundTrip,
  diffieHellman,
  simpleHash,
  hashConsistency,
  hashAvalanche,
  elGamalEncrypt,
  elGamalDecrypt,
  runCryptographyTheorems,
} from '../src/Cryptography/Basic'

describe('Cryptography', () => {
  it('should create environment', () => {
    const env = createCryptographyEnv()
    expect(env.has('Cipher')).toBe(true)
    expect(env.has('PublicKey')).toBe(true)
    expect(env.has('Hash')).toBe(true)
  })

  // ==========================================================================
  // Modular Arithmetic
  // ==========================================================================

  describe('modPow', () => {
    it('should compute modular exponentiation', () => {
      expect(modPow(2, 10, 1000)).toBe(24)
      expect(modPow(3, 4, 5)).toBe(1)
      expect(modPow(2, 3, 7)).toBe(1)
    })

    it('should handle base identity', () => {
      expect(modPow(5, 1, 13)).toBe(5)
      expect(modPow(7, 1, 100)).toBe(7)
    })

    it('should handle exp = 0', () => {
      expect(modPow(5, 0, 13)).toBe(1)
      expect(modPow(99, 0, 17)).toBe(1)
    })

    it('should handle mod = 1', () => {
      expect(modPow(5, 10, 1)).toBe(0)
    })

    it('should handle negative base', () => {
      // -3 mod 7 = 4, so (-3)^3 mod 7 = 4^3 mod 7 = 64 mod 7 = 1
      expect(modPow(-3, 3, 7)).toBe(1)
      expect(modPow(-1, 3, 5)).toBe(4) // -1 mod 5 = 4, 4^3=64 mod 5 = 4
    })

    it('should handle Fermat\'s little theorem', () => {
      // a^(p-1) = 1 mod p for prime p and a not divisible by p
      expect(modPow(4, 10, 11)).toBe(1)
      expect(modPow(2, 6, 7)).toBe(1)
      expect(modPow(3, 10, 11)).toBe(1)
    })
  })

  describe('modInverse', () => {
    it('should compute modular multiplicative inverse', () => {
      const inv = modInverse(3, 7)
      expect((3 * inv) % 7).toBe(1)
    })

    it('should compute inverse for larger numbers', () => {
      const inv = modInverse(17, 43)
      expect((17 * inv) % 43).toBe(1)
    })

    it('should compute inverse of 1', () => {
      expect(modInverse(1, 7)).toBe(1)
    })

    it('should throw for non-coprime inputs', () => {
      expect(() => modInverse(2, 4)).toThrow('Modular inverse does not exist')
    })
  })

  describe('isPrimitiveRoot', () => {
    it('should identify primitive roots', () => {
      // 3 is a primitive root mod 7
      expect(isPrimitiveRoot(3, 7)).toBe(true)
      // 2 is a primitive root mod 5
      expect(isPrimitiveRoot(2, 5)).toBe(true)
      // 2 is a primitive root mod 13
      expect(isPrimitiveRoot(2, 13)).toBe(true)
    })

    it('should reject non-primitive roots', () => {
      // 2 is not a primitive root mod 7
      expect(isPrimitiveRoot(2, 7)).toBe(false)
      // 1 is never a primitive root
      expect(isPrimitiveRoot(1, 7)).toBe(false)
    })

    it('should reject for invalid moduli', () => {
      expect(isPrimitiveRoot(3, 1)).toBe(false)
      expect(isPrimitiveRoot(3, 0)).toBe(false)
    })
  })

  // ==========================================================================
  // Primality Testing
  // ==========================================================================

  describe('millerRabin', () => {
    it('should identify primes', () => {
      expect(millerRabin(2, 20)).toBe(true)
      expect(millerRabin(3, 20)).toBe(true)
      expect(millerRabin(5, 20)).toBe(true)
      expect(millerRabin(7, 20)).toBe(true)
      expect(millerRabin(11, 20)).toBe(true)
      expect(millerRabin(7919, 20)).toBe(true)
    })

    it('should reject composites', () => {
      expect(millerRabin(4, 20)).toBe(false)
      expect(millerRabin(9, 20)).toBe(false)
      expect(millerRabin(15, 20)).toBe(false)
      expect(millerRabin(7917, 20)).toBe(false)
    })

    it('should handle edge cases', () => {
      expect(millerRabin(0, 20)).toBe(false)
      expect(millerRabin(1, 20)).toBe(false)
    })
  })

  describe('fermatTest', () => {
    it('should pass for primes', () => {
      expect(fermatTest(7, 2)).toBe(true)
      expect(fermatTest(11, 3)).toBe(true)
      expect(fermatTest(13, 2)).toBe(true)
    })

    it('should fail for composites', () => {
      expect(fermatTest(15, 2)).toBe(false)
      expect(fermatTest(9, 2)).toBe(false)
    })

    it('should handle small numbers', () => {
      expect(fermatTest(2, 1)).toBe(true)
      expect(fermatTest(3, 1)).toBe(true)
    })
  })

  describe('isProbablyPrime', () => {
    it('should identify small primes', () => {
      expect(isProbablyPrime(2)).toBe(true)
      expect(isProbablyPrime(3)).toBe(true)
      expect(isProbablyPrime(5)).toBe(true)
      expect(isProbablyPrime(7)).toBe(true)
      expect(isProbablyPrime(97)).toBe(true)
    })

    it('should reject small composites', () => {
      expect(isProbablyPrime(4)).toBe(false)
      expect(isProbablyPrime(6)).toBe(false)
      expect(isProbablyPrime(9)).toBe(false)
      expect(isProbablyPrime(100)).toBe(false)
    })

    it('should reject numbers less than 2', () => {
      expect(isProbablyPrime(0)).toBe(false)
      expect(isProbablyPrime(1)).toBe(false)
      expect(isProbablyPrime(-5)).toBe(false)
    })
  })

  // ==========================================================================
  // RSA
  // ==========================================================================

  describe('RSA', () => {
    it('should generate valid RSA keys', () => {
      const keys = rsaKeygen(61, 53)
      expect(keys.public.n).toBe(61 * 53)
      expect(keys.private.n).toBe(61 * 53)
      // e * d = 1 mod phi(n)
      const phi = (61 - 1) * (53 - 1)
      expect((keys.public.e * keys.private.d) % phi).toBe(1)
    })

    it('should encrypt and decrypt correctly', () => {
      const keys = rsaKeygen(61, 53)
      const message = 42
      const ciphertext = rsaEncrypt(message, keys.public)
      const decrypted = rsaDecrypt(ciphertext, keys.private)
      expect(decrypted).toBe(message)
    })

    it('should verify roundtrip with small primes', () => {
      expect(rsaRoundTrip(42, 61, 53)).toBe(true)
      expect(rsaRoundTrip(10, 11, 13)).toBe(true)
    })

    it('should produce different ciphertext than plaintext', () => {
      const keys = rsaKeygen(61, 53)
      const message = 42
      const ciphertext = rsaEncrypt(message, keys.public)
      expect(ciphertext).not.toBe(message)
    })

    it('should produce different ciphertexts for different messages', () => {
      const keys = rsaKeygen(61, 53)
      const c1 = rsaEncrypt(10, keys.public)
      const c2 = rsaEncrypt(20, keys.public)
      expect(c1).not.toBe(c2)
    })
  })

  // ==========================================================================
  // Diffie-Hellman
  // ==========================================================================

  describe('Diffie-Hellman', () => {
    it('should produce equal shared secrets', () => {
      const result = diffieHellman(23, 5, 6, 15)
      expect(result.sharedA).toBe(result.sharedB)
    })

    it('should produce equal shared secrets with larger primes', () => {
      const result = diffieHellman(107, 2, 37, 71)
      expect(result.sharedA).toBe(result.sharedB)
    })

    it('should produce non-trivial shared secrets', () => {
      const result = diffieHellman(23, 5, 6, 15)
      expect(result.sharedA).toBeGreaterThan(0)
      expect(result.sharedA).toBeLessThan(23)
    })

    it('should produce different secrets for different private keys', () => {
      const r1 = diffieHellman(23, 5, 6, 15)
      const r2 = diffieHellman(23, 5, 7, 15)
      expect(r1.sharedA).not.toBe(r2.sharedA)
    })
  })

  // ==========================================================================
  // Hash Functions
  // ==========================================================================

  describe('Hash functions', () => {
    it('should produce deterministic hashes', () => {
      expect(simpleHash('hello')).toBe(simpleHash('hello'))
      expect(simpleHash('')).toBe(simpleHash(''))
      expect(simpleHash('test')).toBe(simpleHash('test'))
    })

    it('should produce different hashes for different inputs', () => {
      expect(simpleHash('foo')).not.toBe(simpleHash('bar'))
      expect(simpleHash('hello')).not.toBe(simpleHash('world'))
    })

    it('should verify hash consistency', () => {
      expect(hashConsistency('hello world')).toBe(true)
      expect(hashConsistency('')).toBe(true)
      expect(hashConsistency('a')).toBe(true)
    })

    it('should exhibit avalanche effect', () => {
      // Changing one character should change many bits
      expect(hashAvalanche('hello', 'hella')).toBe(true)
      expect(hashAvalanche('test1', 'test2')).toBe(true)
    })

    it('should hash empty string consistently', () => {
      const h = simpleHash('')
      expect(typeof h).toBe('number')
      expect(h).toBe(0)
    })
  })

  // ==========================================================================
  // ElGamal
  // ==========================================================================

  describe('ElGamal', () => {
    it('should encrypt and decrypt correctly', () => {
      const p = 23
      const g = 5
      const x = 6  // private key
      const y = modPow(g, x, p) // public key
      const k = 3  // ephemeral key
      const message = 7

      const { c1, c2 } = elGamalEncrypt(message, p, g, y, k)
      const decrypted = elGamalDecrypt(c1, c2, p, x)
      expect(decrypted).toBe(message)
    })

    it('should work with larger parameters', () => {
      const p = 101
      const g = 2
      const x = 37
      const y = modPow(g, x, p)
      const k = 53
      const message = 42

      const { c1, c2 } = elGamalEncrypt(message, p, g, y, k)
      const decrypted = elGamalDecrypt(c1, c2, p, x)
      expect(decrypted).toBe(message)
    })

    it('should produce different ciphertexts with different ephemeral keys', () => {
      const p = 23
      const g = 5
      const x = 6
      const y = modPow(g, x, p)
      const message = 10

      const ct1 = elGamalEncrypt(message, p, g, y, 3)
      const ct2 = elGamalEncrypt(message, p, g, y, 7)
      expect(ct1.c1).not.toBe(ct2.c1)
      expect(ct1.c2).not.toBe(ct2.c2)
    })
  })

  // ==========================================================================
  // All Theorems
  // ==========================================================================

  it('should pass all cryptography theorem tests', () => {
    const results = runCryptographyTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
