/**
 * Tests for Hash Functions (Cryptography)
 */

import { describe, it, expect } from 'vitest'
import {
  createHashFunctionsEnv,
  compressionFunction,
  hashMessage,
  hashString,
  buildMerkleTree,
  merkleRoot,
  merkleProof,
  verifyMerkleProof,
  createCommitment,
  verifyCommitment,
  testCollisionResistance,
  testSecondPreimageResistance,
  hmac,
  hmacString,
  runHashFunctionsTheorems
} from '../src/Cryptography/HashFunctions'

describe('Hash Functions', () => {
  it('should create environment', () => {
    const env = createHashFunctionsEnv()
    expect(env.has('HashFunction')).toBe(true)
    expect(env.has('MerkleTree')).toBe(true)
    expect(env.has('Commitment')).toBe(true)
    expect(env.has('HMAC')).toBe(true)
  })

  it('should compute compression function', () => {
    const h = compressionFunction(12345, 67890)
    expect(h).toBeGreaterThanOrEqual(0)
    expect(h).toBeLessThan(2147483647)
    // Deterministic
    expect(compressionFunction(12345, 67890)).toBe(h)
  })

  it('should hash messages', () => {
    const h1 = hashMessage([1, 2, 3])
    const h2 = hashMessage([1, 2, 4])
    expect(h1).not.toBe(h2)
    expect(hashMessage([1, 2, 3])).toBe(h1) // deterministic
  })

  it('should hash strings', () => {
    expect(hashString('hello')).toBe(hashString('hello'))
    expect(hashString('hello')).not.toBe(hashString('world'))
    expect(hashString('')).toBeGreaterThanOrEqual(0)
  })

  it('should build Merkle trees', () => {
    const tree = buildMerkleTree(['a', 'b', 'c', 'd'])
    expect(tree.hash).toBeGreaterThanOrEqual(0)
    expect(tree.left).not.toBeNull()
    expect(tree.right).not.toBeNull()
  })

  it('should compute Merkle root deterministically', () => {
    const root1 = merkleRoot(['a', 'b', 'c', 'd'])
    const root2 = merkleRoot(['a', 'b', 'c', 'd'])
    expect(root1).toBe(root2)
  })

  it('should detect data changes via Merkle root', () => {
    const root1 = merkleRoot(['a', 'b', 'c', 'd'])
    const root2 = merkleRoot(['a', 'b', 'c', 'e'])
    expect(root1).not.toBe(root2)
  })

  it('should verify Merkle proofs', () => {
    const data = ['tx1', 'tx2', 'tx3', 'tx4']
    const root = merkleRoot(data)
    const proof = merkleProof(data, 2)
    const leafHash = hashString(data[2])
    const verifiedRoot = verifyMerkleProof(leafHash, proof)
    expect(verifiedRoot).toBe(root)
  })

  it('should reject invalid Merkle proofs', () => {
    const data = ['tx1', 'tx2', 'tx3', 'tx4']
    const root = merkleRoot(data)
    const wrongLeafHash = hashString('wrong')
    const proof = merkleProof(data, 2)
    const verifiedRoot = verifyMerkleProof(wrongLeafHash, proof)
    expect(verifiedRoot).not.toBe(root)
  })

  it('should create and verify commitments', () => {
    const commitment = createCommitment('secret', 12345)
    expect(verifyCommitment(commitment, 'secret', 12345)).toBe(true)
    expect(verifyCommitment(commitment, 'wrong', 12345)).toBe(false)
    expect(verifyCommitment(commitment, 'secret', 99999)).toBe(false)
  })

  it('should pass collision resistance test', () => {
    const inputs = Array.from({ length: 100 }, (_, i) => 'message_' + i)
    expect(testCollisionResistance(inputs)).toBe(true)
  })

  it('should pass second preimage resistance test', () => {
    const inputs = ['test1', 'test2', 'test3', 'test4']
    expect(testSecondPreimageResistance(inputs)).toBe(true)
  })

  it('should compute HMAC', () => {
    const mac1 = hmacString('key', 'message')
    const mac2 = hmacString('key', 'message')
    expect(mac1).toBe(mac2) // deterministic
  })

  it('should produce different HMACs for different keys', () => {
    expect(hmacString('key1', 'message')).not.toBe(hmacString('key2', 'message'))
  })

  it('should produce different HMACs for different messages', () => {
    expect(hmacString('key', 'msg1')).not.toBe(hmacString('key', 'msg2'))
  })

  it('should compute HMAC with numeric arrays', () => {
    const mac = hmac([1, 2, 3], [4, 5, 6])
    expect(typeof mac).toBe('number')
    expect(mac).toBeGreaterThanOrEqual(0)
  })

  it('should pass all hash function theorem tests', () => {
    const results = runHashFunctionsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
