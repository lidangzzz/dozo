/**
 * Tests for Merkle Tree (Cryptography)
 */

import { describe, it, expect } from 'vitest'
import {
  createMerkleTreeEnv,
  merkleHash,
  merkleNode,
  buildMerkleTree,
  buildMerkleTreeFromLeaves,
  getRoot,
  getProof,
  verifyProof,
  runMerkleTreeTheorems,
} from '../src/Cryptography/MerkleTree.js'

describe('MerkleTree', () => {
  it('should create environment', () => {
    const env = createMerkleTreeEnv()
    expect(env.has('MerkleTree')).toBe(true)
    expect(env.has('MerkleNode')).toBe(true)
    expect(env.has('MerkleProof')).toBe(true)
  })

  // ==========================================================================
  // merkleHash
  // ==========================================================================

  describe('merkleHash', () => {
    it('should be deterministic', () => {
      expect(merkleHash(42)).toBe(merkleHash(42))
      expect(merkleHash(0)).toBe(merkleHash(0))
      expect(merkleHash(999999)).toBe(merkleHash(999999))
    })

    it('should produce different hashes for different inputs', () => {
      expect(merkleHash(1)).not.toBe(merkleHash(2))
      expect(merkleHash(0)).not.toBe(merkleHash(1))
      expect(merkleHash(100)).not.toBe(merkleHash(200))
    })

    it('should produce non-negative results', () => {
      expect(merkleHash(0)).toBeGreaterThanOrEqual(0)
      expect(merkleHash(-1)).toBeGreaterThanOrEqual(0)
      expect(merkleHash(123456789)).toBeGreaterThanOrEqual(0)
    })
  })

  // ==========================================================================
  // merkleNode
  // ==========================================================================

  describe('merkleNode', () => {
    it('should create a leaf node with correct hash', () => {
      const node = merkleNode(42)
      expect(node.hash).toBe(merkleHash(42))
      expect(node.left).toBeNull()
      expect(node.right).toBeNull()
    })

    it('should set leaf index when provided', () => {
      const node = merkleNode(42, 3)
      expect(node.leafIndex).toBe(3)
    })

    it('should default leaf index to -1', () => {
      const node = merkleNode(42)
      expect(node.leafIndex).toBe(-1)
    })
  })

  // ==========================================================================
  // buildMerkleTree
  // ==========================================================================

  describe('buildMerkleTree', () => {
    it('should handle empty leaves', () => {
      const tree = buildMerkleTree([])
      expect(tree.hash).toBeGreaterThanOrEqual(0)
      expect(tree.left).toBeNull()
      expect(tree.right).toBeNull()
    })

    it('should handle a single leaf', () => {
      const tree = buildMerkleTree([42])
      expect(tree.hash).toBe(merkleHash(42))
      expect(tree.left).toBeNull()
      expect(tree.right).toBeNull()
    })

    it('should handle two leaves', () => {
      const tree = buildMerkleTree([10, 20])
      expect(tree.left).not.toBeNull()
      expect(tree.right).not.toBeNull()
      expect(tree.left!.hash).toBe(merkleHash(10))
      expect(tree.right!.hash).toBe(merkleHash(20))
    })

    it('should handle four leaves', () => {
      const tree = buildMerkleTree([10, 20, 30, 40])
      expect(tree.left).not.toBeNull()
      expect(tree.right).not.toBeNull()
      // Root should be deterministic
      expect(tree.hash).toBe(buildMerkleTree([10, 20, 30, 40]).hash)
    })

    it('should handle three leaves (non-power-of-2 padding)', () => {
      const tree = buildMerkleTree([10, 20, 30])
      expect(tree.hash).toBeGreaterThanOrEqual(0)
      // Should be same as [10, 20, 30, 30] due to padding
      const tree4 = buildMerkleTree([10, 20, 30, 30])
      expect(tree.hash).toBe(tree4.hash)
    })

    it('should handle eight leaves', () => {
      const leaves = [1, 2, 3, 4, 5, 6, 7, 8]
      const tree = buildMerkleTree(leaves)
      expect(tree.hash).toBeGreaterThanOrEqual(0)
      // Verify tree structure: root has two children
      expect(tree.left).not.toBeNull()
      expect(tree.right).not.toBeNull()
    })

    it('should produce different roots for different data', () => {
      const tree1 = buildMerkleTree([10, 20, 30, 40])
      const tree2 = buildMerkleTree([10, 20, 30, 41])
      expect(tree1.hash).not.toBe(tree2.hash)
    })
  })

  // ==========================================================================
  // buildMerkleTreeFromLeaves
  // ==========================================================================

  describe('buildMerkleTreeFromLeaves', () => {
    it('should handle empty leaves', () => {
      const tree = buildMerkleTreeFromLeaves([])
      expect(tree.hash).toBeGreaterThanOrEqual(0)
    })

    it('should produce same root as buildMerkleTree', () => {
      const leaves = [10, 20, 30, 40]
      const tree1 = buildMerkleTree(leaves)
      const hashedLeaves = leaves.map(v => merkleHash(v))
      const tree2 = buildMerkleTreeFromLeaves(hashedLeaves)
      expect(tree1.hash).toBe(tree2.hash)
    })

    it('should handle pre-hashed leaves directly', () => {
      const hashedLeaves = [111, 222, 333, 444]
      const tree = buildMerkleTreeFromLeaves(hashedLeaves)
      expect(tree.hash).toBeGreaterThanOrEqual(0)
    })
  })

  // ==========================================================================
  // getRoot
  // ==========================================================================

  describe('getRoot', () => {
    it('should return root hash of tree', () => {
      const root = getRoot([10, 20, 30, 40])
      const tree = buildMerkleTree([10, 20, 30, 40])
      expect(root).toBe(tree.hash)
    })

    it('should be deterministic', () => {
      expect(getRoot([1, 2, 3, 4])).toBe(getRoot([1, 2, 3, 4]))
    })
  })

  // ==========================================================================
  // getProof / verifyProof
  // ==========================================================================

  describe('getProof and verifyProof', () => {
    it('should generate proof for each leaf in a 4-leaf tree', () => {
      const leaves = [10, 20, 30, 40]
      const root = getRoot(leaves)

      for (let i = 0; i < leaves.length; i++) {
        const proof = getProof(leaves, i)
        const leafHash = merkleHash(leaves[i])
        const computed = verifyProof(leafHash, proof)
        expect(computed).toBe(root)
      }
    })

    it('should generate proof for each leaf in an 8-leaf tree', () => {
      const leaves = [1, 2, 3, 4, 5, 6, 7, 8]
      const root = getRoot(leaves)

      for (let i = 0; i < leaves.length; i++) {
        const proof = getProof(leaves, i)
        const leafHash = merkleHash(leaves[i])
        const computed = verifyProof(leafHash, proof)
        expect(computed).toBe(root)
      }
    })

    it('should reject wrong leaf hash', () => {
      const leaves = [10, 20, 30, 40]
      const root = getRoot(leaves)
      const proof = getProof(leaves, 0)
      const wrongHash = merkleHash(999)
      const computed = verifyProof(wrongHash, proof)
      expect(computed).not.toBe(root)
    })

    it('should reject proof used with wrong leaf', () => {
      const leaves = [10, 20, 30, 40]
      const root = getRoot(leaves)
      const proofFor0 = getProof(leaves, 0)
      // Use leaf 20's hash with proof for leaf 10
      const wrongLeafHash = merkleHash(20)
      const computed = verifyProof(wrongLeafHash, proofFor0)
      expect(computed).not.toBe(root)
    })

    it('should return empty proof for empty leaves', () => {
      const proof = getProof([], 0)
      expect(proof).toEqual([])
    })

    it('should return empty proof for out-of-bounds index', () => {
      const proof = getProof([10, 20], 5)
      expect(proof).toEqual([])
    })

    it('should handle single-leaf proof', () => {
      const leaves = [42]
      const proof = getProof(leaves, 0)
      expect(proof).toEqual([])
      // For a single leaf, the root IS the leaf hash
      const root = getRoot(leaves)
      expect(verifyProof(merkleHash(42), proof)).toBe(root)
    })

    it('should work with non-power-of-2 leaf counts', () => {
      const leaves = [10, 20, 30]
      const root = getRoot(leaves)
      for (let i = 0; i < leaves.length; i++) {
        const proof = getProof(leaves, i)
        const leafHash = merkleHash(leaves[i])
        const computed = verifyProof(leafHash, proof)
        expect(computed).toBe(root)
      }
    })
  })

  // ==========================================================================
  // Theorems
  // ==========================================================================

  it('should pass all Merkle tree theorem tests', () => {
    const results = runMerkleTreeTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
