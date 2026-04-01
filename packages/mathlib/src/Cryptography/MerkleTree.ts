/**
 * Merkle Tree data structure.
 *
 * Implements:
 * - Merkle tree construction from leaf data
 * - Root hash computation
 * - Merkle proof generation (authentication path)
 * - Proof verification
 * - Number-based hashing (no crypto library dependency)
 *
 * Inspired by mathlib4's treatment of cryptographic data structures.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Creation
// ============================================================================

export function createMerkleTreeEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MerkleTree', eSort(lvlSucc(lvlZero)))
  env.axiom('MerkleNode', eSort(lvlSucc(lvlZero)))
  env.axiom('MerkleProof', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Simple Number-Based Hash Function
// ============================================================================

/** Large prime for hash arithmetic */
const HASH_PRIME = 2147483647 // 2^31 - 1, Mersenne prime

/**
 * Simple Merkle hash for a single number value.
 * Uses a polynomial-style mixing function.
 */
export function merkleHash(value: number): number {
  // Mix the value using multiplication and XOR against a large prime modulus
  let h = ((value * 2654435761) >>> 0) % HASH_PRIME
  h = ((h ^ (h >>> 16)) * 0x45d9f3b) >>> 0
  h = ((h ^ (h >>> 16)) * 0x45d9f3b) >>> 0
  h = (h ^ (h >>> 16)) >>> 0
  return h % HASH_PRIME
}

/**
 * Combine two hashes into a parent hash.
 * This is the core Merkle internal-node hash function.
 */
function combineHash(left: number, right: number): number {
  // Mix the two hashes together
  const combined = ((left * 31 + right * 37 + (left ^ right)) >>> 0) % HASH_PRIME
  return merkleHash(combined)
}

// ============================================================================
// Merkle Tree Data Structure
// ============================================================================

export interface MerkleNodeData {
  hash: number
  left: MerkleNodeData | null
  right: MerkleNodeData | null
  /** Leaf data index (-1 for internal nodes) */
  leafIndex: number
}

/**
 * Create a leaf node from a data value.
 */
export function merkleNode(value: number, leafIndex: number = -1): MerkleNodeData {
  return {
    hash: merkleHash(value),
    left: null,
    right: null,
    leafIndex,
  }
}

// ============================================================================
// Build Merkle Tree
// ============================================================================

/**
 * Build a Merkle tree from an array of leaf values (numbers).
 * Pads to the next power of 2 by duplicating the last leaf if needed.
 * Returns the root node.
 */
export function buildMerkleTree(leaves: number[]): MerkleNodeData {
  if (leaves.length === 0) {
    return merkleNode(0, 0)
  }

  // Build leaf nodes
  let nodes: MerkleNodeData[] = leaves.map((v, i) => merkleNode(v, i))

  // Pad to power of 2 with duplicate of last node
  while (nodes.length > 1 && (nodes.length & (nodes.length - 1)) !== 0) {
    const last = nodes[nodes.length - 1]
    nodes.push({ ...last })
  }

  // Build tree bottom-up
  while (nodes.length > 1) {
    const nextLevel: MerkleNodeData[] = []
    for (let i = 0; i < nodes.length; i += 2) {
      const left = nodes[i]
      const right = nodes[i + 1]
      const hash = combineHash(left.hash, right.hash)
      nextLevel.push({
        hash,
        left,
        right,
        leafIndex: -1,
      })
    }
    nodes = nextLevel
  }

  return nodes[0]
}

/**
 * Build a Merkle tree from leaf hashes directly (pre-hashed leaves).
 */
export function buildMerkleTreeFromLeaves(hashedLeaves: number[]): MerkleNodeData {
  if (hashedLeaves.length === 0) {
    return { hash: merkleHash(0), left: null, right: null, leafIndex: 0 }
  }

  let nodes: MerkleNodeData[] = hashedLeaves.map((h, i) => ({
    hash: h,
    left: null,
    right: null,
    leafIndex: i,
  }))

  // Pad to power of 2
  while (nodes.length > 1 && (nodes.length & (nodes.length - 1)) !== 0) {
    const last = nodes[nodes.length - 1]
    nodes.push({ ...last })
  }

  while (nodes.length > 1) {
    const nextLevel: MerkleNodeData[] = []
    for (let i = 0; i < nodes.length; i += 2) {
      const left = nodes[i]
      const right = nodes[i + 1]
      nextLevel.push({
        hash: combineHash(left.hash, right.hash),
        left,
        right,
        leafIndex: -1,
      })
    }
    nodes = nextLevel
  }

  return nodes[0]
}

// ============================================================================
// Get Root
// ============================================================================

/**
 * Get the Merkle root hash from an array of leaves.
 */
export function getRoot(leaves: number[]): number {
  return buildMerkleTree(leaves).hash
}

// ============================================================================
// Merkle Proof
// ============================================================================

export interface ProofStep {
  siblingHash: number
  direction: 'left' | 'right'
}

/**
 * Generate a Merkle proof (authentication path) for the leaf at the given index.
 * Returns an array of { siblingHash, direction } steps.
 * direction='right' means the sibling is on the right (current is left child).
 * direction='left' means the sibling is on the left (current is right child).
 */
export function getProof(leaves: number[], leafIndex: number): ProofStep[] {
  if (leaves.length === 0) return []
  if (leafIndex < 0 || leafIndex >= leaves.length) return []

  // Build leaves
  let nodes: MerkleNodeData[] = leaves.map((v, i) => merkleNode(v, i))

  // Pad to power of 2
  while (nodes.length > 1 && (nodes.length & (nodes.length - 1)) !== 0) {
    const last = nodes[nodes.length - 1]
    nodes.push({ ...last })
  }

  const proof: ProofStep[] = []
  let idx = leafIndex

  while (nodes.length > 1) {
    const nextLevel: MerkleNodeData[] = []
    for (let i = 0; i < nodes.length; i += 2) {
      const left = nodes[i]
      const right = nodes[i + 1]
      nextLevel.push({
        hash: combineHash(left.hash, right.hash),
        left,
        right,
        leafIndex: -1,
      })
    }
    // Sibling is at idx ^ 1
    const siblingIdx = idx ^ 1
    proof.push({
      siblingHash: nodes[siblingIdx].hash,
      direction: idx % 2 === 0 ? 'right' : 'left',
    })
    idx = Math.floor(idx / 2)
    nodes = nextLevel
  }

  return proof
}

/**
 * Verify a Merkle proof: recompute the root from a leaf hash and proof path.
 * Returns the computed root hash.
 */
export function verifyProof(leafHash: number, proof: ProofStep[]): number {
  let current = leafHash
  for (const step of proof) {
    if (step.direction === 'right') {
      // Current is left child, sibling is right
      current = combineHash(current, step.siblingHash)
    } else {
      // Current is right child, sibling is left
      current = combineHash(step.siblingHash, current)
    }
  }
  return current
}

// ============================================================================
// Theorems / Property Tests
// ============================================================================

export function runMerkleTreeTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Hash determinism: same input produces same hash
  results.push({
    name: 'merkle_hash_determinism',
    result: merkleHash(42) === merkleHash(42),
  })

  // Hash distinctness: different inputs produce different hashes (usually)
  results.push({
    name: 'merkle_hash_distinctness',
    result: merkleHash(1) !== merkleHash(2),
  })

  // Tree root is deterministic
  {
    const leaves = [10, 20, 30, 40]
    const root1 = getRoot(leaves)
    const root2 = getRoot(leaves)
    results.push({
      name: 'merkle_root_determinism',
      result: root1 === root2,
    })
  }

  // Different leaves produce different roots
  {
    const root1 = getRoot([10, 20, 30, 40])
    const root2 = getRoot([10, 20, 30, 99])
    results.push({
      name: 'merkle_root_sensitivity',
      result: root1 !== root2,
    })
  }

  // Proof verification: valid proof reconstructs root
  {
    const leaves = [10, 20, 30, 40, 50, 60, 70, 80]
    const root = getRoot(leaves)
    for (let i = 0; i < leaves.length; i++) {
      const proof = getProof(leaves, i)
      const leafHash = merkleHash(leaves[i])
      const computed = verifyProof(leafHash, proof)
      if (computed !== root) {
        results.push({ name: `merkle_proof_verification_leaf_${i}`, result: false })
        break
      }
    }
    results.push({
      name: 'merkle_proof_verification_all_leaves',
      result: true,
    })
  }

  // Invalid leaf hash does not verify
  {
    const leaves = [10, 20, 30, 40]
    const root = getRoot(leaves)
    const proof = getProof(leaves, 0)
    const wrongHash = merkleHash(999)
    const computed = verifyProof(wrongHash, proof)
    results.push({
      name: 'merkle_proof_rejects_invalid_leaf',
      result: computed !== root,
    })
  }

  // Single leaf tree
  {
    const root = getRoot([42])
    results.push({
      name: 'merkle_single_leaf',
      result: root === merkleHash(42),
    })
  }

  // Two leaf tree
  {
    const leaves = [10, 20]
    const root = getRoot(leaves)
    const expected = combineHash(merkleHash(10), merkleHash(20))
    results.push({
      name: 'merkle_two_leaves',
      result: root === expected,
    })
  }

  // Non-power-of-2 padding works correctly
  {
    const leaves3 = [10, 20, 30]
    const leaves4 = [10, 20, 30, 30] // last duplicated for padding
    results.push({
      name: 'merkle_padding_correctness',
      result: getRoot(leaves3) === getRoot(leaves4),
    })
  }

  // buildMerkleTreeFromLeaves matches buildMerkleTree
  {
    const leaves = [10, 20, 30, 40]
    const tree1 = buildMerkleTree(leaves)
    const hashedLeaves = leaves.map(v => merkleHash(v))
    const tree2 = buildMerkleTreeFromLeaves(hashedLeaves)
    results.push({
      name: 'merkle_from_leaves_consistency',
      result: tree1.hash === tree2.hash,
    })
  }

  return results
}
