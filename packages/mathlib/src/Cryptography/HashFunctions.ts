/**
 * Cryptography: Hash Functions - SHA-like compression, Merkle trees,
 * hash commitments, collision resistance tests, HMAC construction.
 * Inspired by cryptographic hash function theory.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createHashFunctionsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('HashFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('MerkleTree', eSort(lvlSucc(lvlZero)))
  env.axiom('Commitment', eSort(lvlSucc(lvlZero)))
  env.axiom('HMAC', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// SHA-like Compression Function
// ============================================================================

/**
 * A Davies-Meyer style compression function.
 * Takes a "previous hash value" (number) and a "message block" (number),
 * produces a new hash value.
 * f(H, M) = (H XOR M + M^2) mod P for a large prime P.
 * This is a toy construction for demonstration; real SHA uses bit-level ops.
 */
const HASH_PRIME = 2147483647 // 2^31 - 1, Mersenne prime

export function compressionFunction(h: number, block: number): number {
  const H = ((h % HASH_PRIME) + HASH_PRIME) % HASH_PRIME
  const M = ((block % HASH_PRIME) + HASH_PRIME) % HASH_PRIME
  // Davies-Meyer: output = E_M(H) XOR H
  // E_M(H) = (H * 31 + M * 37 + (H ^ M)) mod P
  const encrypted = (H * 31 + M * 37 + (H ^ M)) % HASH_PRIME
  return ((encrypted ^ H) + HASH_PRIME) % HASH_PRIME
}

/**
 * Hash a message (array of numbers) using iterative compression.
 * Each element is treated as a message block.
 */
export function hashMessage(message: number[]): number {
  // Initial value (IV)
  let h = 0x67452301
  for (const block of message) {
    h = compressionFunction(h, block)
  }
  return h
}

/**
 * Hash a string by converting each character code to a message block,
 * then applying iterative compression.
 */
export function hashString(message: string): number {
  const blocks: number[] = []
  for (let i = 0; i < message.length; i++) {
    blocks.push(message.charCodeAt(i))
  }
  // Append length as final block (MD-strengthening)
  blocks.push(message.length)
  return hashMessage(blocks)
}

// ============================================================================
// Merkle Tree
// ============================================================================

export interface MerkleNode {
  hash: number
  left: MerkleNode | null
  right: MerkleNode | null
}

/**
 * Build a Merkle tree from an array of data blocks.
 * Each leaf is hashString of the block; internal nodes are hash of concatenated children.
 */
export function buildMerkleTree(data: string[]): MerkleNode {
  if (data.length === 0) {
    return { hash: hashString(''), left: null, right: null }
  }

  // Build leaf nodes
  let nodes: MerkleNode[] = data.map(d => ({
    hash: hashString(d),
    left: null,
    right: null,
  }))

  // Pad to power of 2 with duplicate last node
  while (nodes.length > 1 && (nodes.length & (nodes.length - 1)) !== 0) {
    nodes.push(nodes[nodes.length - 1])
  }

  // Build tree bottom-up
  while (nodes.length > 1) {
    const nextLevel: MerkleNode[] = []
    for (let i = 0; i < nodes.length; i += 2) {
      const left = nodes[i]
      const right = nodes[i + 1]
      const combined = hashMessage([left.hash, right.hash])
      nextLevel.push({ hash: combined, left, right })
    }
    nodes = nextLevel
  }

  return nodes[0]
}

/**
 * Get the Merkle root hash of a dataset.
 */
export function merkleRoot(data: string[]): number {
  return buildMerkleTree(data).hash
}

/**
 * Generate a Merkle proof (authentication path) for a given leaf index.
 * Returns the sibling hashes needed to reconstruct the root.
 */
export function merkleProof(data: string[], index: number): { sibling: number; direction: 'left' | 'right' }[] {
  if (data.length === 0) return []

  let nodes: MerkleNode[] = data.map(d => ({
    hash: hashString(d),
    left: null,
    right: null,
  }))

  // Pad to power of 2
  while (nodes.length > 1 && (nodes.length & (nodes.length - 1)) !== 0) {
    nodes.push(nodes[nodes.length - 1])
  }

  const proof: { sibling: number; direction: 'left' | 'right' }[] = []
  let idx = index

  while (nodes.length > 1) {
    const nextLevel: MerkleNode[] = []
    for (let i = 0; i < nodes.length; i += 2) {
      const left = nodes[i]
      const right = nodes[i + 1]
      const combined = hashMessage([left.hash, right.hash])
      nextLevel.push({ hash: combined, left, right })
    }
    // The sibling of idx is idx^1
    const siblingIdx = idx ^ 1
    proof.push({
      sibling: nodes[siblingIdx].hash,
      direction: idx % 2 === 0 ? 'right' : 'left',
    })
    idx = Math.floor(idx / 2)
    nodes = nextLevel
  }

  return proof
}

/**
 * Verify a Merkle proof: reconstruct the root from a leaf hash and the proof path.
 */
export function verifyMerkleProof(
  leafHash: number,
  proof: { sibling: number; direction: 'left' | 'right' }[]
): number {
  let current = leafHash
  for (const step of proof) {
    if (step.direction === 'right') {
      current = hashMessage([current, step.sibling])
    } else {
      current = hashMessage([step.sibling, current])
    }
  }
  return current
}

// ============================================================================
// Hash Commitments
// ============================================================================

/**
 * Create a simple hash commitment: commit to a value with a random nonce.
 * commitment = hashString(value + nonce)
 */
export function createCommitment(value: string, nonce: number): number {
  return hashString(value + '::' + nonce.toString())
}

/**
 * Verify a commitment: check that the revealed value and nonce match.
 */
export function verifyCommitment(commitment: number, value: string, nonce: number): boolean {
  return createCommitment(value, nonce) === commitment
}

// ============================================================================
// Collision Resistance Tests
// ============================================================================

/**
 * Test collision resistance on a set of inputs: no two distinct inputs should
 * produce the same hash. Returns true if no collisions found.
 */
export function testCollisionResistance(inputs: string[]): boolean {
  const seen = new Map<number, string>()
  for (const input of inputs) {
    const h = hashString(input)
    if (seen.has(h) && seen.get(h) !== input) {
      return false // collision found
    }
    seen.set(h, input)
  }
  return true
}

/**
 * Test second-preimage resistance: for each input, modifying it slightly
 * should produce a different hash. Returns true if all modified inputs
 * produce different hashes.
 */
export function testSecondPreimageResistance(inputs: string[]): boolean {
  for (const input of inputs) {
    const h1 = hashString(input)
    // Modify by appending a character
    const modified = input + 'x'
    const h2 = hashString(modified)
    if (h1 === h2) return false
  }
  return true
}

// ============================================================================
// HMAC Construction
// ============================================================================

/**
 * HMAC(H, K, M) = H((K XOR opad) || H((K XOR ipad) || M))
 * Simplified: we use a numeric key and hashMessage for inner/outer.
 */
export function hmac(key: number[], message: number[]): number {
  const blockSize = 8

  // Pad or truncate key to block size
  let keyBlock: number[] = [...key]
  if (keyBlock.length > blockSize) {
    keyBlock = hashMessage(keyBlock) !== 0 ? [hashMessage(keyBlock)] : [0]
    while (keyBlock.length < blockSize) keyBlock.push(0)
  } else {
    while (keyBlock.length < blockSize) keyBlock.push(0)
  }

  const ipad = keyBlock.map(k => k ^ 0x36)
  const opad = keyBlock.map(k => k ^ 0x5c)

  // Inner hash: H(ipad || message)
  const innerData = [...ipad, ...message]
  const innerHash = hashMessage(innerData)

  // Outer hash: H(opad || innerHash)
  const outerData = [...opad, innerHash]
  return hashMessage(outerData)
}

/**
 * HMAC for strings: converts strings to numeric arrays and applies HMAC.
 */
export function hmacString(key: string, message: string): number {
  const keyBlocks = Array.from(key).map(c => c.charCodeAt(0))
  const msgBlocks = Array.from(message).map(c => c.charCodeAt(0))
  return hmac(keyBlocks, msgBlocks)
}

// ============================================================================
// Theorems
// ============================================================================

export function runHashFunctionsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Hash determinism: same input produces same output
  results.push({
    name: 'hash_determinism',
    result: hashString('hello') === hashString('hello'),
  })

  // Hash distinctness: different inputs produce different outputs
  results.push({
    name: 'hash_distinctness',
    result: hashString('hello') !== hashString('world'),
  })

  // Compression function produces values in range
  const h = compressionFunction(12345, 67890)
  results.push({
    name: 'compression_range',
    result: h >= 0 && h < HASH_PRIME,
  })

  // Merkle tree: root is deterministic
  const data1 = ['a', 'b', 'c', 'd']
  const data2 = ['a', 'b', 'c', 'd']
  results.push({
    name: 'merkle_determinism',
    result: merkleRoot(data1) === merkleRoot(data2),
  })

  // Merkle tree: different data produces different root
  const data3 = ['a', 'b', 'c', 'e']
  results.push({
    name: 'merkle_different_data',
    result: merkleRoot(data1) !== merkleRoot(data3),
  })

  // Merkle proof verification
  {
    const data = ['tx1', 'tx2', 'tx3', 'tx4']
    const root = merkleRoot(data)
    const proof = merkleProof(data, 2)
    const leafHash = hashString(data[2])
    const verifiedRoot = verifyMerkleProof(leafHash, proof)
    results.push({
      name: 'merkle_proof_verification',
      result: root === verifiedRoot,
    })
  }

  // Commitment binding: commitment verifies correctly
  {
    const commitment = createCommitment('secret', 12345)
    results.push({
      name: 'commitment_binding',
      result: verifyCommitment(commitment, 'secret', 12345),
    })
  }

  // Commitment hiding: wrong value does not verify
  {
    const commitment = createCommitment('secret', 12345)
    results.push({
      name: 'commitment_hiding',
      result: !verifyCommitment(commitment, 'wrong', 12345),
    })
  }

  // Collision resistance on small alphabet
  {
    const inputs: string[] = []
    for (let i = 0; i < 100; i++) {
      inputs.push('message_' + i.toString())
    }
    results.push({
      name: 'collision_resistance',
      result: testCollisionResistance(inputs),
    })
  }

  // Second preimage resistance
  {
    const inputs = ['test1', 'test2', 'test3', 'test4', 'test5']
    results.push({
      name: 'second_preimage_resistance',
      result: testSecondPreimageResistance(inputs),
    })
  }

  // HMAC determinism
  results.push({
    name: 'hmac_determinism',
    result: hmacString('key', 'message') === hmacString('key', 'message'),
  })

  // HMAC key sensitivity: different keys produce different MACs
  results.push({
    name: 'hmac_key_sensitivity',
    result: hmacString('key1', 'message') !== hmacString('key2', 'message'),
  })

  // HMAC message sensitivity: different messages produce different MACs
  results.push({
    name: 'hmac_message_sensitivity',
    result: hmacString('key', 'msg1') !== hmacString('key', 'msg2'),
  })

  return results
}
