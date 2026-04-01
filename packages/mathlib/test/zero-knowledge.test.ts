/**
 * Tests for Zero-Knowledge Proofs module
 */

import { describe, it, expect } from 'vitest'
import {
  createZeroKnowledgeEnv,
  schnorrProve,
  schnorrVerify,
  schnorrSimulate,
  pedersenCommit,
  pedersenVerify,
  pedersenHomomorphic,
  sigmaProve,
  sigmaVerify,
  sigmaExtractWitness,
  polyEval,
  kzgCommit,
  kzgOpen,
  polyCommitmentVerify,
  runZeroKnowledgeTheorems,
} from '../src/Cryptography/ZeroKnowledge'

// Group: Z_23*, generator g=2 with prime order q=11
const params = { p: 23n, g: 2n, q: 11n }

function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod === 1n) return 0n
  let b = ((base % mod) + mod) % mod
  let e = exp
  let result = 1n
  while (e > 0n) {
    if (e & 1n) result = (result * b) % mod
    e >>= 1n
    b = (b * b) % mod
  }
  return result
}

describe('ZeroKnowledge: Environment', () => {
  it('should create environment with correct axioms', () => {
    const env = createZeroKnowledgeEnv()
    expect(env.has('ZeroKnowledge')).toBe(true)
    expect(env.has('CommitmentScheme')).toBe(true)
    expect(env.has('SigmaProtocol')).toBe(true)
    expect(env.has('PolynomialCommitment')).toBe(true)
  })

  it('should have all axioms marked as axioms', () => {
    const env = createZeroKnowledgeEnv()
    for (const name of ['ZeroKnowledge', 'CommitmentScheme', 'SigmaProtocol', 'PolynomialCommitment']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('ZeroKnowledge: Schnorr Protocol', () => {
  it('should produce valid proofs that verify', () => {
    const secret = 7n
    const nonce = 3n
    const publicKey = modPow(2n, secret, 23n)
    const proof = schnorrProve(params, secret, nonce)
    expect(schnorrVerify(params, publicKey, proof)).toBe(true)
  })

  it('should fail verification with wrong public key', () => {
    const secret = 7n
    const nonce = 3n
    const proof = schnorrProve(params, secret, nonce)
    const wrongKey = modPow(2n, 5n, 23n)
    expect(schnorrVerify(params, wrongKey, proof)).toBe(false)
  })

  it('should work for multiple secrets', () => {
    for (const secret of [1n, 3n, 5n, 7n, 9n]) {
      const nonce = secret + 2n
      const publicKey = modPow(2n, secret, 23n)
      const proof = schnorrProve(params, secret, nonce)
      expect(schnorrVerify(params, publicKey, proof)).toBe(true)
    }
  })

  it('simulator should produce verifiable transcripts', () => {
    const secret = 7n
    const publicKey = modPow(2n, secret, 23n)
    const simulated = schnorrSimulate(params, publicKey, 42n)
    expect(schnorrVerify(params, publicKey, simulated)).toBe(true)
  })
})

describe('ZeroKnowledge: Pedersen Commitments', () => {
  const h = modPow(2n, 3n, 23n) // second generator

  it('should create and verify commitments', () => {
    const commitment = pedersenCommit(params, h, 5n, 7n)
    expect(pedersenVerify(params, h, commitment, 5n, 7n)).toBe(true)
  })

  it('should fail verification with wrong value', () => {
    const commitment = pedersenCommit(params, h, 5n, 7n)
    expect(pedersenVerify(params, h, commitment, 6n, 7n)).toBe(false)
  })

  it('should fail verification with wrong randomness', () => {
    const commitment = pedersenCommit(params, h, 5n, 7n)
    expect(pedersenVerify(params, h, commitment, 5n, 8n)).toBe(false)
  })

  it('should satisfy homomorphic property', () => {
    expect(pedersenHomomorphic(params, h, 3n, 4n, 5n, 6n)).toBe(true)
  })

  it('should produce different commitments for different randomness', () => {
    const c1 = pedersenCommit(params, h, 5n, 1n)
    const c2 = pedersenCommit(params, h, 5n, 2n)
    expect(c1).not.toBe(c2)
  })
})

describe('ZeroKnowledge: Sigma Protocol', () => {
  it('should produce valid transcripts', () => {
    const secret = 7n
    const publicKey = modPow(2n, secret, 23n)
    const transcript = sigmaProve(params, secret, 3n, 3n)
    expect(sigmaVerify(params, publicKey, transcript)).toBe(true)
  })

  it('should extract witness from two transcripts (special soundness)', () => {
    const secret = 7n
    const t1 = sigmaProve(params, secret, 3n, 3n)
    const t2 = sigmaProve(params, secret, 3n, 5n)
    const extracted = sigmaExtractWitness(params, t1, t2)
    expect(extracted).not.toBeNull()
    expect(extracted! % params.q).toBe(secret % params.q)
  })

  it('should not extract from identical challenges', () => {
    const secret = 7n
    const t1 = sigmaProve(params, secret, 3n, 3n)
    const t2 = sigmaProve(params, secret, 3n, 3n)
    expect(sigmaExtractWitness(params, t1, t2)).toBeNull()
  })

  it('should not extract from different commitments', () => {
    const t1 = sigmaProve(params, 7n, 3n, 3n)
    const t2 = sigmaProve(params, 7n, 5n, 9n)
    expect(sigmaExtractWitness(params, t1, t2)).toBeNull()
  })
})

describe('ZeroKnowledge: Polynomial Commitments', () => {
  it('should evaluate polynomials correctly', () => {
    expect(polyEval([1, 0, 1], 3)).toBeCloseTo(10)
    expect(polyEval([3, 2, 1], 5)).toBeCloseTo(38)
  })

  it('should commit to polynomials', () => {
    const poly = [3, 2, 1] // 3 + 2x + x^2
    const commitment = kzgCommit(poly, 5)
    expect(commitment).toBeCloseTo(38)
  })

  it('should produce verifiable KZG openings', () => {
    const poly = [3, 2, 1]
    const z = 5
    const v = polyEval(poly, z)
    const quotient = kzgOpen(poly, z, v)
    expect(polyCommitmentVerify(poly, z, v, quotient)).toBe(true)
  })

  it('should handle constant polynomial', () => {
    expect(polyEval([7], 100)).toBeCloseTo(7)
  })
})

describe('ZeroKnowledge: runZeroKnowledgeTheorems', () => {
  it('should return non-empty results', () => {
    const results = runZeroKnowledgeTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 10 theorems', () => {
    const results = runZeroKnowledgeTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
  })

  it('should have all theorems pass', () => {
    const results = runZeroKnowledgeTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })
})
