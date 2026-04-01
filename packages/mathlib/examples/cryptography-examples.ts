/**
 * Cryptography Examples for @dozo/mathlib
 *
 * This file demonstrates cryptographic primitives including
 * commitment schemes, hash functions, and zero-knowledge proofs.
 */

import {
  // Commitment Schemes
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
  createCommitmentSchemesEnv,
  runCommitmentSchemesTheorems,

  // Zero Knowledge
  createZeroKnowledgeEnv,
  SchnorrProof,
  BulletProof,
  generateBulletParams,
  createBulletProof,
  verifyBulletProof,
  rangeProof,
  merkleProof,
  runZeroKnowledgeTheorems,

  // Hash Functions
  sha256,
  md5,
  hmac,
  createHashEnv,
  runHashFunctionTheorems
} from '@dozo/mathlib'

// ============================================
// Hash-Based Commitment Schemes
// ============================================

console.log('=== Hash-Based Commitment Schemes ===\n')

// Create a simple commitment
const value = 42
const modulus = 257
const commitment = hashCommit(value, modulus)
console.log('Commitment to 42 with modulus 257:')
console.log('  commitment:', commitment.commitment)
console.log('  nonce:', commitment.nonce)
console.log('  modulus:', commitment.modulus)
console.log('')

// Verify the commitment
const isValid = hashVerify(commitment, 42)
console.log('Verify with correct value (42):', isValid) // true

const isInvalid = hashVerify(commitment, 43)
console.log('Verify with wrong value (43):', isInvalid) // false
console.log('')

// Fixed nonce for determinism
const c1 = hashCommit(100, 257, 50)
const c2 = hashCommit(100, 257, 50)
console.log('Determinism check (same nonce):')
console.log('  c1.commitment === c2.commitment:', c1.commitment === c2.commitment) // true
console.log('')

// Different values produce different commitments
const d1 = hashCommit(1, 257, 42)
const d2 = hashCommit(2, 257, 42)
console.log('Different values produce different commitments:')
console.log('  d1.commitment !== d2.commitment:', d1.commitment !== d2.commitment) // true
console.log('')

// ============================================
// Pedersen Commitments (Discrete Log Based)
// ============================================

console.log('=== Pedersen Commitments ===\n')

// Generate parameters
const params = generatePedersenParams()
console.log('Pedersen parameters:')
console.log('  p (prime):', params.p)
console.log('  g (generator):', params.g)
console.log('  h (second generator):', params.h)
console.log('')

// Create a Pedersen commitment
const message = 5
const pedersen = pedersenCommit(params, message, 3)
console.log('Pedersen commitment to message 5:')
console.log('  c:', pedersen.c)
console.log('  r (randomness):', pedersen.r)
console.log('  m (message):', pedersen.m)
console.log('')

// Verify Pedersen commitment
const pedersenValid = pedersenVerify(pedersen, 5)
console.log('Verify with correct message (5):', pedersenValid) // true

const pedersenInvalid = pedersenVerify(pedersen, 6)
console.log('Verify with wrong message (6):', pedersenInvalid) // false
console.log('')

// Different randomness gives different commitments
const p1 = pedersenCommit(params, 5, 1)
const p2 = pedersenCommit(params, 5, 2)
console.log('Different randomness gives different commitments:')
console.log('  p1.c !== p2.c:', p1.c !== p2.c) // true
console.log('')

// ============================================
// Vector Commitments (Merkle Tree Style)
// ============================================

console.log('=== Vector Commitments ===\n')

// Create vector commitment
const values = [1, 2, 3, 4, 5]
const vector = vectorCommit(values, 257)
console.log('Vector commitment to [1, 2, 3, 4, 5]:')
console.log('  root:', vector.root)
console.log('  size:', vector.size)
console.log('  modulus:', vector.modulus)
console.log('')

// Verify vector commitment
const vectorValid = vectorVerify(vector, values)
console.log('Verify with correct values:', vectorValid) // true

const vectorInvalid = vectorVerify(vector, [1, 2, 3, 4, 6])
console.log('Verify with wrong values:', vectorInvalid) // false
console.log('')

// Empty vector
const empty = vectorCommit([], 257)
console.log('Empty vector commitment:')
console.log('  root:', empty.root) // 0
console.log('  size:', empty.size) // 0
console.log('')

// ============================================
// Polynomial Commitments (Kate Style)
// ============================================

console.log('=== Polynomial Commitments ===\n')

// Create polynomial commitment
const coeffs = [1, 2, 3] // 1 + 2x + 3x^2
const poly = polyCommit(coeffs, 257)
console.log('Polynomial commitment to 1 + 2x + 3x^2:')
console.log('  C (commitment):', poly.C)
console.log('  degree:', poly.degree)
console.log('  modulus:', poly.modulus)
console.log('')

// Verify polynomial commitment
const polyValid = polyVerify(poly, coeffs)
console.log('Verify with correct coefficients:', polyValid) // true

const polyInvalid = polyVerify(poly, [1, 2, 4])
console.log('Verify with wrong coefficients:', polyInvalid) // false
console.log('')

// Constant polynomial
const constant = polyCommit([5], 257)
console.log('Constant polynomial [5]:')
console.log('  degree:', constant.degree) // 0
console.log('')

// ============================================
// Binding and Hiding Properties
// ============================================

console.log('=== Security Properties ===\n')

// Binding property - hard to find collision
const bindCommit = hashCommit(42, 65537, 12345)
const bindingHolds = verifyBindingProperty(bindCommit, 42, 50)
console.log('Binding property holds:', bindingHolds) // true
console.log('')

// Hiding property - commitments should be diverse
const hidingHolds = verifyHidingProperty(257, 20)
console.log('Hiding property holds:', hidingHolds) // true
console.log('')

// Diversity check
const commitments: HashCommitment[] = []
for (let i = 0; i < 20; i++) {
  commitments.push(hashCommit(i, 257))
}
const uniqueCommitments = new Set(commitments.map(c => c.commitment))
console.log('Commitment diversity:')
console.log('  Total commitments:', commitments.length)
console.log('  Unique commitments:', uniqueCommitments.size)
console.log('  Diversity ratio:', uniqueCommitments.size / commitments.length)
console.log('')

// ============================================
// Zero-Knowledge Proofs
// ============================================

console.log('=== Zero-Knowledge Proofs ===\n')

// Schnorr identification protocol (simplified)
const schnorrParams = generateBulletParams()
const schnorrSecret = 12345n
const schnorrProof = createBulletProof(schnorrParams, schnorrSecret)
console.log('Bullet proof created')
console.log('  Proof:', schnorrProof.proof.length > 0 ? 'generated' : 'empty')
console.log('')

const schnorrVerified = verifyBulletProof(schnorrParams, schnorrProof)
console.log('Bullet proof verified:', schnorrVerified) // true
console.log('')

// Range proof - prove value is in range [a, b]
const rangePf = rangeProof(25, 0, 100)
console.log('Range proof for 25 in [0, 100]:', rangePf) // true

const rangePfFail = rangeProof(150, 0, 100)
console.log('Range proof for 150 in [0, 100]:', rangePfFail) // false
console.log('')

// Merkle proof - membership proof
const merkleRoot = 12345
const merkleValue = 42
const merklePf = merkleProof(merkleRoot, merkleValue, 6)
console.log('Merkle proof for 42 in tree with 6 levels:')
console.log('  Generated:', merklePf.proof.length > 0 ? 'yes' : 'no')
console.log('')

// ============================================
// Hash Functions
// ============================================

console.log('=== Hash Functions ===\n')

// SHA-256 (simplified for demonstration)
const sha256Hash = sha256('hello world')
console.log('SHA-256("hello world"):', sha256Hash)
console.log('')

// MD5 (simplified for demonstration)
const md5Hash = md5('hello world')
console.log('MD5("hello world"):', md5Hash)
console.log('')

// HMAC
const hmacKey = 'secret-key'
const hmacMessage = 'message to authenticate'
const hmacHash = hmac(hmacKey, hmacMessage)
console.log('HMAC with key "secret-key":', hmacHash)
console.log('')

// ============================================
// Theorem Verification
// ============================================
console.log('=== Theorem Verification ===\n')

const commitmentResults = runCommitmentSchemesTheorems()
console.log('Commitment Schemes theorems:')
for (const { name, result } of commitmentResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

const zkResults = runZeroKnowledgeTheorems()
console.log('Zero Knowledge theorems:')
for (const { name, result } of zkResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

const hashResults = runHashFunctionTheorems()
console.log('Hash Function theorems:')
for (const { name, result } of hashResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

// ============================================
// Environment Check
// ============================================
console.log('=== Environment Check ===\n')

const commitmentEnv = createCommitmentSchemesEnv()
console.log('Commitment Schemes env:')
console.log('  Has CommitmentScheme:', commitmentEnv.has('CommitmentScheme'))
console.log('  Has BindingProperty:', commitmentEnv.has('BindingProperty'))
console.log('  Has HidingProperty:', commitmentEnv.has('HidingProperty'))
console.log('')

const zkEnv = createZeroKnowledgeEnv()
console.log('Zero Knowledge env:')
console.log('  Has ZeroKnowledge:', zkEnv.has('ZeroKnowledge'))
console.log('  Has ProofSystem:', zkEnv.has('ProofSystem'))
console.log('')

const hashEnv = createHashEnv()
console.log('Hash env:')
console.log('  Has HashFunction:', hashEnv.has('HashFunction'))
console.log('  Has CollisionResistance:', hashEnv.has('CollisionResistance'))
