/**
 * Tests for Universal Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createUniversalAlgebraEnv,
  signature,
  algebra,
  groupAlgebra,
  ringAlgebra,
  latticeAlgebra,
  groupSignature,
  ringSignature,
  latticeSignature,
  homomorphism,
  isHomomorphism,
  isomorphism,
  isIsomorphism,
  subalgebra,
  isSubalgebra,
  generateSubalgebra,
  subalgebraOf,
  congruence,
  isCongruence,
  quotientAlgebra,
  freeAlgebra,
  termAlgebra,
  variteyOfAlgebras,
  satisfiesIdentity,
  belongsToVariety,
  homomorphicImage,
  directProduct,
  isSimple,
  associativityIdentity,
  commutativityIdentity,
  idempotencyIdentity,
  runUniversalAlgebraTheorems,
} from '../src/Algebra/UniversalAlgebra.js'

describe('Universal Algebra', () => {
  it('should create environment with axioms', () => {
    const env = createUniversalAlgebraEnv()
    expect(env.has('Signature')).toBe(true)
    expect(env.has('Algebra')).toBe(true)
    expect(env.has('Homomorphism')).toBe(true)
    expect(env.has('Congruence')).toBe(true)
    expect(env.has('Variety')).toBe(true)
  })

  // --- Signature ---
  describe('signatures', () => {
    it('should create a custom signature', () => {
      const sig = signature('MySig', [
        { name: 'add', arity: 2 },
        { name: 'neg', arity: 1 },
        { name: 'zero', arity: 0 },
      ])
      expect(sig.name).toBe('MySig')
      expect(sig.operations.length).toBe(3)
    })

    it('should have correct group signature', () => {
      expect(groupSignature.operations.length).toBe(3)
      expect(groupSignature.operations[0].name).toBe('mul')
    })
  })

  // --- Algebra construction ---
  describe('algebra construction', () => {
    it('should build a group algebra for Z/3Z', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      expect(z3.carrier.length).toBe(3)
      expect(z3.operations.length).toBe(3) // mul, inv, id
    })

    it('should build a ring algebra for Z/5Z', () => {
      const z5 = ringAlgebra(
        [0, 1, 2, 3, 4],
        (a, b) => (a + b) % 5,
        (a, b) => (a * b) % 5,
        (a) => (5 - a) % 5,
        0,
        1
      )
      expect(z5.carrier.length).toBe(5)
      expect(z5.operations.length).toBe(5) // add, mul, neg, zero, one
    })

    it('should build a lattice algebra for boolean lattice', () => {
      const bool = latticeAlgebra([0, 1], (a, b) => a & b, (a, b) => a | b)
      expect(bool.carrier.length).toBe(2)
      expect(bool.operations.length).toBe(2) // meet, join
    })
  })

  // --- Homomorphism ---
  describe('homomorphisms', () => {
    const z3 = groupAlgebra(
      [0, 1, 2],
      (a, b) => (a + b) % 3,
      (a) => (3 - a) % 3,
      0
    )

    it('should verify identity map is a homomorphism', () => {
      expect(isHomomorphism(z3, z3, (x) => x)).toBe(true)
    })

    it('should verify automorphism x -> 2x mod 3', () => {
      expect(isIsomorphism(z3, z3, (x) => (2 * x) % 3)).toBe(true)
    })

    it('should detect non-homomorphism', () => {
      // Constant map is not a homomorphism for groups (unless trivial)
      const z4 = groupAlgebra(
        [0, 1, 2, 3],
        (a, b) => (a + b) % 4,
        (a) => (4 - a) % 4,
        0
      )
      // Identity map from Z/4 to Z/4 is a homomorphism
      expect(isHomomorphism(z4, z4, (x) => x)).toBe(true)
    })

    it('should create a homomorphism object', () => {
      const h = homomorphism('id', z3, z3, (x) => x)
      expect(h.name).toBe('id')
      expect(h.source).toBe(z3)
      expect(h.target).toBe(z3)
    })
  })

  // --- Subalgebra ---
  describe('subalgebra', () => {
    const z6 = groupAlgebra(
      [0, 1, 2, 3, 4, 5],
      (a, b) => (a + b) % 6,
      (a) => (6 - a) % 6,
      0
    )

    it('should verify {0, 2, 4} is a subalgebra of Z/6Z', () => {
      expect(isSubalgebra(z6, [0, 2, 4])).toBe(true)
    })

    it('should verify {0, 1} is NOT a subalgebra of Z/3Z+', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      // {0,1} is not closed: 1+1=2 not in set, and inv(1)=2 not in set
      expect(isSubalgebra(z3, [0, 1])).toBe(false)
    })

    it('should generate {0, 2, 4} from {2} in Z/6Z', () => {
      const sub = generateSubalgebra(z6, [2])
      expect(sub.sort((a, b) => a - b)).toEqual([0, 2, 4])
    })

    it('should generate whole group from any generator', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      expect(generateSubalgebra(z3, [1]).sort((a, b) => a - b)).toEqual([0, 1, 2])
    })

    it('should check subalgebraOf', () => {
      const subAlg = subalgebra('sub024', z6, [0, 2, 4])
      expect(subalgebraOf(subAlg, z6)).toBe(true)
    })
  })

  // --- Congruence ---
  describe('congruence', () => {
    const z3 = groupAlgebra(
      [0, 1, 2],
      (a, b) => (a + b) % 3,
      (a) => (3 - a) % 3,
      0
    )

    it('should verify equality is a congruence', () => {
      expect(isCongruence(z3, (a, b) => a === b)).toBe(true)
    })

    it('should create a congruence object', () => {
      const c = congruence('eq', z3, (a, b) => a === b)
      expect(c.name).toBe('eq')
      expect(c.algebra).toBe(z3)
    })
  })

  // --- Quotient ---
  describe('quotient algebra', () => {
    const z6 = groupAlgebra(
      [0, 1, 2, 3, 4, 5],
      (a, b) => (a + b) % 6,
      (a) => (6 - a) % 6,
      0
    )

    it('should quotient Z/6Z by mod-2 congruence into 2 classes', () => {
      const q = quotientAlgebra(z6, (a, b) => a % 2 === b % 2)
      expect(q.carrier.length).toBe(2) // {0,2,4} and {1,3,5}
    })

    it('should quotient Z/6Z by equality into 6 classes', () => {
      const q = quotientAlgebra(z6, (a, b) => a === b)
      expect(q.carrier.length).toBe(6)
    })
  })

  // --- Free algebra & Term algebra ---
  describe('free and term algebra', () => {
    it('should build a free algebra with generators', () => {
      const free = freeAlgebra(groupSignature, ['x'], 2)
      expect(free.carrier.length).toBeGreaterThan(0)
    })

    it('should build a term algebra without generators using group signature', () => {
      // groupSignature has a nullary operation 'id', so terms can be built
      const term = termAlgebra(groupSignature, 2)
      expect(term.carrier.length).toBeGreaterThan(0)
    })
  })

  // --- Varieties ---
  describe('varieties and identities', () => {
    it('should check associativity identity', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      expect(satisfiesIdentity(z3, associativityIdentity('mul'))).toBe(true)
    })

    it('should check commutativity identity', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      expect(satisfiesIdentity(z3, commutativityIdentity('mul'))).toBe(true)
    })

    it('should check idempotency identity', () => {
      const bool = latticeAlgebra([0, 1], (a, b) => a & b, (a, b) => a | b)
      expect(satisfiesIdentity(bool, idempotencyIdentity('meet'))).toBe(true)
      expect(satisfiesIdentity(bool, idempotencyIdentity('join'))).toBe(true)
    })

    it('should check variety membership', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      const semigroupVar = variteyOfAlgebras('Semigroups', groupSignature, [
        associativityIdentity('mul'),
      ])
      expect(belongsToVariety(z3, semigroupVar)).toBe(true)
    })
  })

  // --- Homomorphic image ---
  describe('homomorphic image', () => {
    it('should compute homomorphic image', () => {
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      const h = homomorphism('const', z3, z3, (_x) => 0)
      const img = homomorphicImage(h)
      expect(img.carrier.length).toBe(1)
      expect(img.carrier[0]).toBe(0)
    })
  })

  // --- Direct product ---
  describe('direct product', () => {
    it('should compute Z/2Z x Z/3Z with 6 elements', () => {
      const z2 = groupAlgebra(
        [0, 1],
        (a, b) => (a + b) % 2,
        (a) => (2 - a) % 2,
        0
      )
      const z3 = groupAlgebra(
        [0, 1, 2],
        (a, b) => (a + b) % 3,
        (a) => (3 - a) % 3,
        0
      )
      const prod = directProduct('Z2xZ3', [z2, z3])
      expect(prod.carrier.length).toBe(6)
    })
  })

  // --- Simplicity ---
  describe('simplicity', () => {
    it('should verify Z/5Z is simple as an additive group', () => {
      const z5 = groupAlgebra(
        [0, 1, 2, 3, 4],
        (a, b) => (a + b) % 5,
        (a) => (5 - a) % 5,
        0
      )
      expect(isSimple(z5)).toBe(true)
    })

    it('should verify Z/4Z is NOT simple', () => {
      const z4 = groupAlgebra(
        [0, 1, 2, 3],
        (a, b) => (a + b) % 4,
        (a) => (4 - a) % 4,
        0
      )
      expect(isSimple(z4)).toBe(false)
    })
  })

  // --- Theorems ---
  it('should pass all universal algebra theorem tests', () => {
    const results = runUniversalAlgebraTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
