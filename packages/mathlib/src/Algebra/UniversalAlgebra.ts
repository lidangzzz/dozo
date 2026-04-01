/**
 * Universal Algebra: signatures, algebras, homomorphisms, congruences,
 * quotients, free algebras, term algebras, varieties, direct products
 * Inspired by mathlib4's Algebra.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createUniversalAlgebraEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Signature', eSort(lvlSucc(lvlZero)))
  env.axiom('Algebra', eSort(lvlSucc(lvlZero)))
  env.axiom('Homomorphism', eSort(lvlSucc(lvlZero)))
  env.axiom('Congruence', eSort(lvlSucc(lvlZero)))
  env.axiom('Variety', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

/** An operation symbol with a name and arity */
export interface OperationSymbol {
  name: string
  arity: number
}

/** A signature is a collection of operation symbols */
export interface Signature {
  name: string
  operations: OperationSymbol[]
}

/** An algebra: a carrier set with concrete operations matching a signature */
export interface Algebra {
  name: string
  carrier: number[]
  operations: { name: string; arity: number; apply: (args: number[]) => number }[]
}

/** A homomorphism between two algebras */
export interface Homomorphism {
  name: string
  source: Algebra
  target: Algebra
  map: (x: number) => number
}

/** An isomorphism (bijective homomorphism) */
export interface Isomorphism extends Homomorphism {}

/** A congruence relation on an algebra (equivalence relation compatible with operations) */
export interface Congruence {
  name: string
  algebra: Algebra
  relate: (a: number, b: number) => boolean
}

/** An identity (equation) that should hold in an algebra */
export interface Identity {
  name: string
  arity: number
  check: (ops: { name: string; arity: number; apply: (args: number[]) => number }[], elements: number[]) => boolean
}

// ============================================================================
// Signature Construction
// ============================================================================

export function signature(name: string, operations: OperationSymbol[]): Signature {
  return { name, operations }
}

// Common signatures
export const groupSignature: Signature = signature('Group', [
  { name: 'mul', arity: 2 },
  { name: 'inv', arity: 1 },
  { name: 'id', arity: 0 },
])

export const ringSignature: Signature = signature('Ring', [
  { name: 'add', arity: 2 },
  { name: 'mul', arity: 2 },
  { name: 'neg', arity: 1 },
  { name: 'zero', arity: 0 },
  { name: 'one', arity: 0 },
])

export const latticeSignature: Signature = signature('Lattice', [
  { name: 'meet', arity: 2 },
  { name: 'join', arity: 2 },
])

// ============================================================================
// Algebra Construction
// ============================================================================

export function algebra(
  name: string,
  carrier: number[],
  operations: { name: string; arity: number; apply: (args: number[]) => number }[]
): Algebra {
  return { name, carrier, operations }
}

/** Build a group algebra from a multiplication table */
export function groupAlgebra(
  elements: number[],
  multiply: (a: number, b: number) => number,
  inverse: (a: number) => number,
  identity: number
): Algebra {
  return algebra('Group', elements, [
    { name: 'mul', arity: 2, apply: (args) => multiply(args[0], args[1]) },
    { name: 'inv', arity: 1, apply: (args) => inverse(args[0]) },
    { name: 'id', arity: 0, apply: () => identity },
  ])
}

/** Build a ring algebra from operations */
export function ringAlgebra(
  elements: number[],
  add: (a: number, b: number) => number,
  mul: (a: number, b: number) => number,
  neg: (a: number) => number,
  zero: number,
  one: number
): Algebra {
  return algebra('Ring', elements, [
    { name: 'add', arity: 2, apply: (args) => add(args[0], args[1]) },
    { name: 'mul', arity: 2, apply: (args) => mul(args[0], args[1]) },
    { name: 'neg', arity: 1, apply: (args) => neg(args[0]) },
    { name: 'zero', arity: 0, apply: () => zero },
    { name: 'one', arity: 0, apply: () => one },
  ])
}

/** Build a lattice algebra */
export function latticeAlgebra(
  elements: number[],
  meet: (a: number, b: number) => number,
  join: (a: number, b: number) => number
): Algebra {
  return algebra('Lattice', elements, [
    { name: 'meet', arity: 2, apply: (args) => meet(args[0], args[1]) },
    { name: 'join', arity: 2, apply: (args) => join(args[0], args[1]) },
  ])
}

// ============================================================================
// Homomorphism
// ============================================================================

export function homomorphism(
  name: string,
  source: Algebra,
  target: Algebra,
  map: (x: number) => number
): Homomorphism {
  return { name, source, target, map }
}

/** Check if a map preserves all operations (is a homomorphism) */
export function isHomomorphism(
  source: Algebra,
  target: Algebra,
  map: (x: number) => number
): boolean {
  for (const op of source.operations) {
    const targetOp = target.operations.find(o => o.name === op.name && o.arity === op.arity)
    if (!targetOp) continue

    if (op.arity === 0) {
      if (map(op.apply([])) !== targetOp.apply([])) return false
    } else if (op.arity === 1) {
      for (const a of source.carrier) {
        if (map(op.apply([a])) !== targetOp.apply([map(a)])) return false
      }
    } else if (op.arity === 2) {
      for (const a of source.carrier) {
        for (const b of source.carrier) {
          if (map(op.apply([a, b])) !== targetOp.apply([map(a), map(b)])) return false
        }
      }
    } else {
      // General arity: test all tuples from the carrier set
      const tuples = cartesianPower(source.carrier, op.arity)
      for (const tuple of tuples) {
        const srcResult = op.apply(tuple)
        const mappedTuple = tuple.map(map)
        const tgtResult = targetOp.apply(mappedTuple)
        if (map(srcResult) !== tgtResult) return false
      }
    }
  }
  return true
}

/** Generate all n-tuples from a set */
function cartesianPower(elements: number[], n: number): number[][] {
  if (n === 0) return [[]]
  const smaller = cartesianPower(elements, n - 1)
  const result: number[][] = []
  for (const tuple of smaller) {
    for (const e of elements) {
      result.push([e, ...tuple])
    }
  }
  return result
}

// ============================================================================
// Isomorphism
// ============================================================================

export function isomorphism(
  name: string,
  source: Algebra,
  target: Algebra,
  map: (x: number) => number
): Isomorphism {
  return { name, source, target, map }
}

/** Check if a map is an isomorphism (bijective homomorphism) */
export function isIsomorphism(
  source: Algebra,
  target: Algebra,
  map: (x: number) => number
): boolean {
  if (!isHomomorphism(source, target, map)) return false

  // Check injectivity
  const images = new Map<number, number>()
  for (const a of source.carrier) {
    const img = map(a)
    if (images.has(img)) return false
    images.set(img, a)
  }

  // Check surjectivity
  const imageSet = new Set(source.carrier.map(map))
  for (const b of target.carrier) {
    if (!imageSet.has(b)) return false
  }

  return true
}

// ============================================================================
// Subalgebra
// ============================================================================

export function subalgebra(name: string, parent: Algebra, subset: number[]): Algebra {
  const subsetOps = parent.operations.map(op => ({
    name: op.name,
    arity: op.arity,
    apply: op.apply,
  }))
  return algebra(name, subset, subsetOps)
}

/** Check if a subset forms a subalgebra (closed under all operations) */
export function isSubalgebra(parent: Algebra, subset: number[]): boolean {
  const subsetSet = new Set(subset)

  for (const op of parent.operations) {
    if (op.arity === 0) {
      if (!subsetSet.has(op.apply([]))) return false
    } else if (op.arity === 1) {
      for (const a of subset) {
        if (!subsetSet.has(op.apply([a]))) return false
      }
    } else if (op.arity === 2) {
      for (const a of subset) {
        for (const b of subset) {
          if (!subsetSet.has(op.apply([a, b]))) return false
        }
      }
    } else {
      const tuples = cartesianPower(subset, op.arity)
      for (const tuple of tuples) {
        if (!subsetSet.has(op.apply(tuple))) return false
      }
    }
  }

  return true
}

/** Generate the subalgebra from a set of generators */
export function generateSubalgebra(parent: Algebra, generators: number[]): number[] {
  const sub = new Set(generators)
  const carrierSet = new Set(parent.carrier)
  let changed = true

  while (changed) {
    changed = false
    for (const op of parent.operations) {
      if (op.arity === 0) {
        const val = op.apply([])
        if (carrierSet.has(val) && !sub.has(val)) {
          sub.add(val)
          changed = true
        }
      } else if (op.arity === 1) {
        for (const a of sub) {
          const val = op.apply([a])
          if (carrierSet.has(val) && !sub.has(val)) {
            sub.add(val)
            changed = true
          }
        }
      } else if (op.arity === 2) {
        const elems = [...sub]
        for (const a of elems) {
          for (const b of elems) {
            const val = op.apply([a, b])
            if (carrierSet.has(val) && !sub.has(val)) {
              sub.add(val)
              changed = true
            }
          }
        }
      }
    }
  }

  return [...sub].sort((a, b) => a - b)
}

/** Check if one algebra is a subalgebra of another */
export function subalgebraOf(sub: Algebra, parent: Algebra): boolean {
  const parentSet = new Set(parent.carrier)
  for (const a of sub.carrier) {
    if (!parentSet.has(a)) return false
  }
  return isSubalgebra(parent, sub.carrier)
}

// ============================================================================
// Congruence
// ============================================================================

export function congruence(name: string, alg: Algebra, relate: (a: number, b: number) => boolean): Congruence {
  return { name, algebra: alg, relate }
}

/** Check if a relation is a congruence on an algebra */
export function isCongruence(alg: Algebra, relation: (a: number, b: number) => boolean): boolean {
  // Reflexivity
  for (const a of alg.carrier) {
    if (!relation(a, a)) return false
  }
  // Symmetry
  for (const a of alg.carrier) {
    for (const b of alg.carrier) {
      if (relation(a, b) && !relation(b, a)) return false
    }
  }
  // Transitivity
  for (const a of alg.carrier) {
    for (const b of alg.carrier) {
      for (const c of alg.carrier) {
        if (relation(a, b) && relation(b, c) && !relation(a, c)) return false
      }
    }
  }
  // Compatibility with operations
  for (const op of alg.operations) {
    if (op.arity === 2) {
      for (const a of alg.carrier) {
        for (const b of alg.carrier) {
          for (const c of alg.carrier) {
            for (const d of alg.carrier) {
              if (relation(a, c) && relation(b, d)) {
                if (!relation(op.apply([a, b]), op.apply([c, d]))) return false
              }
            }
          }
        }
      }
    } else if (op.arity === 1) {
      for (const a of alg.carrier) {
        for (const b of alg.carrier) {
          if (relation(a, b) && !relation(op.apply([a]), op.apply([b]))) return false
        }
      }
    }
  }
  return true
}

// ============================================================================
// Quotient Algebra
// ============================================================================

export function quotientAlgebra(alg: Algebra, congruenceRel: (a: number, b: number) => boolean): Algebra {
  // Compute equivalence classes
  const classes: number[][] = []
  const assigned = new Set<number>()

  for (let i = 0; i < alg.carrier.length; i++) {
    if (assigned.has(i)) continue
    const eqClass: number[] = [alg.carrier[i]]
    assigned.add(i)

    for (let j = i + 1; j < alg.carrier.length; j++) {
      if (assigned.has(j)) continue
      if (congruenceRel(alg.carrier[i], alg.carrier[j])) {
        eqClass.push(alg.carrier[j])
        assigned.add(j)
      }
    }
    classes.push(eqClass)
  }

  // Representatives: smallest element in each class
  const representatives = classes.map(c => Math.min(...c))
  const classOf = (x: number): number => {
    for (const cls of classes) {
      if (cls.includes(x)) return Math.min(...cls)
    }
    return x
  }

  // Define operations on representatives
  const quotientOps = alg.operations.map(op => ({
    name: op.name,
    arity: op.arity,
    apply: (args: number[]) => {
      const result = op.apply(args)
      return classOf(result)
    },
  }))

  return algebra(`Quotient(${alg.name})`, representatives, quotientOps)
}

// ============================================================================
// Free Algebra
// ============================================================================

export function freeAlgebra(sig: Signature, generators: string[], maxDepth: number): Algebra {
  // Build terms up to maxDepth
  const terms = buildTerms(sig, generators, maxDepth)

  // Map terms to indices for the carrier
  const termToIndex = new Map<string, number>()
  terms.forEach((t, i) => termToIndex.set(t, i))

  // Build operations
  const operations = sig.operations.map(opSym => ({
    name: opSym.name,
    arity: opSym.arity,
    apply: (args: number[]) => {
      if (opSym.arity === 0) {
        const term = opSym.name
        const idx = termToIndex.get(term)
        return idx !== undefined ? idx : 0
      }
      const argTerms = args.map(a => terms[a])
      const term = `${opSym.name}(${argTerms.join(',')})`
      const idx = termToIndex.get(term)
      return idx !== undefined ? idx : 0
    },
  }))

  return algebra(`Free(${sig.name})`, terms.map((_, i) => i), operations)
}

/** Build term strings up to a given depth */
function buildTerms(sig: Signature, generators: string[], maxDepth: number): string[] {
  const seen = new Set<string>()
  const result: string[] = []

  // Add generators
  for (const g of generators) {
    if (!seen.has(g)) {
      seen.add(g)
      result.push(g)
    }
  }

  let current = [...result]

  for (let depth = 1; depth <= maxDepth; depth++) {
    const next: string[] = []
    for (const opSym of sig.operations) {
      if (opSym.arity === 0) {
        const term = opSym.name
        if (!seen.has(term)) {
          seen.add(term)
          result.push(term)
          next.push(term)
        }
      } else if (opSym.arity === 1) {
        for (const arg of current) {
          const term = `${opSym.name}(${arg})`
          if (!seen.has(term)) {
            seen.add(term)
            result.push(term)
            next.push(term)
          }
        }
      } else if (opSym.arity === 2) {
        for (const a of result) {
          for (const b of result) {
            const term = `${opSym.name}(${a},${b})`
            if (!seen.has(term) && term.length < 50) { // Limit term size
              seen.add(term)
              next.push(term)
            }
          }
        }
      }
    }
    current = next
  }

  return result
}

// ============================================================================
// Term Algebra
// ============================================================================

export function termAlgebra(sig: Signature, maxDepth: number): Algebra {
  // The term algebra is the free algebra with no generators
  return freeAlgebra(sig, [], maxDepth)
}

// ============================================================================
// Variety of Algebras
// ============================================================================

export interface Variety {
  name: string
  signature: Signature
  identities: Identity[]
}

export function variteyOfAlgebras(name: string, sig: Signature, identities: Identity[]): Variety {
  return { name, signature: sig, identities }
}

/** Check if an algebra satisfies a given identity */
export function satisfiesIdentity(alg: Algebra, identity: Identity): boolean {
  return identity.check(alg.operations, alg.carrier)
}

/** Check if an algebra belongs to a variety (satisfies all identities) */
export function belongsToVariety(alg: Algebra, variety: Variety): boolean {
  return variety.identities.every(id => satisfiesIdentity(alg, id))
}

// ============================================================================
// Homomorphic Image
// ============================================================================

/** Compute the image of a homomorphism */
export function homomorphicImage(h: Homomorphism): Algebra {
  const imageCarrier = [...new Set(h.source.carrier.map(h.map))]
  return algebra(`Image(${h.name})`, imageCarrier, h.target.operations)
}

// ============================================================================
// Direct Product
// ============================================================================

export function directProduct(name: string, algebras: Algebra[]): Algebra {
  if (algebras.length === 0) throw new Error('Cannot take product of empty list')

  // Carrier: cartesian product of all carriers
  let productCarrier: number[][] = [[]]
  for (const alg of algebras) {
    const newCarrier: number[][] = []
    for (const tuple of productCarrier) {
      for (const elem of alg.carrier) {
        newCarrier.push([...tuple, elem])
      }
    }
    productCarrier = newCarrier
  }

  // Encode tuples as single numbers for simplicity (use index)
  const tupleToIndex = new Map<string, number>()
  productCarrier.forEach((t, i) => tupleToIndex.set(JSON.stringify(t), i))

  // Build operations
  const firstAlg = algebras[0]
  const operations = firstAlg.operations.map((op, opIdx) => {
    return {
      name: op.name,
      arity: op.arity,
      apply: (args: number[]) => {
        // args are indices into productCarrier
        const argTuples = args.map(i => productCarrier[i])
        const resultTuple: number[] = []

        for (let k = 0; k < algebras.length; k++) {
          const alg = algebras[k]
          const algOp = alg.operations[opIdx]
          if (!algOp) { resultTuple.push(0); continue }
          const componentArgs = argTuples.map(t => t[k])
          resultTuple.push(algOp.apply(componentArgs))
        }

        return tupleToIndex.get(JSON.stringify(resultTuple)) ?? 0
      },
    }
  })

  return algebra(name, productCarrier.map((_, i) => i), operations)
}

// ============================================================================
// Simple Algebra
// ============================================================================

/** An algebra is simple if its only congruences are the trivial ones */
export function isSimple(alg: Algebra): boolean {
  const n = alg.carrier.length

  // Check all possible equivalence relations
  // For efficiency, we only check partitions
  if (n <= 1) return true

  // Try to find a non-trivial congruence
  const partitions = generatePartitions(alg.carrier)

  for (const partition of partitions) {
    // Skip trivial partitions (all separate, all together)
    if (partition.length === n) continue // All separate (trivial)
    if (partition.length === 1) continue // All together (trivial)

    // Build relation from partition
    const relate = (a: number, b: number): boolean => {
      for (const cls of partition) {
        if (cls.includes(a) && cls.includes(b)) return true
      }
      return false
    }

    if (isCongruence(alg, relate)) {
      return false // Found a non-trivial congruence
    }
  }

  return true
}

/** Generate all partitions of a set (up to a reasonable size) */
function generatePartitions(elements: number[]): number[][][] {
  if (elements.length === 0) return [[]]
  if (elements.length > 6) {
    // Too many elements; just check a few common partitions
    return [
      [elements], // All together
      elements.map(e => [e]), // All separate
    ]
  }

  const result: number[][][] = []
  const first = elements[0]
  const rest = elements.slice(1)
  const subPartitions = generatePartitions(rest)

  for (const sub of subPartitions) {
    // Option 1: first in its own block
    result.push([[first], ...sub])

    // Option 2: add first to each existing block
    for (let i = 0; i < sub.length; i++) {
      const newPartition = sub.map((block, j) =>
        j === i ? [first, ...block] : [...block]
      )
      result.push(newPartition)
    }
  }

  return result
}

// ============================================================================
// Pre-built Identity Checks
// ============================================================================

/** Associativity identity for a named binary operation */
export function associativityIdentity(opName: string): Identity {
  return {
    name: `${opName}_associative`,
    arity: 3,
    check: (ops, elements) => {
      const op = ops.find(o => o.name === opName && o.arity === 2)
      if (!op) return false
      for (const a of elements) {
        for (const b of elements) {
          for (const c of elements) {
            if (op.apply([op.apply([a, b]), c]) !== op.apply([a, op.apply([b, c])])) return false
          }
        }
      }
      return true
    },
  }
}

/** Commutativity identity for a named binary operation */
export function commutativityIdentity(opName: string): Identity {
  return {
    name: `${opName}_commutative`,
    arity: 2,
    check: (ops, elements) => {
      const op = ops.find(o => o.name === opName && o.arity === 2)
      if (!op) return false
      for (const a of elements) {
        for (const b of elements) {
          if (op.apply([a, b]) !== op.apply([b, a])) return false
        }
      }
      return true
    },
  }
}

/** Idempotency identity for a named binary operation */
export function idempotencyIdentity(opName: string): Identity {
  return {
    name: `${opName}_idempotent`,
    arity: 1,
    check: (ops, elements) => {
      const op = ops.find(o => o.name === opName && o.arity === 2)
      if (!op) return false
      for (const a of elements) {
        if (op.apply([a, a]) !== a) return false
      }
      return true
    },
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runUniversalAlgebraTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Signature construction
  const gSig = signature('MyGroup', [
    { name: 'mul', arity: 2 },
    { name: 'inv', arity: 1 },
    { name: 'id', arity: 0 },
  ])
  results.push({ name: 'signature_creation', result: gSig.operations.length === 3 })

  // 2. Z/3Z as a group algebra
  const z3g = groupAlgebra(
    [0, 1, 2],
    (a, b) => (a + b) % 3,
    (a) => (3 - a) % 3,
    0
  )
  results.push({ name: 'algebra_creation', result: z3g.carrier.length === 3 })

  // 3. Identity map is a homomorphism
  const h = homomorphism('id', z3g, z3g, (x) => x)
  results.push({
    name: 'identity_homomorphism',
    result: isHomomorphism(h.source, h.target, h.map),
  })

  // 4. Automorphism of Z/3Z: x -> 2x mod 3
  results.push({
    name: 'z3_automorphism',
    result: isIsomorphism(z3g, z3g, (x) => (2 * x) % 3),
  })

  // 5. Isomorphism between Z/3Z and itself
  const iso = isomorphism('z3_iso', z3g, z3g, (x) => (2 * x) % 3)
  results.push({
    name: 'isomorphism_check',
    result: isIsomorphism(iso.source, iso.target, iso.map),
  })

  // 6. Subalgebra of Z/6Z
  const z6g = groupAlgebra(
    [0, 1, 2, 3, 4, 5],
    (a, b) => (a + b) % 6,
    (a) => (6 - a) % 6,
    0
  )
  results.push({
    name: 'is_subalgebra_024',
    result: isSubalgebra(z6g, [0, 2, 4]),
  })
  results.push({
    name: 'not_subalgebra_01',
    result: !isSubalgebra(z6g, [0, 1]), // 1+1=2 not in {0,1}
  })

  // 7. Generate subalgebra from {2} in Z/6Z
  const sub = generateSubalgebra(z6g, [2])
  results.push({
    name: 'generate_subalgebra_2',
    result: sub.length === 3 && sub.includes(0) && sub.includes(2) && sub.includes(4),
  })

  // 8. SubalgebraOf check
  const subAlg = subalgebra('sub024', z6g, [0, 2, 4])
  results.push({
    name: 'subalgebra_of',
    result: subalgebraOf(subAlg, z6g),
  })

  // 9. Congruence: equality is always a congruence
  results.push({
    name: 'equality_is_congruence',
    result: isCongruence(z3g, (a, b) => a === b),
  })

  // 10. Quotient algebra
  const z6mod2 = quotientAlgebra(z6g, (a, b) => a % 2 === b % 2)
  results.push({
    name: 'quotient_z6_mod2',
    result: z6mod2.carrier.length === 2, // Two classes: {0,2,4} and {1,3,5}
  })

  // 11. Free algebra on one generator
  const freeG = freeAlgebra(groupSignature, ['x'], 2)
  results.push({
    name: 'free_algebra_has_elements',
    result: freeG.carrier.length > 0,
  })

  // 12. Term algebra (use groupSignature which has nullary op 'id')
  const termG = termAlgebra(groupSignature, 2)
  results.push({
    name: 'term_algebra_has_elements',
    result: termG.carrier.length > 0,
  })

  // 13. Variety of semigroups (associative binary operations)
  const semigroupVariety = variteyOfAlgebras('Semigroups', groupSignature, [
    associativityIdentity('mul'),
  ])

  // Check Z/3Z addition satisfies associativity
  const z3add = groupAlgebra(
    [0, 1, 2],
    (a, b) => (a + b) % 3,
    (a) => (3 - a) % 3,
    0
  )
  results.push({
    name: 'satisfies_associativity',
    result: satisfiesIdentity(z3add, associativityIdentity('mul')),
  })
  results.push({
    name: 'belongs_to_semigroup_variety',
    result: belongsToVariety(z3add, semigroupVariety),
  })

  // 14. Homomorphic image
  const constHom = homomorphism('const', z3g, z3g, (_x) => 0)
  const img = homomorphicImage(constHom)
  results.push({
    name: 'homomorphic_image',
    result: img.carrier.length === 1 && img.carrier[0] === 0,
  })

  // 15. Direct product Z/2Z x Z/3Z
  const z2g = groupAlgebra(
    [0, 1],
    (a, b) => (a + b) % 2,
    (a) => (2 - a) % 2,
    0
  )
  const prod = directProduct('Z2xZ3', [z2g, z3g])
  results.push({
    name: 'direct_product_size',
    result: prod.carrier.length === 6, // 2 * 3 = 6
  })

  // 16. Boolean algebra {0,1} is a lattice
  const boolLattice = latticeAlgebra([0, 1], (a, b) => a & b, (a, b) => a | b)
  results.push({
    name: 'boolean_lattice_satisfies_idempotent_meet',
    result: satisfiesIdentity(boolLattice, idempotencyIdentity('meet')),
  })
  results.push({
    name: 'boolean_lattice_satisfies_idempotent_join',
    result: satisfiesIdentity(boolLattice, idempotencyIdentity('join')),
  })
  results.push({
    name: 'boolean_lattice_satisfies_commutative_meet',
    result: satisfiesIdentity(boolLattice, commutativityIdentity('meet')),
  })

  // 17. Simple algebra check: Z/pZ is simple as an additive group for prime p
  const z5g = groupAlgebra(
    [0, 1, 2, 3, 4],
    (a, b) => (a + b) % 5,
    (a) => (5 - a) % 5,
    0
  )
  results.push({
    name: 'z5_is_simple',
    result: isSimple(z5g),
  })

  // 18. Z/4Z is not simple (has subgroup {0,2})
  const z4g = groupAlgebra(
    [0, 1, 2, 3],
    (a, b) => (a + b) % 4,
    (a) => (4 - a) % 4,
    0
  )
  results.push({
    name: 'z4_not_simple',
    result: !isSimple(z4g),
  })

  return results
}
