/**
 * Type Theory Advanced: Dependent types, universes, induction principles
 * Inspired by mathlib4's Logic.TypeTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
  Level,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createTypeTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Type', eSort(lvlSucc(lvlZero)))
  env.axiom('DependentType', eSort(lvlSucc(lvlZero)))
  env.axiom('Universe', eSort(lvlSucc(lvlZero)))
  env.axiom('Induction', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Universe Levels
// ============================================================================

/**
 * Universe level expressions
 */
export type UniverseLevel =
  | { tag: 'zero' }
  | { tag: 'succ'; pred: UniverseLevel }
  | { tag: 'max'; left: UniverseLevel; right: UniverseLevel }
  | { tag: 'imax'; left: UniverseLevel; right: UniverseLevel }
  | { tag: 'param'; name: string }

export const U0: UniverseLevel = { tag: 'zero' }
export const U1: UniverseLevel = { tag: 'succ', pred: U0 }
export const U2: UniverseLevel = { tag: 'succ', pred: U1 }

export function succ(u: UniverseLevel): UniverseLevel {
  return { tag: 'succ', pred: u }
}

export function max(u1: UniverseLevel, u2: UniverseLevel): UniverseLevel {
  return { tag: 'max', left: u1, right: u2 }
}

export function imax(u1: UniverseLevel, u2: UniverseLevel): UniverseLevel {
  return { tag: 'imax', left: u1, right: u2 }
}

/**
 * Check if universe level is zero
 */
export function isZero(u: UniverseLevel): boolean {
  return u.tag === 'zero'
}

/**
 * Compute the "height" of a universe level
 */
export function universeHeight(u: UniverseLevel): number {
  switch (u.tag) {
    case 'zero': return 0
    case 'succ': return 1 + universeHeight(u.pred)
    case 'max': return Math.max(universeHeight(u.left), universeHeight(u.right))
    case 'imax': return Math.max(universeHeight(u.left), universeHeight(u.right))
    case 'param': return 0
  }
}

/**
 * Compare universe levels (partial order)
 */
export function compareUniverses(u1: UniverseLevel, u2: UniverseLevel): -1 | 0 | 1 | undefined {
  const h1 = universeHeight(u1)
  const h2 = universeHeight(u2)

  if (h1 < h2) return -1
  if (h1 > h2) return 1

  // Same height - need more detailed comparison
  if (JSON.stringify(u1) === JSON.stringify(u2)) return 0

  return undefined // Not comparable
}

// ============================================================================
// Type Expressions
// ============================================================================

/**
 * Simple type expressions for dependent type theory
 */
export type TypeExpr =
  | { tag: 'type'; level: UniverseLevel }
  | { tag: 'var'; name: string }
  | { tag: 'pi'; name: string; dom: TypeExpr; codom: TypeExpr }
  | { tag: 'sigma'; name: string; fst: TypeExpr; snd: TypeExpr }
  | { tag: 'app'; fn: TypeExpr; arg: TypeExpr }
  | { tag: 'lambda'; name: string; dom: TypeExpr; body: TypeExpr }
  | { tag: 'pair'; fst: TypeExpr; snd: TypeExpr }
  | { tag: 'fst'; pair: TypeExpr }
  | { tag: 'snd'; pair: TypeExpr }

/**
 * Type Universe(u) = Type at level u
 */
export function TypeUniverse(u: UniverseLevel): TypeExpr {
  return { tag: 'type', level: u }
}

/**
 * Dependent function type (Pi-type): (x : A) → B(x)
 */
export function piType(name: string, dom: TypeExpr, codom: TypeExpr): TypeExpr {
  return { tag: 'pi', name, dom, codom }
}

/**
 * Dependent pair type (Sigma-type): Σ(x : A), B(x)
 */
export function sigmaType(name: string, fst: TypeExpr, snd: TypeExpr): TypeExpr {
  return { tag: 'sigma', name, fst, snd }
}

/**
 * Simple function type: A → B
 */
export function functionType(dom: TypeExpr, codom: TypeExpr): TypeExpr {
  return piType('_', dom, codom)
}

/**
 * Product type: A × B
 */
export function productType(fst: TypeExpr, snd: TypeExpr): TypeExpr {
  return sigmaType('_', fst, snd)
}

// ============================================================================
// Natural Numbers
// ============================================================================

/**
 * Peano natural number type and terms
 */
export interface NatType {
  zero: TypeExpr
  succ: (n: TypeExpr) => TypeExpr
  nat: TypeExpr
}

export const NAT: TypeExpr = { tag: 'var', name: 'Nat' }
export const ZERO: TypeExpr = { tag: 'var', name: '0' }
export const SUCC: TypeExpr = { tag: 'var', name: 'S' }

/**
 * Natural number induction principle
 * Π(P : Nat → Type),
 *   P(0) →
 *   (Π(n : Nat), P(n) → P(S(n))) →
 *   Π(n : Nat), P(n)
 */
export function natInductionType(): TypeExpr {
  // Simplified representation of the induction type
  return {
    tag: 'pi',
    name: 'P',
    dom: functionType(NAT, TypeUniverse(U0)),
    codom: {
      tag: 'pi',
      name: '_',
      dom: {
        tag: 'pi',
        name: 'base',
        dom: { tag: 'app', fn: { tag: 'var', name: 'P' }, arg: ZERO },
        codom: {
          tag: 'pi',
          name: 'step',
          dom: {
            tag: 'pi',
            name: 'n',
            dom: NAT,
            codom: {
              tag: 'pi',
              name: 'ih',
              dom: { tag: 'app', fn: { tag: 'var', name: 'P' }, arg: { tag: 'var', name: 'n' } },
              codom: {
                tag: 'app',
                fn: { tag: 'var', name: 'P' },
                arg: { tag: 'app', fn: SUCC, arg: { tag: 'var', name: 'n' } }
              }
            }
          },
          codom: {
            tag: 'pi',
            name: 'n',
            dom: NAT,
            codom: { tag: 'app', fn: { tag: 'var', name: 'P' }, arg: { tag: 'var', name: 'n' } }
          }
        }
      }
    }
  }
}

/**
 * Compute with natural numbers
 */
export function computeNatRecursion<P>(
  base: P,
  step: (n: number, ih: P) => P,
  n: number
): P {
  let result = base
  for (let i = 0; i < n; i++) {
    result = step(i, result)
  }
  return result
}

// ============================================================================
// Identity Type
// ============================================================================

/**
 * Identity type: x = y : A
 */
export function identityType(A: TypeExpr, x: TypeExpr, y: TypeExpr): TypeExpr {
  // Simplified representation
  return {
    tag: 'app',
    fn: {
      tag: 'app',
      fn: {
        tag: 'app',
        fn: { tag: 'var', name: 'Eq' },
        arg: A
      },
      arg: x
    },
    arg: y
  }
}

/**
 * Reflexivity: refl : x = x
 */
export const REFL: TypeExpr = { tag: 'var', name: 'refl' }

/**
 * J eliminator for identity type (path induction)
 */
export function jEliminatorType(): TypeExpr {
  // J : Π(A : Type) (x : A) (P : Π(y : A), x = y → Type),
  //       P(x, refl) → Π(y : A) (p : x = y), P(y, p)
  return {
    tag: 'pi',
    name: 'A',
    dom: TypeUniverse(U0),
    codom: {
      tag: 'pi',
      name: 'x',
      dom: { tag: 'var', name: 'A' },
      codom: {
        tag: 'pi',
        name: 'P',
        dom: {
          tag: 'pi',
          name: 'y',
          dom: { tag: 'var', name: 'A' },
          codom: functionType(
            identityType({ tag: 'var', name: 'A' }, { tag: 'var', name: 'x' }, { tag: 'var', name: 'y' }),
            TypeUniverse(U0)
          )
        },
        codom: {
          tag: 'pi',
          name: 'base',
          dom: { tag: 'app', fn: { tag: 'app', fn: { tag: 'var', name: 'P' }, arg: { tag: 'var', name: 'x' } }, arg: REFL },
          codom: {
            tag: 'pi',
            name: 'y',
            dom: { tag: 'var', name: 'A' },
            codom: {
              tag: 'pi',
              name: 'p',
              dom: identityType({ tag: 'var', name: 'A' }, { tag: 'var', name: 'x' }, { tag: 'var', name: 'y' }),
              codom: { tag: 'app', fn: { tag: 'app', fn: { tag: 'var', name: 'P' }, arg: { tag: 'var', name: 'y' } }, arg: { tag: 'var', name: 'p' } }
            }
          }
        }
      }
    }
  }
}

// ============================================================================
// Propositions as Types
// ============================================================================

/**
 * Empty type (False)
 */
export const EMPTY: TypeExpr = { tag: 'var', name: 'Empty' }

/**
 * Unit type (True)
 */
export const UNIT: TypeExpr = { tag: 'var', name: 'Unit' }
export const STAR: TypeExpr = { tag: 'var', name: 'star' }

/**
 * Sum type (Disjunction): A ⊕ B
 */
export function sumType(left: TypeExpr, right: TypeExpr): TypeExpr {
  return { tag: 'var', name: 'Sum' } // Simplified
}

/**
 * Negation: ¬A = A → Empty
 */
export function negation(A: TypeExpr): TypeExpr {
  return functionType(A, EMPTY)
}

/**
 * Logical AND as Sigma type
 */
export function andType(left: TypeExpr, right: TypeExpr): TypeExpr {
  return productType(left, right)
}

/**
 * Logical OR as Sum type
 */
export function orType(left: TypeExpr, right: TypeExpr): TypeExpr {
  return sumType(left, right)
}

/**
 * Logical implication as function type
 */
export function impliesType(antecedent: TypeExpr, consequent: TypeExpr): TypeExpr {
  return functionType(antecedent, consequent)
}

/**
 * Universal quantifier as Pi type
 */
export function forallType(name: string, dom: TypeExpr, codom: TypeExpr): TypeExpr {
  return piType(name, dom, codom)
}

/**
 * Existential quantifier as Sigma type
 */
export function existsType(name: string, dom: TypeExpr, codom: TypeExpr): TypeExpr {
  return sigmaType(name, dom, codom)
}

// ============================================================================
// W-Types (Well-founded trees)
// ============================================================================

/**
 * W-type: W(x : A), B(x)
 * Well-founded trees where each node has label from A and children indexed by B(a)
 */
export function wType(A: TypeExpr, B: (a: TypeExpr) => TypeExpr): TypeExpr {
  return { tag: 'var', name: 'W' } // Simplified
}

/**
 * Natural numbers as W-type
 * Nat = W(b : Bool), if b then Empty else Unit
 */
export const NAT_AS_WTYPE: TypeExpr = wType(
  { tag: 'var', name: 'Bool' },
  (b) => ({ tag: 'var', name: 'if' }) // Simplified
)

// ============================================================================
// Inductive Types
// ============================================================================

/**
 * Generic inductive type specification
 */
export interface InductiveType {
  name: string
  constructors: {
    name: string
    type: TypeExpr
  }[]
}

/**
 * List type as inductive type
 */
export const LIST_INDUCTIVE: InductiveType = {
  name: 'List',
  constructors: [
    { name: 'nil', type: { tag: 'var', name: 'List' } },
    { name: 'cons', type: piType('_', { tag: 'var', name: 'A' }, functionType({ tag: 'var', name: 'List' }, { tag: 'var', name: 'List' })) }
  ]
}

/**
 * Compute list recursion
 */
export function computeListRecursion<A, B>(
  nil: B,
  cons: (head: A, tail: B) => B,
  list: A[]
): B {
  let result = nil
  for (let i = list.length - 1; i >= 0; i--) {
    result = cons(list[i], result)
  }
  return result
}

/**
 * Vector type (length-indexed lists)
 */
export interface VectorType {
  elemType: TypeExpr
  length: number
}

export function vectorType(A: TypeExpr, n: number): TypeExpr {
  return { tag: 'var', name: `Vec_${n}` } // Simplified
}

// ============================================================================
// Propositions
// ============================================================================

export const PROPOSITIONS = {
  /**
   * Law of excluded middle: P ∨ ¬P (not provable in constructive type theory)
   */
  excludedMiddle: (P: TypeExpr) => orType(P, negation(P)),

  /**
   * Double negation elimination: ¬¬P → P (not provable constructively)
   */
  doubleNegation: (P: TypeExpr) => impliesType(impliesType(negation(P), EMPTY), P),

  /**
   * Peirce's law: ((P → Q) → P) → P (not provable constructively)
   */
  peirceLaw: (P: TypeExpr, Q: TypeExpr) =>
    impliesType(impliesType(impliesType(P, Q), P), P),

  /**
   * Proof by contradiction: (¬P → Empty) → P (equivalent to double negation)
   */
  proofByContradiction: (P: TypeExpr) => impliesType(impliesType(negation(P), EMPTY), P)
}

// ============================================================================
// Theorems
// ============================================================================

export function runTypeTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Universe height
  {
    results.push({
      name: 'u0_height',
      result: universeHeight(U0) === 0
    })
  }

  // 2. U1 height
  {
    results.push({
      name: 'u1_height',
      result: universeHeight(U1) === 1
    })
  }

  // 3. U2 height
  {
    results.push({
      name: 'u2_height',
      result: universeHeight(U2) === 2
    })
  }

  // 4. Nat recursion
  {
    const result = computeNatRecursion(0, (n, ih) => ih + 1, 5)
    results.push({
      name: 'nat_recursion',
      result: result === 5
    })
  }

  // 5. List recursion (length)
  {
    const length = computeListRecursion(0, (_, n) => n + 1, [1, 2, 3, 4, 5])
    results.push({
      name: 'list_recursion_length',
      result: length === 5
    })
  }

  // 6. List recursion (sum)
  {
    const sum = computeListRecursion(0, (x, n) => x + n, [1, 2, 3, 4, 5])
    results.push({
      name: 'list_recursion_sum',
      result: sum === 15
    })
  }

  // 7. List recursion (reverse)
  {
    const reversed = computeListRecursion<number, number[]>([], (x, acc) => [...acc, x], [1, 2, 3])
    results.push({
      name: 'list_recursion_reverse',
      result: JSON.stringify(reversed) === JSON.stringify([3, 2, 1])
    })
  }

  // 8. Function type is well-formed
  {
    const fn = functionType(NAT, NAT)
    results.push({
      name: 'function_type_wf',
      result: fn.tag === 'pi'
    })
  }

  // 9. Product type is well-formed
  {
    const prod = productType(NAT, NAT)
    results.push({
      name: 'product_type_wf',
      result: prod.tag === 'sigma'
    })
  }

  // 10. Implication as function
  {
    const impl = impliesType(UNIT, NAT)
    results.push({
      name: 'implication_as_function',
      result: impl.tag === 'pi'
    })
  }

  // 11. Negation as function to empty
  {
    const neg = negation(NAT)
    results.push({
      name: 'negation_to_empty',
      result: neg.tag === 'pi'
    })
  }

  // 12. Universe comparison
  {
    const cmp = compareUniverses(U0, U1)
    results.push({
      name: 'u0_lt_u1',
      result: cmp === -1
    })
  }

  // 13. Max universe
  {
    const u = max(U1, U2)
    results.push({
      name: 'max_universe',
      result: universeHeight(u) === 2
    })
  }

  // 14. Environment check
  {
    const env = createTypeTheoryEnv()
    results.push({
      name: 'env_has_Type',
      result: env.has('Type') && env.has('Universe')
    })
  }

  return results
}
