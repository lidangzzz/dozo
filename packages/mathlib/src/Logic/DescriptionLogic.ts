/**
 * Description Logic: ALC, concept descriptions, reasoning
 * Inspired by mathlib4's Logic.Description.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createDescriptionLogicEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Concept', eSort(lvlSucc(lvlZero)))
  env.axiom('Role', eSort(lvlSucc(lvlZero)))
  env.axiom('Individual', eSort(lvlSucc(lvlZero)))
  env.axiom('ABox', eSort(lvlSucc(lvlZero)))
  env.axiom('TBox', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Concept Expressions (ALC)
// ============================================================================

/**
 * ALC concept expressions
 */
export type Concept =
  | { tag: 'top' }
  | { tag: 'bottom' }
  | { tag: 'atomic'; name: string }
  | { tag: 'negation'; concept: Concept }
  | { tag: 'conjunction'; left: Concept; right: Concept }
  | { tag: 'disjunction'; left: Concept; right: Concept }
  | { tag: 'exists'; role: string; concept: Concept }
  | { tag: 'forall'; role: string; concept: Concept }

/**
 * Top concept (universal concept)
 */
export const TOP: Concept = { tag: 'top' }

/**
 * Bottom concept (empty concept)
 */
export const BOTTOM: Concept = { tag: 'bottom' }

/**
 * Atomic concept
 */
export function atomicConcept(name: string): Concept {
  return { tag: 'atomic', name }
}

/**
 * Negation
 */
export function notConcept(c: Concept): Concept {
  return { tag: 'negation', concept: c }
}

/**
 * Conjunction
 */
export function andConcept(left: Concept, right: Concept): Concept {
  return { tag: 'conjunction', left, right }
}

/**
 * Disjunction
 */
export function orConcept(left: Concept, right: Concept): Concept {
  return { tag: 'disjunction', left, right }
}

/**
 * Existential restriction: ∃R.C
 */
export function existsConcept(role: string, concept: Concept): Concept {
  return { tag: 'exists', role, concept }
}

/**
 * Universal restriction: ∀R.C
 */
export function forallConcept(role: string, concept: Concept): Concept {
  return { tag: 'forall', role, concept }
}

// ============================================================================
// Interpretation
// ============================================================================

/**
 * An interpretation maps concepts to sets and roles to relations
 */
export interface Interpretation {
  domain: Set<string>
  conceptInterpretation: Map<string, Set<string>>
  roleInterpretation: Map<string, Set<[string, string]>>
}

/**
 * Create an empty interpretation
 */
export function createEmptyInterpretation(): Interpretation {
  return {
    domain: new Set(),
    conceptInterpretation: new Map(),
    roleInterpretation: new Map()
  }
}

/**
 * Evaluate a concept in an interpretation
 */
export function evaluateConcept(
  concept: Concept,
  interp: Interpretation
): Set<string> {
  switch (concept.tag) {
    case 'top':
      return new Set(interp.domain)

    case 'bottom':
      return new Set()

    case 'atomic': {
      const result = interp.conceptInterpretation.get(concept.name)
      return result ?? new Set()
    }

    case 'negation': {
      const inner = evaluateConcept(concept.concept, interp)
      const result = new Set<string>()
      for (const x of interp.domain) {
        if (!inner.has(x)) {
          result.add(x)
        }
      }
      return result
    }

    case 'conjunction': {
      const left = evaluateConcept(concept.left, interp)
      const right = evaluateConcept(concept.right, interp)
      const result = new Set<string>()
      for (const x of left) {
        if (right.has(x)) {
          result.add(x)
        }
      }
      return result
    }

    case 'disjunction': {
      const left = evaluateConcept(concept.left, interp)
      const right = evaluateConcept(concept.right, interp)
      const result = new Set(left)
      for (const x of right) {
        result.add(x)
      }
      return result
    }

    case 'exists': {
      const roleRel = interp.roleInterpretation.get(concept.role) ?? new Set()
      const target = evaluateConcept(concept.concept, interp)
      const result = new Set<string>()
      for (const [x, y] of roleRel) {
        if (target.has(y)) {
          result.add(x)
        }
      }
      return result
    }

    case 'forall': {
      const roleRel = interp.roleInterpretation.get(concept.role) ?? new Set()
      const target = evaluateConcept(concept.concept, interp)
      const result = new Set<string>()
      for (const x of interp.domain) {
        let allRelated = true
        for (const [a, b] of roleRel) {
          if (a === x && !target.has(b)) {
            allRelated = false
            break
          }
        }
        if (allRelated) {
          result.add(x)
        }
      }
      return result
    }

    default:
      return new Set()
  }
}

// ============================================================================
// Knowledge Base
// ============================================================================

/**
 * A TBox contains terminology (concept axioms)
 */
export type TBoxAxiom =
  | { tag: 'inclusion'; sub: Concept; sup: Concept }
  | { tag: 'equivalence'; left: Concept; right: Concept }

/**
 * An ABox contains assertions about individuals
 */
export type ABoxAxiom =
  | { tag: 'concept'; individual: string; concept: Concept }
  | { tag: 'role'; individual1: string; individual2: string; role: string }

/**
 * A knowledge base
 */
export interface KnowledgeBase {
  tbox: TBoxAxiom[]
  abox: ABoxAxiom[]
}

/**
 * Create empty knowledge base
 */
export function createEmptyKB(): KnowledgeBase {
  return { tbox: [], abox: [] }
}

// ============================================================================
// Reasoning
// ============================================================================

/**
 * Check if a concept subsumes another (C₁ ⊑ C₂)
 */
export function checkSubsumption(
  sub: Concept,
  sup: Concept,
  interp: Interpretation
): boolean {
  const subExt = evaluateConcept(sub, interp)
  const supExt = evaluateConcept(sup, interp)
  for (const x of subExt) {
    if (!supExt.has(x)) {
      return false
    }
  }
  return true
}

/**
 * Check if a concept is satisfiable
 */
export function checkSatisfiability(
  concept: Concept,
  interp: Interpretation
): boolean {
  const ext = evaluateConcept(concept, interp)
  return ext.size > 0
}

/**
 * Check if two concepts are equivalent
 */
export function checkEquivalence(
  left: Concept,
  right: Concept,
  interp: Interpretation
): boolean {
  return checkSubsumption(left, right, interp) && checkSubsumption(right, left, interp)
}

/**
 * Check if an individual belongs to a concept
 */
export function checkInstance(
  individual: string,
  concept: Concept,
  interp: Interpretation
): boolean {
  const ext = evaluateConcept(concept, interp)
  return ext.has(individual)
}

/**
 * Check if a role assertion holds
 */
export function checkRoleAssertion(
  individual1: string,
  individual2: string,
  role: string,
  interp: Interpretation
): boolean {
  const roleRel = interp.roleInterpretation.get(role) ?? new Set()
  for (const [a, b] of roleRel) {
    if (a === individual1 && b === individual2) {
      return true
    }
  }
  return false
}

// ============================================================================
// Tableau Algorithm
// ============================================================================

/**
 * A tableau node
 */
export interface TableauNode {
  id: string
  concepts: Set<Concept>
  blocked: boolean
}

/**
 * Check if a concept is in NNF (negation normal form)
 */
export function isNNF(concept: Concept): boolean {
  switch (concept.tag) {
    case 'top':
    case 'bottom':
    case 'atomic':
      return true
    case 'negation':
      return concept.concept.tag === 'atomic'
    case 'conjunction':
    case 'disjunction':
      return isNNF(concept.left) && isNNF(concept.right)
    case 'exists':
    case 'forall':
      return isNNF(concept.concept)
    default:
      return false
  }
}

/**
 * Convert to NNF
 */
export function toNNF(concept: Concept): Concept {
  switch (concept.tag) {
    case 'top':
    case 'bottom':
    case 'atomic':
      return concept
    case 'negation': {
      const inner = concept.concept
      switch (inner.tag) {
        case 'top':
          return BOTTOM
        case 'bottom':
          return TOP
        case 'atomic':
          return { tag: 'negation', concept: inner }
        case 'negation':
          return toNNF(inner.concept)
        case 'conjunction':
          return toNNF(orConcept(
            { tag: 'negation', concept: inner.left },
            { tag: 'negation', concept: inner.right }
          ))
        case 'disjunction':
          return toNNF(andConcept(
            { tag: 'negation', concept: inner.left },
            { tag: 'negation', concept: inner.right }
          ))
        case 'exists':
          return forallConcept(inner.role, { tag: 'negation', concept: inner.concept })
        case 'forall':
          return existsConcept(inner.role, { tag: 'negation', concept: inner.concept })
        default:
          return concept
      }
    }
    case 'conjunction':
      return andConcept(toNNF(concept.left), toNNF(concept.right))
    case 'disjunction':
      return orConcept(toNNF(concept.left), toNNF(concept.right))
    case 'exists':
      return existsConcept(concept.role, toNNF(concept.concept))
    case 'forall':
      return forallConcept(concept.role, toNNF(concept.concept))
    default:
      return concept
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runDescriptionLogicTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Top concept interpretation
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    const topExt = evaluateConcept(TOP, interp)
    results.push({
      name: 'top_interpretation',
      result: topExt.size === 2
    })
  }

  // 2. Bottom concept interpretation
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    const bottomExt = evaluateConcept(BOTTOM, interp)
    results.push({
      name: 'bottom_interpretation',
      result: bottomExt.size === 0
    })
  }

  // 3. Atomic concept interpretation
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    const atomic = atomicConcept('Human')
    interp.conceptInterpretation.set('Human', new Set(['a']))
    const ext = evaluateConcept(atomic, interp)
    results.push({
      name: 'atomic_interpretation',
      result: ext.size === 1 && ext.has('a')
    })
  }

  // 4. Negation
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    interp.conceptInterpretation.set('Human', new Set(['a']))
    const notHuman = notConcept(atomicConcept('Human'))
    const ext = evaluateConcept(notHuman, interp)
    results.push({
      name: 'negation_interpretation',
      result: ext.size === 1 && ext.has('b')
    })
  }

  // 5. Conjunction
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    interp.domain.add('c')
    interp.conceptInterpretation.set('Human', new Set(['a', 'b']))
    interp.conceptInterpretation.set('Male', new Set(['a', 'c']))
    const humanAndMale = andConcept(atomicConcept('Human'), atomicConcept('Male'))
    const ext = evaluateConcept(humanAndMale, interp)
    results.push({
      name: 'conjunction_interpretation',
      result: ext.size === 1 && ext.has('a')
    })
  }

  // 6. Disjunction
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    interp.domain.add('c')
    interp.conceptInterpretation.set('Human', new Set(['a']))
    interp.conceptInterpretation.set('Male', new Set(['b', 'c']))
    const humanOrMale = orConcept(atomicConcept('Human'), atomicConcept('Male'))
    const ext = evaluateConcept(humanOrMale, interp)
    results.push({
      name: 'disjunction_interpretation',
      result: ext.size === 3
    })
  }

  // 7. Existential restriction
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    interp.domain.add('c')
    interp.conceptInterpretation.set('Child', new Set(['c']))
    const hasChild = new Set<[string, string]>([['a', 'c'], ['b', 'c']])
    interp.roleInterpretation.set('hasChild', hasChild)
    const existsHasChild = existsConcept('hasChild', atomicConcept('Child'))
    const ext = evaluateConcept(existsHasChild, interp)
    results.push({
      name: 'exists_interpretation',
      result: ext.size === 2
    })
  }

  // 8. Universal restriction
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    interp.domain.add('c')
    interp.conceptInterpretation.set('Child', new Set(['c']))
    const hasChild = new Set<[string, string]>([['a', 'c']])
    interp.roleInterpretation.set('hasChild', hasChild)
    const allChildren = forallConcept('hasChild', atomicConcept('Child'))
    const ext = evaluateConcept(allChildren, interp)
    results.push({
      name: 'forall_interpretation',
      result: ext.has('b') && ext.has('c') // b has no children, c has no children
    })
  }

  // 9. Subsumption check
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    interp.conceptInterpretation.set('Human', new Set(['a', 'b']))
    interp.conceptInterpretation.set('Male', new Set(['a']))
    results.push({
      name: 'subsumption_check',
      result: checkSubsumption(atomicConcept('Male'), atomicConcept('Human'), interp)
    })
  }

  // 10. Satisfiability check
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.conceptInterpretation.set('Human', new Set(['a']))
    results.push({
      name: 'satisfiability_check',
      result: checkSatisfiability(atomicConcept('Human'), interp)
    })
  }

  // 11. NNF conversion
  {
    const concept = notConcept(andConcept(atomicConcept('A'), atomicConcept('B')))
    const nnf = toNNF(concept)
    results.push({
      name: 'nnf_conversion',
      result: nnf.tag === 'disjunction'
    })
  }

  // 12. Instance check
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.conceptInterpretation.set('Human', new Set(['a']))
    results.push({
      name: 'instance_check',
      result: checkInstance('a', atomicConcept('Human'), interp)
    })
  }

  // 13. Role assertion check
  {
    const interp = createEmptyInterpretation()
    interp.domain.add('a')
    interp.domain.add('b')
    const parentOf = new Set<[string, string]>([['a', 'b']])
    interp.roleInterpretation.set('parentOf', parentOf)
    results.push({
      name: 'role_assertion_check',
      result: checkRoleAssertion('a', 'b', 'parentOf', interp)
    })
  }

  // 14. Knowledge base creation
  {
    const kb = createEmptyKB()
    results.push({
      name: 'empty_kb',
      result: kb.tbox.length === 0 && kb.abox.length === 0
    })
  }

  // 15. Environment check
  {
    const env = createDescriptionLogicEnv()
    results.push({
      name: 'env_has_Concept',
      result: env.has('Concept') && env.has('Role') && env.has('Individual')
    })
  }

  return results
}
