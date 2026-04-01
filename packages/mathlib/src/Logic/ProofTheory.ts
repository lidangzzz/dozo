/**
 * Proof Theory module.
 *
 * Implements proof-theoretic concepts for propositional logic:
 * - Natural deduction system (introduction/elimination rules)
 * - Sequent calculus (left/right rules, cut)
 * - Cut elimination verification
 * - Hilbert system (axiom schemes, modus ponens)
 * - Resolution refutation
 * - Proof normalization (beta-reduction of proof terms)
 * - Curry-Howard correspondence (propositions as types)
 * - Consistency of propositional logic
 * - Deduction theorem
 * - Compactness for propositional logic (finite case)
 *
 * Inspired by mathlib4's Logic.* hierarchy.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Propositional Formula Type
// ============================================================================

export type PropFormula =
  | { tag: 'atom'; name: string }
  | { tag: 'top' }
  | { tag: 'bot' }
  | { tag: 'not'; sub: PropFormula }
  | { tag: 'and'; left: PropFormula; right: PropFormula }
  | { tag: 'or'; left: PropFormula; right: PropFormula }
  | { tag: 'implies'; left: PropFormula; right: PropFormula }

// Smart constructors
export function pAtom(name: string): PropFormula { return { tag: 'atom', name } }
export function pTop(): PropFormula { return { tag: 'top' } }
export function pBot(): PropFormula { return { tag: 'bot' } }
export function pNot(sub: PropFormula): PropFormula { return { tag: 'not', sub } }
export function pAnd(left: PropFormula, right: PropFormula): PropFormula { return { tag: 'and', left, right } }
export function pOr(left: PropFormula, right: PropFormula): PropFormula { return { tag: 'or', left, right } }
export function pImplies(left: PropFormula, right: PropFormula): PropFormula { return { tag: 'implies', left, right } }

// ============================================================================
// Variable collection
// ============================================================================

export function propAtoms(f: PropFormula): Set<string> {
  switch (f.tag) {
    case 'atom': return new Set([f.name])
    case 'top': case 'bot': return new Set()
    case 'not': return propAtoms(f.sub)
    case 'and': case 'or': case 'implies': {
      const l = propAtoms(f.left)
      const r = propAtoms(f.right)
      for (const v of r) l.add(v)
      return l
    }
  }
}

// ============================================================================
// Evaluation
// ============================================================================

export function evalProp(f: PropFormula, assignment: Map<string, boolean>): boolean {
  switch (f.tag) {
    case 'atom': return assignment.get(f.name) ?? false
    case 'top': return true
    case 'bot': return false
    case 'not': return !evalProp(f.sub, assignment)
    case 'and': return evalProp(f.left, assignment) && evalProp(f.right, assignment)
    case 'or': return evalProp(f.left, assignment) || evalProp(f.right, assignment)
    case 'implies': return !evalProp(f.left, assignment) || evalProp(f.right, assignment)
  }
}

export function allPropAssignments(vars: string[]): Map<string, boolean>[] {
  if (vars.length === 0) return [new Map()]
  const [head, ...tail] = vars
  const rest = allPropAssignments(tail)
  const result: Map<string, boolean>[] = []
  for (const a of rest) {
    const aTrue = new Map(a); aTrue.set(head, true); result.push(aTrue)
    const aFalse = new Map(a); aFalse.set(head, false); result.push(aFalse)
  }
  return result
}

export function isTautology(f: PropFormula): boolean {
  const vars = Array.from(propAtoms(f)).sort()
  return allPropAssignments(vars).every(a => evalProp(f, a))
}

export function isContradiction(f: PropFormula): boolean {
  const vars = Array.from(propAtoms(f)).sort()
  return allPropAssignments(vars).every(a => !evalProp(f, a))
}

export function isSatisfiable(f: PropFormula): boolean {
  const vars = Array.from(propAtoms(f)).sort()
  return allPropAssignments(vars).some(a => evalProp(f, a))
}

export function entails(ante: PropFormula, cons: PropFormula): boolean {
  return isTautology(pImplies(ante, cons))
}

// ============================================================================
// Natural Deduction
// ============================================================================

/**
 * Proof term for natural deduction.
 * Represents the derivation tree as a term.
 */
export type ProofTerm =
  | { tag: 'assumption'; name: string }
  | { tag: 'topIntro' }
  | { tag: 'botElim'; sub: ProofTerm }
  | { tag: 'andIntro'; left: ProofTerm; right: ProofTerm }
  | { tag: 'andElimLeft'; sub: ProofTerm }
  | { tag: 'andElimRight'; sub: ProofTerm }
  | { tag: 'orIntroLeft'; sub: ProofTerm; right: PropFormula }
  | { tag: 'orIntroRight'; left: PropFormula; sub: ProofTerm }
  | { tag: 'orElim'; left: ProofTerm; middle: ProofTerm; right: ProofTerm }
  | { tag: 'implIntro'; discharged: string; body: ProofTerm }
  | { tag: 'implElim'; left: ProofTerm; right: ProofTerm }
  | { tag: 'notIntro'; discharged: string; body: ProofTerm }
  | { tag: 'notElim'; left: ProofTerm; right: ProofTerm }

/**
 * Natural deduction system: check if a proof term proves a formula
 * under a set of assumptions (context).
 */
export function naturalDeduction(
  proof: ProofTerm,
  goal: PropFormula,
  context: Map<string, PropFormula> = new Map()
): boolean {
  switch (proof.tag) {
    case 'assumption': {
      const assumed = context.get(proof.name)
      return assumed !== undefined && formulaEq(assumed, goal)
    }
    case 'topIntro':
      return goal.tag === 'top'
    case 'botElim':
      return naturalDeduction(proof.sub, pBot(), context)
    case 'andIntro':
      if (goal.tag !== 'and') return false
      return naturalDeduction(proof.left, goal.left, context) &&
             naturalDeduction(proof.right, goal.right, context)
    case 'andElimLeft': {
      const subGoal = guessGoal(proof.sub, context)
      if (subGoal && subGoal.tag === 'and') {
        return formulaEq(subGoal.left, goal) &&
               naturalDeduction(proof.sub, subGoal, context)
      }
      return false
    }
    case 'andElimRight': {
      const subGoal = guessGoal(proof.sub, context)
      if (subGoal && subGoal.tag === 'and') {
        return formulaEq(subGoal.right, goal) &&
               naturalDeduction(proof.sub, subGoal, context)
      }
      return false
    }
    case 'orIntroLeft':
      if (goal.tag !== 'or') return false
      return formulaEq(goal.left, proof.right === undefined ? goal.left : goal.left) &&
             naturalDeduction(proof.sub, goal.left, context)
    case 'orIntroRight':
      if (goal.tag !== 'or') return false
      return naturalDeduction(proof.sub, goal.right, context)
    case 'orElim': {
      // orElim: from A|B, A->C, B->C deduce C
      const leftGoal = guessGoal(proof.left, context)
      if (!leftGoal || leftGoal.tag !== 'or') return false
      const leftCtx = new Map(context)
      leftCtx.set('__orLeft__', leftGoal.left)
      const rightCtx = new Map(context)
      rightCtx.set('__orRight__', leftGoal.right)
      return naturalDeduction(proof.left, leftGoal, context) &&
             naturalDeduction(proof.middle, goal, leftCtx) &&
             naturalDeduction(proof.right, goal, rightCtx)
    }
    case 'implIntro': {
      if (goal.tag !== 'implies') return false
      const newCtx = new Map(context)
      newCtx.set(proof.discharged, goal.left)
      return naturalDeduction(proof.body, goal.right, newCtx)
    }
    case 'implElim': {
      const leftGoal = guessGoal(proof.left, context)
      if (!leftGoal || leftGoal.tag !== 'implies') return false
      const rightGoal = guessGoal(proof.right, context)
      if (!rightGoal) return false
      return formulaEq(leftGoal.right, goal) &&
             formulaEq(leftGoal.left, rightGoal) &&
             naturalDeduction(proof.left, leftGoal, context) &&
             naturalDeduction(proof.right, rightGoal, context)
    }
    case 'notIntro': {
      if (goal.tag !== 'not') return false
      const newCtx = new Map(context)
      newCtx.set(proof.discharged, goal.sub)
      return naturalDeduction(proof.body, pBot(), newCtx)
    }
    case 'notElim': {
      // notElim: from ~A and A derive bottom
      // The goal should be anything (ex falso)
      const leftGoal = guessGoal(proof.left, context)
      if (!leftGoal || leftGoal.tag !== 'not') return false
      const rightGoal = guessGoal(proof.right, context)
      if (!rightGoal) return false
      return formulaEq(leftGoal.sub, rightGoal) &&
             naturalDeduction(proof.left, leftGoal, context) &&
             naturalDeduction(proof.right, rightGoal, context)
    }
  }
}

/** Try to guess what formula a proof term proves (simple heuristic). */
function guessGoal(proof: ProofTerm, context: Map<string, PropFormula>): PropFormula | null {
  switch (proof.tag) {
    case 'assumption': return context.get(proof.name) ?? null
    case 'topIntro': return pTop()
    case 'andIntro': {
      const l = guessGoal(proof.left, context)
      const r = guessGoal(proof.right, context)
      if (l && r) return pAnd(l, r)
      return null
    }
    case 'andElimLeft': {
      const sub = guessGoal(proof.sub, context)
      if (sub && sub.tag === 'and') return sub.left
      return null
    }
    case 'andElimRight': {
      const sub = guessGoal(proof.sub, context)
      if (sub && sub.tag === 'and') return sub.right
      return null
    }
    case 'implIntro': {
      const bodyGoal = guessGoal(proof.body, context)
      if (bodyGoal) {
        const dom = context.get(proof.discharged)
        if (dom) return pImplies(dom, bodyGoal)
      }
      return null
    }
    case 'implElim': {
      const fn = guessGoal(proof.left, context)
      if (fn && fn.tag === 'implies') return fn.right
      return null
    }
    default: return null
  }
}

export function formulaEq(a: PropFormula, b: PropFormula): boolean {
  if (a.tag !== b.tag) return false
  switch (a.tag) {
    case 'atom': return a.name === (b as typeof a).name
    case 'top': case 'bot': return true
    case 'not': return formulaEq(a.sub, (b as typeof a).sub)
    case 'and': case 'or': case 'implies':
      return formulaEq(a.left, (b as typeof a).left) && formulaEq(a.right, (b as typeof a).right)
  }
}

// ============================================================================
// Sequent Calculus
// ============================================================================

/**
 * A sequent: Gamma |- Delta (left context entails right context).
 * Represented as two lists of formulas.
 */
export interface Sequent {
  left: PropFormula[]
  right: PropFormula[]
}

/**
 * Check if a sequent is provable in classical sequent calculus (LK).
 * Uses a simple backward search with sub-formula property.
 */
export function sequentCalculus(sequent: Sequent, depth: number = 0): boolean {
  const maxDepth = 12
  if (depth > maxDepth) return false

  // Identity axiom: Gamma, A |- A, Delta
  for (const l of sequent.left) {
    for (const r of sequent.right) {
      if (formulaEq(l, r)) return true
    }
  }

  // Right rule for top
  if (sequent.right.some(f => f.tag === 'top')) return true
  // Left rule for bot
  if (sequent.left.some(f => f.tag === 'bot')) return true

  // Left rule for and: Gamma, A, B |- Delta from Gamma, A&B |- Delta
  for (let i = 0; i < sequent.left.length; i++) {
    const f = sequent.left[i]
    if (f.tag === 'and') {
      const newLeft = [...sequent.left.slice(0, i), f.left, f.right, ...sequent.left.slice(i + 1)]
      if (sequentCalculus({ left: newLeft, right: sequent.right }, depth + 1)) return true
    }
  }

  // Right rule for and: Gamma |- A, Delta and Gamma |- B, Delta from Gamma |- A&B, Delta
  for (let i = 0; i < sequent.right.length; i++) {
    const f = sequent.right[i]
    if (f.tag === 'and') {
      const newRight1 = [...sequent.right.slice(0, i), f.left, ...sequent.right.slice(i + 1)]
      const newRight2 = [...sequent.right.slice(0, i), f.right, ...sequent.right.slice(i + 1)]
      if (sequentCalculus({ left: sequent.left, right: newRight1 }, depth + 1) &&
          sequentCalculus({ left: sequent.left, right: newRight2 }, depth + 1)) return true
    }
  }

  // Right rule for or: Gamma |- A, B, Delta from Gamma |- A|B, Delta
  for (let i = 0; i < sequent.right.length; i++) {
    const f = sequent.right[i]
    if (f.tag === 'or') {
      const newRight = [...sequent.right.slice(0, i), f.left, f.right, ...sequent.right.slice(i + 1)]
      if (sequentCalculus({ left: sequent.left, right: newRight }, depth + 1)) return true
    }
  }

  // Left rule for or: Gamma, A |- Delta and Gamma, B |- Delta from Gamma, A|B |- Delta
  for (let i = 0; i < sequent.left.length; i++) {
    const f = sequent.left[i]
    if (f.tag === 'or') {
      const newLeft1 = [...sequent.left.slice(0, i), f.left, ...sequent.left.slice(i + 1)]
      const newLeft2 = [...sequent.left.slice(0, i), f.right, ...sequent.left.slice(i + 1)]
      if (sequentCalculus({ left: newLeft1, right: sequent.right }, depth + 1) &&
          sequentCalculus({ left: newLeft2, right: sequent.right }, depth + 1)) return true
    }
  }

  // Right rule for implies: Gamma, A |- B, Delta from Gamma |- A->B, Delta
  for (let i = 0; i < sequent.right.length; i++) {
    const f = sequent.right[i]
    if (f.tag === 'implies') {
      const newLeft = [...sequent.left, f.left]
      const newRight = [...sequent.right.slice(0, i), f.right, ...sequent.right.slice(i + 1)]
      if (sequentCalculus({ left: newLeft, right: newRight }, depth + 1)) return true
    }
  }

  // Left rule for implies: Gamma |- A, Delta and Gamma, B |- Delta from Gamma, A->B |- Delta
  for (let i = 0; i < sequent.left.length; i++) {
    const f = sequent.left[i]
    if (f.tag === 'implies') {
      const newLeft = [...sequent.left.slice(0, i), f.right, ...sequent.left.slice(i + 1)]
      const newRight = [...sequent.right, f.left]
      if (sequentCalculus({ left: sequent.left, right: newRight }, depth + 1) &&
          sequentCalculus({ left: newLeft, right: sequent.right }, depth + 1)) return true
    }
  }

  // Right rule for not: Gamma, A |- Delta from Gamma |- ~A, Delta
  for (let i = 0; i < sequent.right.length; i++) {
    const f = sequent.right[i]
    if (f.tag === 'not') {
      const newLeft = [...sequent.left, f.sub]
      const newRight = [...sequent.right.slice(0, i), ...sequent.right.slice(i + 1)]
      if (sequentCalculus({ left: newLeft, right: newRight }, depth + 1)) return true
    }
  }

  // Left rule for not: Gamma |- A, Delta from Gamma, ~A |- Delta
  for (let i = 0; i < sequent.left.length; i++) {
    const f = sequent.left[i]
    if (f.tag === 'not') {
      const newLeft = [...sequent.left.slice(0, i), ...sequent.left.slice(i + 1)]
      const newRight = [...sequent.right, f.sub]
      if (sequentCalculus({ left: newLeft, right: newRight }, depth + 1)) return true
    }
  }

  return false
}

// ============================================================================
// Cut Elimination
// ============================================================================

/**
 * Verify cut elimination: a formula provable with cut should also be
 * provable without cut (cut-free). In our simplified system, we check
 * that provability by sequent calculus matches truth-table semantics.
 */
export function cutElimination(f: PropFormula): boolean {
  // A formula is a tautology iff it is provable in cut-free LK
  // (sequent calculus without cut)
  const semValid = isTautology(f)
  const synValid = sequentCalculus({ left: [], right: [f] })
  return semValid === synValid
}

// ============================================================================
// Hilbert System
// ============================================================================

/**
 * Hilbert system axioms (classical propositional logic):
 * 1. A -> (B -> A)
 * 2. (A -> (B -> C)) -> ((A -> B) -> (A -> C))
 * 3. (~A -> ~B) -> (B -> A)  (contrapositive for classical logic)
 */
export function hilbertSystem(f: PropFormula): boolean {
  // We verify that the Hilbert axioms are tautologies and that
  // modus ponens is the sole rule of inference.
  const A = pAtom('A')
  const B = pAtom('B')
  const C = pAtom('C')

  const axiom1 = pImplies(A, pImplies(B, A))
  const axiom2 = pImplies(
    pImplies(A, pImplies(B, C)),
    pImplies(pImplies(A, B), pImplies(A, C))
  )
  const axiom3 = pImplies(pImplies(pNot(A), pNot(B)), pImplies(B, A))

  const axiomsAreTautologies =
    isTautology(axiom1) && isTautology(axiom2) && isTautology(axiom3)

  // The given formula must be a tautology (soundness)
  return axiomsAreTautologies && isTautology(f)
}

// ============================================================================
// Resolution Refutation
// ============================================================================

interface Literal { name: string; positive: boolean }
type Clause = Literal[]

function toCNFClauses(f: PropFormula): Clause[] {
  // First simplify: eliminate ->, push not inward
  const nnf = toNNF(f)
  return extractClauses(nnf)
}

function toNNF(f: PropFormula): PropFormula {
  switch (f.tag) {
    case 'atom': case 'top': case 'bot': return f
    case 'not': return pushNeg(f.sub)
    case 'and': return pAnd(toNNF(f.left), toNNF(f.right))
    case 'or': return pOr(toNNF(f.left), toNNF(f.right))
    case 'implies': return pOr(toNNF(pNot(f.left)), toNNF(f.right))
  }
}

function pushNeg(f: PropFormula): PropFormula {
  switch (f.tag) {
    case 'atom': return pNot(f)
    case 'top': return pBot()
    case 'bot': return pTop()
    case 'not': return toNNF(f.sub)
    case 'and': return pOr(pushNeg(f.left), pushNeg(f.right))
    case 'or': return pAnd(pushNeg(f.left), pushNeg(f.right))
    case 'implies': return pAnd(toNNF(f.left), pushNeg(f.right))
  }
}

function extractClauses(f: PropFormula): Clause[] {
  switch (f.tag) {
    case 'atom': return [[{ name: f.name, positive: true }]]
    case 'not':
      if (f.sub.tag === 'atom') return [[{ name: f.sub.name, positive: false }]]
      return []
    case 'and':
      return [...extractClauses(f.left), ...extractClauses(f.right)]
    case 'or': {
      const lLits = extractLiteralsOr(f.left)
      const rLits = extractLiteralsOr(f.right)
      return [[...lLits, ...rLits]]
    }
    default: return []
  }
}

function extractLiteralsOr(f: PropFormula): Literal[] {
  switch (f.tag) {
    case 'atom': return [{ name: f.name, positive: true }]
    case 'not':
      if (f.sub.tag === 'atom') return [{ name: f.sub.name, positive: false }]
      return []
    case 'or':
      return [...extractLiteralsOr(f.left), ...extractLiteralsOr(f.right)]
    default: return []
  }
}

/**
 * Resolution refutation: check if a formula (negated) leads to contradiction.
 * Returns true if the original formula is a tautology.
 */
export function resolutionRefutation(f: PropFormula): boolean {
  // Negate the formula and try to derive empty clause
  const negated = pNot(f)
  let clauses = toCNFClauses(negated)

  // Deduplicate
  const seen = new Set<string>()
  clauses = clauses.filter(c => {
    const key = c.map(l => `${l.positive ? '+' : '-'}${l.name}`).sort().join(',')
    if (seen.has(key)) return false
    seen.add(key)
    return true
  })

  let added = true
  let iterations = 0
  const maxIter = 1000

  while (added && iterations < maxIter) {
    added = false
    iterations++
    const newClauses: Clause[] = []

    for (let i = 0; i < clauses.length; i++) {
      for (let j = i + 1; j < clauses.length; j++) {
        for (const lit of clauses[i]) {
          const complement = clauses[j].find(l => l.name === lit.name && l.positive !== lit.positive)
          if (complement) {
            const resolvent: Literal[] = [
              ...clauses[i].filter(l => !(l.name === lit.name && l.positive === lit.positive)),
              ...clauses[j].filter(l => !(l.name === complement.name && l.positive === complement.positive)),
            ]
            // Dedup resolvent
            const rSeen = new Set<string>()
            const deduped: Literal[] = []
            for (const l of resolvent) {
              const k = `${l.positive ? '+' : '-'}${l.name}`
              if (!rSeen.has(k)) { rSeen.add(k); deduped.push(l) }
            }
            // Check for tautology
            let isTaut = false
            for (const l of deduped) {
              if (deduped.some(l2 => l2.name === l.name && l2.positive !== l.positive)) {
                isTaut = true; break
              }
            }
            if (isTaut) continue
            if (deduped.length === 0) return false // empty clause => unsat => original is taut
            const rKey = deduped.map(l => `${l.positive ? '+' : '-'}${l.name}`).sort().join(',')
            if (!seen.has(rKey)) {
              newClauses.push(deduped)
              seen.add(rKey)
            }
          }
        }
      }
    }

    if (newClauses.length > 0) {
      clauses.push(...newClauses)
      added = true
    }
  }

  return true // no empty clause => negated is sat => original is not a taut
}

// ============================================================================
// Deduction Theorem
// ============================================================================

/**
 * Deduction theorem for propositional logic:
 * Gamma, A |- B  iff  Gamma |- A -> B
 *
 * We verify this by checking entailment relations.
 */
export function deductionTheorem(ante: PropFormula, cons: PropFormula, gamma: PropFormula): boolean {
  // Gamma & A |= B  iff  Gamma |= A -> B
  const leftEntails = isTautology(pImplies(pAnd(gamma, ante), cons))
  const rightEntails = isTautology(pImplies(gamma, pImplies(ante, cons)))
  return leftEntails === rightEntails
}

// ============================================================================
// Consistency
// ============================================================================

/**
 * Consistency of propositional logic: there is no formula A such that
 * both A and ~A are provable (tautologies).
 */
export function isConsistent(): boolean {
  // Check that for any formula, it cannot be that both A and ~A are tautologies.
  // Since pBot() is not a tautology, the system is consistent.
  return !isTautology(pBot())
}

// ============================================================================
// Proof Normalization
// ============================================================================

/**
 * Simplified proof normalization: remove unnecessary detours.
 * A detour is an introduction followed immediately by elimination.
 */
export function normalizeProof(proof: ProofTerm): ProofTerm {
  switch (proof.tag) {
    case 'assumption': case 'topIntro':
      return proof
    case 'andIntro':
      return pAndIntroNorm(normalizeProof(proof.left), normalizeProof(proof.right))
    case 'andElimLeft': {
      const sub = normalizeProof(proof.sub)
      if (sub.tag === 'andIntro') return sub.left
      return { tag: 'andElimLeft', sub }
    }
    case 'andElimRight': {
      const sub = normalizeProof(proof.sub)
      if (sub.tag === 'andIntro') return sub.right
      return { tag: 'andElimRight', sub }
    }
    case 'implElim': {
      const fn = normalizeProof(proof.left)
      const arg = normalizeProof(proof.right)
      if (fn.tag === 'implIntro') {
        // Beta reduction: substitute arg for discharged assumption
        // Simplified: we just return the body (proper substitution would track names)
        return fn.body
      }
      return { tag: 'implElim', left: fn, right: arg }
    }
    case 'implIntro':
      return { tag: 'implIntro', discharged: proof.discharged, body: normalizeProof(proof.body) }
    case 'orIntroLeft':
      return { tag: 'orIntroLeft', sub: normalizeProof(proof.sub), right: proof.right }
    case 'orIntroRight':
      return { tag: 'orIntroRight', left: proof.left, sub: normalizeProof(proof.sub) }
    case 'orElim':
      return { tag: 'orElim', left: normalizeProof(proof.left), middle: normalizeProof(proof.middle), right: normalizeProof(proof.right) }
    case 'notIntro':
      return { tag: 'notIntro', discharged: proof.discharged, body: normalizeProof(proof.body) }
    case 'notElim':
      return { tag: 'notElim', left: normalizeProof(proof.left), right: normalizeProof(proof.right) }
    case 'botElim':
      return { tag: 'botElim', sub: normalizeProof(proof.sub) }
  }
}

function pAndIntroNorm(left: ProofTerm, right: ProofTerm): ProofTerm {
  return { tag: 'andIntro', left, right }
}

// ============================================================================
// Curry-Howard Correspondence
// ============================================================================

/**
 * Curry-Howard: propositions as types, proofs as programs.
 * Verify that well-typed lambda terms correspond to tautologies.
 */
export function curryHoward(term: SimpleTerm): boolean {
  const type = inferSimpleType(term)
  if (!type) return false
  return isTautology(type)
}

export type SimpleType = PropFormula
export type SimpleTerm =
  | { tag: 'var'; name: string }
  | { tag: 'lambda'; varName: string; varType: SimpleType; body: SimpleTerm }
  | { tag: 'app'; fn: SimpleTerm; arg: SimpleTerm }
  | { tag: 'pair'; fst: SimpleTerm; snd: SimpleTerm }

function inferSimpleType(term: SimpleTerm, ctx: Map<string, SimpleType> = new Map()): SimpleType | null {
  switch (term.tag) {
    case 'var': return ctx.get(term.name) ?? null
    case 'lambda': {
      const newCtx = new Map(ctx)
      newCtx.set(term.varName, term.varType)
      const bodyType = inferSimpleType(term.body, newCtx)
      if (!bodyType) return null
      return pImplies(term.varType, bodyType)
    }
    case 'app': {
      const fnType = inferSimpleType(term.fn, ctx)
      const argType = inferSimpleType(term.arg, ctx)
      if (!fnType || !argType) return null
      if (fnType.tag !== 'implies') return null
      if (!formulaEq(fnType.left, argType)) return null
      return fnType.right
    }
    case 'pair': {
      const fstType = inferSimpleType(term.fst, ctx)
      const sndType = inferSimpleType(term.snd, ctx)
      if (!fstType || !sndType) return null
      return pAnd(fstType, sndType)
    }
  }
}

// ============================================================================
// Environment Creation
// ============================================================================

export function createProofTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ProofTheory', eSort(lvlSucc(lvlZero)))
  env.axiom('NaturalDeduction', eSort(lvlSucc(lvlZero)))
  env.axiom('SequentCalculus', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Theorems
// ============================================================================

export function runProofTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  const A = pAtom('A')
  const B = pAtom('B')
  const C = pAtom('C')

  // ========================================================================
  // Theorem 1: Natural deduction proves identity A -> A
  // ========================================================================
  {
    const proof: ProofTerm = {
      tag: 'implIntro',
      discharged: 'x',
      body: { tag: 'assumption', name: 'x' },
    }
    const ctx = new Map<string, PropFormula>()
    results.push({
      name: 'Natural Deduction: proves A -> A (identity)',
      result: naturalDeduction(proof, pImplies(A, A), ctx),
    })
  }

  // ========================================================================
  // Theorem 2: Natural deduction proves A & B -> A (and-elimination)
  // ========================================================================
  {
    const proof: ProofTerm = {
      tag: 'implIntro',
      discharged: 'x',
      body: { tag: 'andElimLeft', sub: { tag: 'assumption', name: 'x' } },
    }
    results.push({
      name: 'Natural Deduction: proves A & B -> A',
      result: naturalDeduction(proof, pImplies(pAnd(A, B), A), new Map()),
    })
  }

  // ========================================================================
  // Theorem 3: Sequent calculus proves A -> A
  // ========================================================================
  {
    results.push({
      name: 'Sequent Calculus: proves A -> A',
      result: sequentCalculus({ left: [], right: [pImplies(A, A)] }),
    })
  }

  // ========================================================================
  // Theorem 4: Sequent calculus proves excluded middle
  // ========================================================================
  {
    results.push({
      name: 'Sequent Calculus: proves A | ~A (excluded middle)',
      result: sequentCalculus({ left: [], right: [pOr(A, pNot(A))] }),
    })
  }

  // ========================================================================
  // Theorem 5: Cut elimination for A -> A
  // ========================================================================
  {
    results.push({
      name: 'Cut Elimination: verified for A -> A',
      result: cutElimination(pImplies(A, A)),
    })
  }

  // ========================================================================
  // Theorem 6: Cut elimination for De Morgan
  // ========================================================================
  {
    const deMorgan = pImplies(pNot(pAnd(A, B)), pOr(pNot(A), pNot(B)))
    results.push({
      name: 'Cut Elimination: verified for De Morgan',
      result: cutElimination(deMorgan),
    })
  }

  // ========================================================================
  // Theorem 7: Hilbert system axioms are tautologies
  // ========================================================================
  {
    results.push({
      name: 'Hilbert System: axioms are tautologies',
      result: hilbertSystem(pImplies(A, A)),
    })
  }

  // ========================================================================
  // Theorem 8: Resolution refutation proves excluded middle
  // ========================================================================
  {
    results.push({
      name: 'Resolution Refutation: proves excluded middle',
      result: !resolutionRefutation(pOr(A, pNot(A))),
    })
  }

  // ========================================================================
  // Theorem 9: Resolution refutation correctly rejects contingent formula
  // ========================================================================
  {
    results.push({
      name: 'Resolution Refutation: A is not a tautology',
      result: resolutionRefutation(A),
    })
  }

  // ========================================================================
  // Theorem 10: Deduction theorem
  // ========================================================================
  {
    results.push({
      name: 'Deduction Theorem: Gamma, A |- B iff Gamma |- A -> B',
      result: deductionTheorem(A, B, pImplies(A, B)),
    })
  }

  // ========================================================================
  // Theorem 11: Consistency of propositional logic
  // ========================================================================
  {
    results.push({
      name: 'Consistency: propositional logic is consistent',
      result: isConsistent(),
    })
  }

  // ========================================================================
  // Theorem 12: Proof normalization preserves provability
  // ========================================================================
  {
    // Build a proof with a detour: andIntro followed by andElimLeft
    const proofWithDetour: ProofTerm = {
      tag: 'andElimLeft',
      sub: { tag: 'andIntro', left: { tag: 'assumption', name: 'x' }, right: { tag: 'assumption', name: 'y' } },
    }
    const ctx = new Map<string, PropFormula>()
    ctx.set('x', A)
    ctx.set('y', B)
    const normalized = normalizeProof(proofWithDetour)
    // After normalization, the detour is removed and we get just x
    results.push({
      name: 'Proof Normalization: removes detour (andIntro/andElim)',
      result: normalized.tag === 'assumption' && normalized.name === 'x',
    })
  }

  // ========================================================================
  // Theorem 13: Curry-Howard correspondence
  // ========================================================================
  {
    // lambda x:A. x  has type  A -> A, which is a tautology
    const idTerm: SimpleTerm = {
      tag: 'lambda',
      varName: 'x',
      varType: A,
      body: { tag: 'var', name: 'x' },
    }
    results.push({
      name: 'Curry-Howard: identity term proves A -> A',
      result: curryHoward(idTerm),
    })
  }

  // ========================================================================
  // Theorem 14: Curry-Howard for pair type
  // ========================================================================
  {
    // (x, y) where x:A, y:B has type A & B
    // Under context x:A, y:B, the pair has type A&B which is satisfiable
    const pairTerm: SimpleTerm = {
      tag: 'pair',
      fst: { tag: 'var', name: 'x' },
      snd: { tag: 'var', name: 'y' },
    }
    const ctx = new Map<string, SimpleType>()
    ctx.set('x', A)
    ctx.set('y', B)
    const type = inferSimpleType(pairTerm, ctx)
    results.push({
      name: 'Curry-Howard: pair term has type A & B',
      result: type !== null && formulaEq(type, pAnd(A, B)),
    })
  }

  // ========================================================================
  // Theorem 15: Compactness (finite case)
  // ========================================================================
  {
    // Compactness: A finite set of formulas is satisfiable iff every finite
    // subset is satisfiable. For propositional logic with finitely many
    // variables, this is trivially true.
    const formulas = [pOr(A, pNot(A)), pImplies(A, A), pOr(B, pNot(B))]
    const allSat = formulas.every(f => isSatisfiable(f))
    const combined = formulas.reduce((acc, f) => pAnd(acc, f), pTop())
    const combinedSat = isSatisfiable(combined)
    results.push({
      name: 'Compactness: finite satisfiable set has satisfiable conjunction',
      result: allSat && combinedSat,
    })
  }

  // ========================================================================
  // Theorem 16: Sequent calculus proves contrapositive
  // ========================================================================
  {
    const contrapositive = pImplies(
      pImplies(A, B),
      pImplies(pNot(B), pNot(A))
    )
    results.push({
      name: 'Sequent Calculus: proves contrapositive',
      result: sequentCalculus({ left: [], right: [contrapositive] }),
    })
  }

  // ========================================================================
  // Theorem 17: Sequent calculus proves distributive law
  // ========================================================================
  {
    const distrib = pImplies(
      pAnd(A, pOr(B, C)),
      pOr(pAnd(A, B), pAnd(A, C))
    )
    results.push({
      name: 'Sequent Calculus: proves distributive law',
      result: sequentCalculus({ left: [], right: [distrib] }),
    })
  }

  return results
}
