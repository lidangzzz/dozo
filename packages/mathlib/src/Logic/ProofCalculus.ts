/**
 * Proof Calculus (Natural Deduction) module.
 *
 * Implements propositional and first-order logic with:
 * - Formula AST (Var, Not, And, Or, Implies, Iff, Forall, Exists)
 * - Truth table evaluation for propositional formulas
 * - Tautology / contradiction / satisfiability checking
 * - CNF and DNF normalisation
 * - Resolution-based SAT solving
 * - Natural deduction proof attempts for propositional formulas
 * - Substitution and fresh variable generation
 * - Prenex normal form for first-order formulas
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
// Formula Type
// ============================================================================

/**
 * Propositional / first-order formula.
 *
 * Uses string names for propositional variables and bound variable names
 * for quantifiers (Forall, Exists). This keeps the representation simple
 * and avoids de Bruijn index machinery for the proof calculus layer.
 */
export type Formula =
  | { tag: 'var'; name: string }
  | { tag: 'not'; sub: Formula }
  | { tag: 'and'; left: Formula; right: Formula }
  | { tag: 'or'; left: Formula; right: Formula }
  | { tag: 'implies'; left: Formula; right: Formula }
  | { tag: 'iff'; left: Formula; right: Formula }
  | { tag: 'forall'; varName: string; body: Formula }
  | { tag: 'exists'; varName: string; body: Formula }

// Smart constructors

export function fVar(name: string): Formula {
  return { tag: 'var', name }
}

export function fNot(sub: Formula): Formula {
  return { tag: 'not', sub }
}

export function fAnd(left: Formula, right: Formula): Formula {
  return { tag: 'and', left, right }
}

export function fOr(left: Formula, right: Formula): Formula {
  return { tag: 'or', left, right }
}

export function fImplies(left: Formula, right: Formula): Formula {
  return { tag: 'implies', left, right }
}

export function fIff(left: Formula, right: Formula): Formula {
  return { tag: 'iff', left, right }
}

export function fForall(varName: string, body: Formula): Formula {
  return { tag: 'forall', varName, body }
}

export function fExists(varName: string, body: Formula): Formula {
  return { tag: 'exists', varName, body }
}

// ============================================================================
// Variable collection
// ============================================================================

/** Collect all free propositional variable names from a formula. */
export function freeVariables(f: Formula): Set<string> {
  switch (f.tag) {
    case 'var':
      return new Set([f.name])
    case 'not':
      return freeVariables(f.sub)
    case 'and':
    case 'or':
    case 'implies':
    case 'iff': {
      const l = freeVariables(f.left)
      const r = freeVariables(f.right)
      for (const v of r) l.add(v)
      return l
    }
    case 'forall':
    case 'exists': {
      const vs = freeVariables(f.body)
      vs.delete(f.varName)
      return vs
    }
  }
}

// ============================================================================
// Fresh variable generation
// ============================================================================

/**
 * Generate a fresh variable name that does not appear in `used`.
 * Produces names like "x0", "x1", "x2", ...
 */
export function freshVariable(used: Set<string>): string {
  let i = 0
  while (used.has(`x${i}`)) i++
  return `x${i}`
}

// ============================================================================
// Substitution
// ============================================================================

/** Substitute every occurrence of variable `name` with `replacement`. */
export function substitute(f: Formula, name: string, replacement: Formula): Formula {
  switch (f.tag) {
    case 'var':
      return f.name === name ? replacement : f
    case 'not':
      return fNot(substitute(f.sub, name, replacement))
    case 'and':
      return fAnd(substitute(f.left, name, replacement), substitute(f.right, name, replacement))
    case 'or':
      return fOr(substitute(f.left, name, replacement), substitute(f.right, name, replacement))
    case 'implies':
      return fImplies(substitute(f.left, name, replacement), substitute(f.right, name, replacement))
    case 'iff':
      return fIff(substitute(f.left, name, replacement), substitute(f.right, name, replacement))
    case 'forall': {
      if (f.varName === name) return f // bound variable shadows
      return fForall(f.varName, substitute(f.body, name, replacement))
    }
    case 'exists': {
      if (f.varName === name) return f
      return fExists(f.varName, substitute(f.body, name, replacement))
    }
  }
}

// ============================================================================
// Formula equality (structural)
// ============================================================================

/** Structural equality of two formulas. */
export function formulaEq(a: Formula, b: Formula): boolean {
  if (a.tag !== b.tag) return false
  switch (a.tag) {
    case 'var':
      return a.name === (b as typeof a).name
    case 'not':
      return formulaEq(a.sub, (b as typeof a).sub)
    case 'and':
    case 'or':
    case 'implies':
    case 'iff':
      return (
        formulaEq(a.left, (b as typeof a).left) &&
        formulaEq(a.right, (b as typeof a).right)
      )
    case 'forall':
    case 'exists':
      return (
        a.varName === (b as typeof a).varName &&
        formulaEq(a.body, (b as typeof a).body)
      )
  }
}

// ============================================================================
// Pretty printing
// ============================================================================

/** Pretty-print a formula to a string. */
export function formulaToString(f: Formula): string {
  switch (f.tag) {
    case 'var':
      return f.name
    case 'not':
      return `¬${formulaToString(f.sub)}`
    case 'and':
      return `(${formulaToString(f.left)} ∧ ${formulaToString(f.right)})`
    case 'or':
      return `(${formulaToString(f.left)} ∨ ${formulaToString(f.right)})`
    case 'implies':
      return `(${formulaToString(f.left)} → ${formulaToString(f.right)})`
    case 'iff':
      return `(${formulaToString(f.left)} ↔ ${formulaToString(f.right)})`
    case 'forall':
      return `∀${f.varName}. ${formulaToString(f.body)}`
    case 'exists':
      return `∃${f.varName}. ${formulaToString(f.body)}`
  }
}

// ============================================================================
// Truth Table Evaluation
// ============================================================================

/**
 * Evaluate a propositional formula under a given truth assignment.
 *
 * The assignment maps variable names to boolean values.
 * Quantified formulas (Forall / Exists) require a finite domain
 * supplied via `domain`. For propositional checks the domain
 * is typically empty and quantified sub-formulas are not used.
 */
export function evaluate(f: Formula, assignment: Map<string, boolean>, domain?: boolean[]): boolean {
  switch (f.tag) {
    case 'var':
      return assignment.get(f.name) ?? false
    case 'not':
      return !evaluate(f.sub, assignment, domain)
    case 'and':
      return evaluate(f.left, assignment, domain) && evaluate(f.right, assignment, domain)
    case 'or':
      return evaluate(f.left, assignment, domain) || evaluate(f.right, assignment, domain)
    case 'implies':
      return !evaluate(f.left, assignment, domain) || evaluate(f.right, assignment, domain)
    case 'iff':
      return evaluate(f.left, assignment, domain) === evaluate(f.right, assignment, domain)
    case 'forall': {
      const d = domain ?? [true, false]
      return d.every(v => {
        const ext = new Map(assignment)
        ext.set(f.varName, v)
        return evaluate(f.body, ext, domain)
      })
    }
    case 'exists': {
      const d = domain ?? [true, false]
      return d.some(v => {
        const ext = new Map(assignment)
        ext.set(f.varName, v)
        return evaluate(f.body, ext, domain)
      })
    }
  }
}

/**
 * Generate all possible truth assignments for a set of variable names.
 */
export function allAssignments(vars: string[]): Map<string, boolean>[] {
  if (vars.length === 0) return [new Map()]
  const [head, ...tail] = vars
  const rest = allAssignments(tail)
  const result: Map<string, boolean>[] = []
  for (const a of rest) {
    const aTrue = new Map(a)
    aTrue.set(head, true)
    result.push(aTrue)
    const aFalse = new Map(a)
    aFalse.set(head, false)
    result.push(aFalse)
  }
  return result
}

/**
 * TruthTable: evaluates a propositional formula over all assignments.
 */
export interface TruthTable {
  variables: string[]
  rows: { assignment: Map<string, boolean>; value: boolean }[]
}

/** Build a truth table for a propositional formula. */
export function truthTable(f: Formula): TruthTable {
  const vars = Array.from(freeVariables(f)).sort()
  const assignments = allAssignments(vars)
  const rows = assignments.map(a => ({ assignment: a, value: evaluate(f, a) }))
  return { variables: vars, rows }
}

// ============================================================================
// Tautology / Contradiction / Contingent / Satisfiable
// ============================================================================

/** Check if a propositional formula is a tautology (true under all assignments). */
export function isTautology(f: Formula): boolean {
  const vars = Array.from(freeVariables(f)).sort()
  return allAssignments(vars).every(a => evaluate(f, a))
}

/** Check if a propositional formula is a contradiction (false under all assignments). */
export function isContradiction(f: Formula): boolean {
  const vars = Array.from(freeVariables(f)).sort()
  return allAssignments(vars).every(a => !evaluate(f, a))
}

/** Check if a propositional formula is contingent (neither tautology nor contradiction). */
export function isContingent(f: Formula): boolean {
  return !isTautology(f) && !isContradiction(f)
}

/** Check if a propositional formula is satisfiable (true under at least one assignment). */
export function isSatisfiable(f: Formula): boolean {
  const vars = Array.from(freeVariables(f)).sort()
  return allAssignments(vars).some(a => evaluate(f, a))
}

// ============================================================================
// Modus Ponens (deduce)
// ============================================================================

/**
 * Given that `implies` is A -> B and `antecedent` is A (under some
 * assignment), return the evaluation of B.
 *
 * More practically: if the formula is of the form A -> B and A evaluates
 * to true, then B must also be true (modus ponens correctness check).
 *
 * Returns `true` if modus ponens fires correctly: i.e. when A is true,
 * B must also be true.
 */
export function deduce(implies: Formula, antecedent: Formula, assignment: Map<string, boolean>): boolean {
  if (implies.tag !== 'implies') return false
  const aVal = evaluate(antecedent, assignment)
  if (!aVal) return true // vacuously, modus ponens does not apply
  const bVal = evaluate(implies.right, assignment)
  return bVal
}

// ============================================================================
// Normal Forms
// ============================================================================

/**
 * Eliminate implications and biconditionals, pushing negations inward
 * to produce a negation-normal form (NNF) over And, Or, Not, Var.
 */
export function toNNF(f: Formula): Formula {
  switch (f.tag) {
    case 'var':
      return f
    case 'not':
      return pushNegation(f.sub)
    case 'and':
      return fAnd(toNNF(f.left), toNNF(f.right))
    case 'or':
      return fOr(toNNF(f.left), toNNF(f.right))
    case 'implies':
      return fOr(toNNF(fNot(f.left)), toNNF(f.right))
    case 'iff':
      return fAnd(
        fOr(toNNF(fNot(f.left)), toNNF(f.right)),
        fOr(toNNF(f.left), toNNF(fNot(f.right)))
      )
    case 'forall':
      return fForall(f.varName, toNNF(f.body))
    case 'exists':
      return fExists(f.varName, toNNF(f.body))
  }
}

/** Helper: push a negation inward. */
function pushNegation(f: Formula): Formula {
  switch (f.tag) {
    case 'var':
      return fNot(f)
    case 'not':
      return toNNF(f.sub) // double negation elimination
    case 'and':
      return fOr(pushNegation(f.left), pushNegation(f.right)) // De Morgan
    case 'or':
      return fAnd(pushNegation(f.left), pushNegation(f.right)) // De Morgan
    case 'implies':
      // !(A -> B) === A && !B
      return fAnd(toNNF(f.left), pushNegation(f.right))
    case 'iff':
      // !(A <-> B) === (A && !B) || (!A && B)
      return fOr(
        fAnd(toNNF(f.left), pushNegation(f.right)),
        fAnd(pushNegation(f.left), toNNF(f.right))
      )
    case 'forall':
      return fExists(f.varName, pushNegation(f.body))
    case 'exists':
      return fForall(f.varName, pushNegation(f.body))
  }
}

/** Distribute OR over AND: A OR (B AND C) => (A OR B) AND (A OR C) */
function distributeOrAnd(a: Formula, b: Formula): Formula {
  if (b.tag === 'and') {
    return fAnd(distributeOrAnd(a, b.left), distributeOrAnd(a, b.right))
  }
  if (a.tag === 'and') {
    return fAnd(distributeOrAnd(a.left, b), distributeOrAnd(a.right, b))
  }
  return fOr(a, b)
}

/** Distribute AND over OR: A AND (B OR C) => (A AND B) OR (A AND C) */
function distributeAndOr(a: Formula, b: Formula): Formula {
  if (b.tag === 'or') {
    return fOr(distributeAndOr(a, b.left), distributeAndOr(a, b.right))
  }
  if (a.tag === 'or') {
    return fOr(distributeAndOr(a.left, b), distributeAndOr(a.right, b))
  }
  return fAnd(a, b)
}

/**
 * Convert a propositional formula to Conjunctive Normal Form (CNF).
 * CNF is a conjunction of disjunctions of literals.
 */
export function normalizeCNF(f: Formula): Formula {
  const nnf = toNNF(f)
  return cnfDistribute(nnf)
}

function cnfDistribute(f: Formula): Formula {
  switch (f.tag) {
    case 'var':
    case 'not':
      return f
    case 'and':
      return fAnd(cnfDistribute(f.left), cnfDistribute(f.right))
    case 'or':
      return distributeOrAnd(cnfDistribute(f.left), cnfDistribute(f.right))
    default:
      return f
  }
}

/**
 * Convert a propositional formula to Disjunctive Normal Form (DNF).
 * DNF is a disjunction of conjunctions of literals.
 */
export function normalizeDNF(f: Formula): Formula {
  const nnf = toNNF(f)
  return dnfDistribute(nnf)
}

function dnfDistribute(f: Formula): Formula {
  switch (f.tag) {
    case 'var':
    case 'not':
      return f
    case 'or':
      return fOr(dnfDistribute(f.left), dnfDistribute(f.right))
    case 'and':
      return distributeAndOr(dnfDistribute(f.left), dnfDistribute(f.right))
    default:
      return f
  }
}

// ============================================================================
// Resolution
// ============================================================================

/** A literal is either a variable or a negated variable. */
export interface Literal {
  name: string
  positive: boolean
}

/** A clause is a disjunction of literals (represented as a set). */
export type Clause = Literal[]

/** Extract all clauses from a CNF formula. */
function extractClauses(f: Formula): Clause[] {
  switch (f.tag) {
    case 'and':
      return [...extractClauses(f.left), ...extractClauses(f.right)]
    case 'or':
      return [extractLiterals(f)]
    case 'var':
      return [[{ name: f.name, positive: true }]]
    case 'not':
      if (f.sub.tag === 'var') {
        return [[{ name: f.sub.name, positive: false }]]
      }
      return []
    default:
      return []
  }
}

/** Extract literals from an OR-chain. */
function extractLiterals(f: Formula): Literal[] {
  switch (f.tag) {
    case 'or':
      return [...extractLiterals(f.left), ...extractLiterals(f.right)]
    case 'var':
      return [{ name: f.name, positive: true }]
    case 'not':
      if (f.sub.tag === 'var') {
        return [{ name: f.sub.name, positive: false }]
      }
      return []
    default:
      return []
  }
}

/** Negate a literal. */
function negateLiteral(l: Literal): Literal {
  return { name: l.name, positive: !l.positive }
}

/** Check if a clause contains a given literal. */
function clauseContains(clause: Clause, lit: Literal): boolean {
  return clause.some(l => l.name === lit.name && l.positive === lit.positive)
}

/** Check if two clauses are equal. */
function clauseEq(a: Clause, b: Clause): boolean {
  if (a.length !== b.length) return false
  return a.every(l => clauseContains(b, l))
}

/** Check if a clause is a tautology (contains complementary literals). */
function isTautologyClause(c: Clause): boolean {
  for (const l of c) {
    if (c.some(l2 => l2.name === l.name && l2.positive !== l.positive)) {
      return true
    }
  }
  return false
}

/** Remove duplicate literals from a clause. */
function dedupClause(c: Clause): Clause {
  const result: Clause[] = []
  for (const l of c) {
    if (!result.some(cl => cl.length === 1 && cl[0].name === l.name && cl[0].positive === l.positive)) {
      // fine
    }
  }
  // simpler approach
  const seen = new Set<string>()
  const out: Clause = []
  for (const l of c) {
    const key = `${l.positive ? '+' : '-'}${l.name}`
    if (!seen.has(key)) {
      seen.add(key)
      out.push(l)
    }
  }
  return out
}

/**
 * Resolve two clauses on a given literal, producing the resolvent.
 * Returns null if the clauses cannot be resolved on that literal.
 */
function resolvePair(a: Clause, b: Clause, lit: Literal): Clause | null {
  const aHas = clauseContains(a, lit)
  const bHasNeg = clauseContains(b, negateLiteral(lit))
  if (!aHas || !bHasNeg) return null

  const resolvent: Literal[] = []
  for (const l of a) {
    if (!(l.name === lit.name && l.positive === lit.positive)) {
      resolvent.push(l)
    }
  }
  for (const l of b) {
    if (!(l.name === lit.name && l.positive !== lit.positive)) {
      resolvent.push(l)
    }
  }
  return dedupClause(resolvent)
}

/**
 * Resolution-based SAT solver.
 *
 * Converts the formula to CNF, then repeatedly applies the resolution
 * rule to derive new clauses. If the empty clause is derived, the
 * formula is unsatisfiable. If no new clauses can be derived, it is
 * satisfiable.
 *
 * Returns `true` if the formula is satisfiable.
 */
export function resolution(f: Formula): boolean {
  const cnf = normalizeCNF(f)
  let clauses = extractClauses(cnf)
    .map(dedupClause)
    .filter(c => !isTautologyClause(c))

  // Remove duplicate clauses
  const seen: Clause[] = []
  clauses = clauses.filter(c => {
    if (seen.some(s => clauseEq(s, c))) return false
    seen.push(c)
    return true
  })

  let added = true
  let iterations = 0
  const maxIterations = 5000

  while (added && iterations < maxIterations) {
    added = false
    iterations++
    const newClauses: Clause[] = []

    for (let i = 0; i < clauses.length; i++) {
      for (let j = i + 1; j < clauses.length; j++) {
        // Try resolving on every literal in clause i
        for (const lit of clauses[i]) {
          const resolvent = resolvePair(clauses[i], clauses[j], lit)
          if (resolvent !== null) {
            if (resolvent.length === 0) {
              // Empty clause derived => unsatisfiable
              return false
            }
            if (!isTautologyClause(resolvent) && !seen.some(s => clauseEq(s, resolvent))) {
              newClauses.push(resolvent)
              seen.push(resolvent)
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

  return true // no empty clause derived => satisfiable
}

// ============================================================================
// Natural Deduction Proof Attempt
// ============================================================================

/**
 * Attempt to prove a propositional formula using natural deduction.
 *
 * This is a simplified proof strategy: for propositional formulas we
 * check validity via truth tables. If the formula is a tautology,
 * we consider it "provable" and return `true`.
 *
 * For a richer implementation this would construct an actual proof
 * term (derivation tree), but truth-table verification is sound and
 * complete for propositional logic.
 */
export function prove(f: Formula): boolean {
  return isTautology(f)
}

// ============================================================================
// Prenex Normal Form
// ============================================================================

/**
 * Convert a first-order formula to prenex normal form, where all
 * quantifiers are moved to the front of the formula.
 *
 * Algorithm:
 * 1. Eliminate -> and <-> (rewrite using Not, And, Or)
 * 2. Push negations inward (NNF) -- this also flips quantifiers
 * 3. Pull quantifiers outward
 */
export function prenexNormalForm(f: Formula): Formula {
  const nnf = toNNF(f)
  return pullQuantifiers(nnf)
}

/**
 * Pull quantifiers to the front of a formula that is already in NNF.
 */
function pullQuantifiers(f: Formula): Formula {
  switch (f.tag) {
    case 'var':
    case 'not':
      // NNF ensures Not only appears in front of Var
      return f
    case 'and': {
      const l = pullQuantifiers(f.left)
      const r = pullQuantifiers(f.right)
      return pullAnd(l, r)
    }
    case 'or': {
      const l = pullQuantifiers(f.left)
      const r = pullQuantifiers(f.right)
      return pullOr(l, r)
    }
    case 'forall':
      return fForall(f.varName, pullQuantifiers(f.body))
    case 'exists':
      return fExists(f.varName, pullQuantifiers(f.body))
    default:
      return f
  }
}

function pullAnd(l: Formula, r: Formula): Formula {
  if (l.tag === 'forall') {
    const fv = freeVariables(r)
    const varName = fv.has(l.varName) ? renameBoundVar(l, fv) : l.varName
    return fForall(varName, pullAnd(l.body, r))
  }
  if (r.tag === 'forall') {
    const fv = freeVariables(l)
    const varName = fv.has(r.varName) ? renameBoundVar(r, fv) : r.varName
    return fForall(varName, pullAnd(l, r.body))
  }
  if (l.tag === 'exists') {
    const fv = freeVariables(r)
    const varName = fv.has(l.varName) ? renameBoundVar(l, fv) : l.varName
    return fExists(varName, pullAnd(l.body, r))
  }
  if (r.tag === 'exists') {
    const fv = freeVariables(l)
    const varName = fv.has(r.varName) ? renameBoundVar(r, fv) : r.varName
    return fExists(varName, pullAnd(l, r.body))
  }
  return fAnd(l, r)
}

function pullOr(l: Formula, r: Formula): Formula {
  if (l.tag === 'forall') {
    const fv = freeVariables(r)
    const varName = fv.has(l.varName) ? renameBoundVar(l, fv) : l.varName
    return fForall(varName, pullOr(l.body, r))
  }
  if (r.tag === 'forall') {
    const fv = freeVariables(l)
    const varName = fv.has(r.varName) ? renameBoundVar(r, fv) : r.varName
    return fForall(varName, pullOr(l, r.body))
  }
  if (l.tag === 'exists') {
    const fv = freeVariables(r)
    const varName = fv.has(l.varName) ? renameBoundVar(l, fv) : l.varName
    return fExists(varName, pullOr(l.body, r))
  }
  if (r.tag === 'exists') {
    const fv = freeVariables(l)
    const varName = fv.has(r.varName) ? renameBoundVar(r, fv) : r.varName
    return fExists(varName, pullOr(l, r.body))
  }
  return fOr(l, r)
}

/**
 * Rename the bound variable of a quantified formula to avoid capturing
 * free variables in the `avoid` set.
 */
function renameBoundVar(q: { varName: string; body: Formula }, avoid: Set<string>): string {
  if (!avoid.has(q.varName)) return q.varName
  let i = 0
  let newName: string
  do {
    newName = `${q.varName}${i}`
    i++
  } while (avoid.has(newName))
  return newName
}

// ============================================================================
// Environment Creation
// ============================================================================

/**
 * Create a @dozo/core Environment with Proof Calculus axioms.
 */
export function createProofCalculusEnv(): Environment {
  const env = Environment.empty()

  // Prop : Sort 0
  env.axiom('Prop', eSort(lvlZero))

  // Proof : Prop -> Sort 0 (proofs map propositions to proofs)
  env.axiom('Proof', eSort(lvlSucc(lvlZero)))

  // Sequent : Prop -> Prop -> Prop (entailment relation)
  env.axiom('Sequent', eSort(lvlSucc(lvlZero)))

  return env
}

// ============================================================================
// Theorems
// ============================================================================

export function runProofCalculusTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Helper variables
  const A = fVar('A')
  const B = fVar('B')
  const C = fVar('C')

  // ========================================================================
  // Theorem 1: Law of Excluded Middle  A | ~A
  // ========================================================================
  {
    const lem = fOr(A, fNot(A))
    results.push({
      name: 'Law of Excluded Middle: A ∨ ¬A is a tautology',
      result: isTautology(lem),
    })
  }

  // ========================================================================
  // Theorem 2: Double Negation  ~~A <-> A
  // ========================================================================
  {
    const dne = fIff(fNot(fNot(A)), A)
    results.push({
      name: 'Double Negation: ¬¬A ↔ A is a tautology',
      result: isTautology(dne),
    })
  }

  // ========================================================================
  // Theorem 3: De Morgan  ~(A & B) <-> (~A | ~B)
  // ========================================================================
  {
    const deMorgan = fIff(
      fNot(fAnd(A, B)),
      fOr(fNot(A), fNot(B))
    )
    results.push({
      name: "De Morgan: ¬(A ∧ B) ↔ (¬A ∨ ¬B) is a tautology",
      result: isTautology(deMorgan),
    })
  }

  // ========================================================================
  // Theorem 4: Modus Ponens correctness
  // If (A -> B) and A, then B
  // ========================================================================
  {
    const vars = allAssignments(['A', 'B'])
    let modusPonensCorrect = true
    for (const a of vars) {
      const impAB = evaluate(fImplies(A, B), a)
      const aVal = evaluate(A, a)
      const bVal = evaluate(B, a)
      // Whenever A -> B is true and A is true, B must be true
      if (impAB && aVal && !bVal) {
        modusPonensCorrect = false
        break
      }
    }
    results.push({
      name: 'Modus Ponens: (A→B) ∧ A ⊢ B is correct',
      result: modusPonensCorrect,
    })
  }

  // ========================================================================
  // Theorem 5: CNF conversion preserves semantics
  // ========================================================================
  {
    const formula = fImplies(fAnd(A, B), fOr(A, C))
    const cnf = normalizeCNF(formula)
    const vars = allAssignments(['A', 'B', 'C'])
    const preserved = vars.every(a => evaluate(formula, a) === evaluate(cnf, a))
    results.push({
      name: 'CNF conversion preserves semantics',
      result: preserved,
    })
  }

  // ========================================================================
  // Theorem 6: DNF conversion preserves semantics
  // ========================================================================
  {
    const formula = fImplies(fAnd(A, B), fOr(A, C))
    const dnf = normalizeDNF(formula)
    const vars = allAssignments(['A', 'B', 'C'])
    const preserved = vars.every(a => evaluate(formula, a) === evaluate(dnf, a))
    results.push({
      name: 'DNF conversion preserves semantics',
      result: preserved,
    })
  }

  // ========================================================================
  // Theorem 7: Resolution soundness
  // If resolution says satisfiable and isTautology, they agree.
  // If resolution says unsatisfiable and isContradiction, they agree.
  // ========================================================================
  {
    // Test: unsatisfiable formula  A & ~A
    const unsat = fAnd(A, fNot(A))
    const resUnsat = resolution(unsat)
    const contra = isContradiction(unsat)
    const soundUnsat = resUnsat === false && contra === true

    // Test: satisfiable formula  A | ~A
    const sat = fOr(A, fNot(A))
    const resSat = resolution(sat)
    const taut = isTautology(sat)
    const soundSat = resSat === true && taut === true

    // Test: satisfiable contingent  A
    const cont = A
    const resCont = resolution(cont)
    const satisfiable = isSatisfiable(cont)
    const soundCont = resCont === true && satisfiable === true

    results.push({
      name: 'Resolution soundness: agrees with truth-table methods',
      result: soundUnsat && soundSat && soundCont,
    })
  }

  // ========================================================================
  // Theorem 8: Contrapositive  (A -> B) <-> (~B -> ~A)
  // ========================================================================
  {
    const contrapositive = fIff(
      fImplies(A, B),
      fImplies(fNot(B), fNot(A))
    )
    results.push({
      name: 'Contrapositive: (A→B) ↔ (¬B→¬A) is a tautology',
      result: isTautology(contrapositive),
    })
  }

  // ========================================================================
  // Theorem 9: Distributive  A&(B|C) <-> (A&B)|(A&C)
  // ========================================================================
  {
    const distrib = fIff(
      fAnd(A, fOr(B, C)),
      fOr(fAnd(A, B), fAnd(A, C))
    )
    results.push({
      name: 'Distributive: A∧(B∨C) ↔ (A∧B)∨(A∧C) is a tautology',
      result: isTautology(distrib),
    })
  }

  // ========================================================================
  // Theorem 10: Exportation  (A&B -> C) <-> (A -> (B -> C))
  // ========================================================================
  {
    const exportation = fIff(
      fImplies(fAnd(A, B), C),
      fImplies(A, fImplies(B, C))
    )
    results.push({
      name: 'Exportation: (A∧B→C) ↔ (A→(B→C)) is a tautology',
      result: isTautology(exportation),
    })
  }

  // ========================================================================
  // Theorem 11: Hypothetical Syllogism  (A->B)&(B->C) -> (A->C)
  // ========================================================================
  {
    const syllogism = fImplies(
      fAnd(fImplies(A, B), fImplies(B, C)),
      fImplies(A, C)
    )
    results.push({
      name: 'Hypothetical Syllogism: (A→B)∧(B→C) → (A→C) is a tautology',
      result: isTautology(syllogism),
    })
  }

  // ========================================================================
  // Theorem 12: Prenex normal form preserves semantics
  // ========================================================================
  {
    // Forall x. (Exists y. (x & y)) -- first-order formula
    // Since we evaluate quantifiers over booleans, this should work.
    const f = fForall('x', fExists('y', fAnd(fVar('x'), fVar('y'))))
    const pnf = prenexNormalForm(f)
    // Both should evaluate to the same value (false in this case:
    // forall x. exists y. x & y -- when x=false, no y makes x&y true)
    const domain = [true, false]
    const val1 = evaluate(f, new Map(), domain)
    const val2 = evaluate(pnf, new Map(), domain)
    results.push({
      name: 'Prenex normal form preserves semantics',
      result: val1 === val2,
    })
  }

  // ========================================================================
  // Theorem 13: Substitution correctness
  // ========================================================================
  {
    // (A | ~A) with A substituted for any variable is still a tautology
    const lem = fOr(A, fNot(A))
    const subbed = substitute(lem, 'A', B)
    results.push({
      name: 'Substitution: substituting in a tautology yields a tautology',
      result: isTautology(subbed),
    })
  }

  // ========================================================================
  // Theorem 14: Fresh variable generation
  // ========================================================================
  {
    const used = new Set(['x0', 'x1', 'x2'])
    const fresh = freshVariable(used)
    results.push({
      name: 'Fresh variable: generates a name not in the used set',
      result: !used.has(fresh) && fresh === 'x3',
    })
  }

  // ========================================================================
  // Theorem 15: Contradiction implies anything (Principle of Explosion)
  // ========================================================================
  {
    const explosion = fImplies(fAnd(A, fNot(A)), B)
    results.push({
      name: 'Principle of Explosion: (A∧¬A) → B is a tautology',
      result: isTautology(explosion),
    })
  }

  return results
}
