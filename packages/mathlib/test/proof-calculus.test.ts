/**
 * Tests for Proof Calculus module (Natural Deduction)
 */

import { describe, it, expect } from 'vitest'
import {
  createProofCalculusEnv,
  // Formula types
  type Formula,
  // Smart constructors
  fVar,
  fNot,
  fAnd,
  fOr,
  fImplies,
  fIff,
  fForall,
  fExists,
  // Variable operations
  freeVariables,
  freshVariable,
  substitute,
  formulaEq,
  formulaToString,
  // Evaluation
  evaluate,
  allAssignments,
  truthTable,
  type TruthTable,
  // Propositional checks
  isTautology,
  isContradiction,
  isContingent,
  isSatisfiable,
  // Deduction
  deduce,
  // Normal forms
  normalizeCNF,
  normalizeDNF,
  toNNF,
  prenexNormalForm,
  // Resolution
  resolution,
  // Proof
  prove,
  // Theorems runner
  runProofCalculusTheorems,
} from '../src/Logic/ProofCalculus'

describe('ProofCalculus: Environment', () => {
  it('should create environment with Prop, Proof, Sequent axioms', () => {
    const env = createProofCalculusEnv()
    expect(env.has('Prop')).toBe(true)
    expect(env.has('Proof')).toBe(true)
    expect(env.has('Sequent')).toBe(true)
  })

  it('should have all axioms marked as axioms (no definitions)', () => {
    const env = createProofCalculusEnv()
    for (const name of ['Prop', 'Proof', 'Sequent']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('ProofCalculus: Formula constructors', () => {
  it('should construct variable formulas', () => {
    const f = fVar('A')
    expect(f.tag).toBe('var')
    expect(f.name).toBe('A')
  })

  it('should construct negation', () => {
    const f = fNot(fVar('A'))
    expect(f.tag).toBe('not')
  })

  it('should construct binary connectives', () => {
    expect(fAnd(fVar('A'), fVar('B')).tag).toBe('and')
    expect(fOr(fVar('A'), fVar('B')).tag).toBe('or')
    expect(fImplies(fVar('A'), fVar('B')).tag).toBe('implies')
    expect(fIff(fVar('A'), fVar('B')).tag).toBe('iff')
  })

  it('should construct quantified formulas', () => {
    expect(fForall('x', fVar('x')).tag).toBe('forall')
    expect(fExists('x', fVar('x')).tag).toBe('exists')
  })
})

describe('ProofCalculus: freeVariables', () => {
  it('should collect variables from a simple formula', () => {
    const f = fAnd(fVar('A'), fVar('B'))
    expect(freeVariables(f)).toEqual(new Set(['A', 'B']))
  })

  it('should handle nested formulas', () => {
    const f = fOr(fAnd(fVar('A'), fVar('B')), fNot(fVar('C')))
    expect(freeVariables(f)).toEqual(new Set(['A', 'B', 'C']))
  })

  it('should exclude bound variables in quantifiers', () => {
    const f = fForall('x', fAnd(fVar('x'), fVar('y')))
    expect(freeVariables(f)).toEqual(new Set(['y']))
  })

  it('should handle shadowed bound variables', () => {
    const f = fExists('x', fForall('x', fVar('x')))
    // The inner forall shadows the outer exists
    expect(freeVariables(f)).toEqual(new Set())
  })
})

describe('ProofCalculus: freshVariable', () => {
  it('should generate a fresh name not in the used set', () => {
    const used = new Set(['x0', 'x1', 'x2'])
    expect(freshVariable(used)).toBe('x3')
  })

  it('should generate x0 when nothing is used', () => {
    expect(freshVariable(new Set())).toBe('x0')
  })

  it('should skip gaps', () => {
    const used = new Set(['x0', 'x2'])
    expect(freshVariable(used)).toBe('x1')
  })
})

describe('ProofCalculus: substitute', () => {
  it('should substitute a variable', () => {
    const f = fAnd(fVar('A'), fVar('B'))
    const result = substitute(f, 'A', fVar('C'))
    expect(formulaEq(result, fAnd(fVar('C'), fVar('B')))).toBe(true)
  })

  it('should substitute in nested formulas', () => {
    const f = fImplies(fVar('A'), fVar('A'))
    const result = substitute(f, 'A', fVar('B'))
    expect(formulaEq(result, fImplies(fVar('B'), fVar('B')))).toBe(true)
  })

  it('should not substitute inside a quantifier that binds the same name', () => {
    const f = fForall('A', fAnd(fVar('A'), fVar('B')))
    const result = substitute(f, 'A', fVar('C'))
    // A is bound by forall, so A inside the body is not substituted; B is untouched
    expect(formulaEq(result, fForall('A', fAnd(fVar('A'), fVar('B'))))).toBe(true)
  })
})

describe('ProofCalculus: formulaEq', () => {
  it('should find identical formulas equal', () => {
    expect(formulaEq(fVar('A'), fVar('A'))).toBe(true)
  })

  it('should find different formulas unequal', () => {
    expect(formulaEq(fVar('A'), fVar('B'))).toBe(false)
  })

  it('should compare structural equality deeply', () => {
    const a = fAnd(fImplies(fVar('A'), fVar('B')), fNot(fVar('C')))
    const b = fAnd(fImplies(fVar('A'), fVar('B')), fNot(fVar('C')))
    expect(formulaEq(a, b)).toBe(true)
  })
})

describe('ProofCalculus: formulaToString', () => {
  it('should render a variable', () => {
    expect(formulaToString(fVar('A'))).toBe('A')
  })

  it('should render negation', () => {
    expect(formulaToString(fNot(fVar('A')))).toBe('¬A')
  })

  it('should render binary connectives with parentheses', () => {
    expect(formulaToString(fAnd(fVar('A'), fVar('B')))).toBe('(A ∧ B)')
  })

  it('should render quantifiers', () => {
    expect(formulaToString(fForall('x', fVar('x')))).toBe('∀x. x')
  })
})

describe('ProofCalculus: evaluate', () => {
  it('should evaluate variables from the assignment', () => {
    const a = new Map([['A', true]])
    expect(evaluate(fVar('A'), a)).toBe(true)
    expect(evaluate(fVar('A'), new Map([['A', false]]))).toBe(false)
  })

  it('should default unset variables to false', () => {
    expect(evaluate(fVar('X'), new Map())).toBe(false)
  })

  it('should evaluate negation', () => {
    const a = new Map([['A', true]])
    expect(evaluate(fNot(fVar('A')), a)).toBe(false)
  })

  it('should evaluate conjunction', () => {
    const tt = new Map([['A', true], ['B', true]])
    const tf = new Map([['A', true], ['B', false]])
    expect(evaluate(fAnd(fVar('A'), fVar('B')), tt)).toBe(true)
    expect(evaluate(fAnd(fVar('A'), fVar('B')), tf)).toBe(false)
  })

  it('should evaluate disjunction', () => {
    const ff = new Map([['A', false], ['B', false]])
    expect(evaluate(fOr(fVar('A'), fVar('B')), ff)).toBe(false)
  })

  it('should evaluate implication', () => {
    const tf = new Map([['A', true], ['B', false]])
    expect(evaluate(fImplies(fVar('A'), fVar('B')), tf)).toBe(false)
    const ft = new Map([['A', false], ['B', true]])
    expect(evaluate(fImplies(fVar('A'), fVar('B')), ft)).toBe(true)
  })

  it('should evaluate biconditional', () => {
    const tt = new Map([['A', true], ['B', true]])
    const ff = new Map([['A', false], ['B', false]])
    const tf = new Map([['A', true], ['B', false]])
    expect(evaluate(fIff(fVar('A'), fVar('B')), tt)).toBe(true)
    expect(evaluate(fIff(fVar('A'), fVar('B')), ff)).toBe(true)
    expect(evaluate(fIff(fVar('A'), fVar('B')), tf)).toBe(false)
  })

  it('should evaluate quantifiers over a domain', () => {
    const f = fForall('x', fVar('x'))
    expect(evaluate(f, new Map(), [true, false])).toBe(false)
    expect(evaluate(f, new Map(), [true])).toBe(true)

    const g = fExists('x', fVar('x'))
    expect(evaluate(g, new Map(), [true, false])).toBe(true)
    expect(evaluate(g, new Map(), [false])).toBe(false)
  })
})

describe('ProofCalculus: allAssignments', () => {
  it('should generate a single empty assignment for no variables', () => {
    const result = allAssignments([])
    expect(result).toHaveLength(1)
    expect(result[0].size).toBe(0)
  })

  it('should generate 2^n assignments for n variables', () => {
    expect(allAssignments(['A'])).toHaveLength(2)
    expect(allAssignments(['A', 'B'])).toHaveLength(4)
    expect(allAssignments(['A', 'B', 'C'])).toHaveLength(8)
  })

  it('should cover all combinations', () => {
    const assignments = allAssignments(['A', 'B'])
    const combos = assignments.map(a => `${a.get('A')},${a.get('B')}`)
    expect(combos).toContain('true,true')
    expect(combos).toContain('true,false')
    expect(combos).toContain('false,true')
    expect(combos).toContain('false,false')
  })
})

describe('ProofCalculus: truthTable', () => {
  it('should build a truth table with correct structure', () => {
    const tt = truthTable(fAnd(fVar('A'), fVar('B')))
    expect(tt.variables).toEqual(['A', 'B'])
    expect(tt.rows).toHaveLength(4)
  })

  it('should compute correct values for AND', () => {
    const tt = truthTable(fAnd(fVar('A'), fVar('B')))
    const trueCount = tt.rows.filter(r => r.value).length
    expect(trueCount).toBe(1) // only A=true, B=true
  })
})

describe('ProofCalculus: isTautology', () => {
  it('should recognise excluded middle as a tautology', () => {
    expect(isTautology(fOr(fVar('A'), fNot(fVar('A'))))).toBe(true)
  })

  it('should recognise a non-tautology', () => {
    expect(isTautology(fAnd(fVar('A'), fVar('B')))).toBe(false)
  })

  it('should recognise implication with false antecedent', () => {
    expect(isTautology(fImplies(fNot(fVar('A')), fVar('A')))).toBe(false)
  })
})

describe('ProofCalculus: isContradiction', () => {
  it('should recognise A & ~A as a contradiction', () => {
    expect(isContradiction(fAnd(fVar('A'), fNot(fVar('A'))))).toBe(true)
  })

  it('should not label a tautology as a contradiction', () => {
    expect(isContradiction(fOr(fVar('A'), fNot(fVar('A'))))).toBe(false)
  })
})

describe('ProofCalculus: isContingent', () => {
  it('should recognise a contingent formula', () => {
    expect(isContingent(fVar('A'))).toBe(true)
  })

  it('should not label a tautology as contingent', () => {
    expect(isContingent(fOr(fVar('A'), fNot(fVar('A'))))).toBe(false)
  })
})

describe('ProofCalculus: isSatisfiable', () => {
  it('should recognise satisfiable formulas', () => {
    expect(isSatisfiable(fVar('A'))).toBe(true)
    expect(isSatisfiable(fAnd(fVar('A'), fVar('B')))).toBe(true)
  })

  it('should recognise unsatisfiable formulas', () => {
    expect(isSatisfiable(fAnd(fVar('A'), fNot(fVar('A'))))).toBe(false)
  })
})

describe('ProofCalculus: deduce (modus ponens)', () => {
  it('should correctly deduce B when A -> B and A are true', () => {
    const imp = fImplies(fVar('A'), fVar('B'))
    const ant = fVar('A')
    const assignment = new Map([['A', true], ['B', true]])
    expect(deduce(imp, ant, assignment)).toBe(true)
  })

  it('should return true vacuously when antecedent is false', () => {
    const imp = fImplies(fVar('A'), fVar('B'))
    const ant = fVar('A')
    const assignment = new Map([['A', false], ['B', false]])
    expect(deduce(imp, ant, assignment)).toBe(true)
  })

  it('should fail when A is true but B is false', () => {
    const imp = fImplies(fVar('A'), fVar('B'))
    const ant = fVar('A')
    const assignment = new Map([['A', true], ['B', false]])
    expect(deduce(imp, ant, assignment)).toBe(false)
  })

  it('should return false for non-implication formulas', () => {
    const notImpl = fAnd(fVar('A'), fVar('B'))
    expect(deduce(notImpl, fVar('A'), new Map())).toBe(false)
  })
})

describe('ProofCalculus: Normal Forms', () => {
  it('should convert a simple formula to NNF', () => {
    const f = fNot(fAnd(fVar('A'), fVar('B')))
    const nnf = toNNF(f)
    // !(A & B) becomes !A | !B
    expect(formulaEq(nnf, fOr(fNot(fVar('A')), fNot(fVar('B'))))).toBe(true)
  })

  it('should eliminate double negation in NNF', () => {
    const f = fNot(fNot(fVar('A')))
    const nnf = toNNF(f)
    expect(formulaEq(nnf, fVar('A'))).toBe(true)
  })

  it('should convert implication to OR in NNF', () => {
    const f = fImplies(fVar('A'), fVar('B'))
    const nnf = toNNF(f)
    // A -> B becomes !A | B
    expect(formulaEq(nnf, fOr(fNot(fVar('A')), fVar('B')))).toBe(true)
  })

  it('should produce CNF that preserves semantics', () => {
    const formulas: Formula[] = [
      fImplies(fVar('A'), fVar('B')),
      fAnd(fVar('A'), fOr(fVar('B'), fVar('C'))),
      fOr(fVar('A'), fAnd(fVar('B'), fVar('C'))),
    ]
    for (const f of formulas) {
      const cnf = normalizeCNF(f)
      const vars = Array.from(freeVariables(f)).sort()
      const assignments = allAssignments(vars)
      for (const a of assignments) {
        expect(evaluate(f, a)).toBe(evaluate(cnf, a))
      }
    }
  })

  it('should produce DNF that preserves semantics', () => {
    const formulas: Formula[] = [
      fImplies(fVar('A'), fVar('B')),
      fAnd(fVar('A'), fOr(fVar('B'), fVar('C'))),
      fOr(fVar('A'), fAnd(fVar('B'), fVar('C'))),
    ]
    for (const f of formulas) {
      const dnf = normalizeDNF(f)
      const vars = Array.from(freeVariables(f)).sort()
      const assignments = allAssignments(vars)
      for (const a of assignments) {
        expect(evaluate(f, a)).toBe(evaluate(dnf, a))
      }
    }
  })
})

describe('ProofCalculus: resolution', () => {
  it('should find tautologies satisfiable', () => {
    expect(resolution(fOr(fVar('A'), fNot(fVar('A'))))).toBe(true)
  })

  it('should find contradictions unsatisfiable', () => {
    expect(resolution(fAnd(fVar('A'), fNot(fVar('A'))))).toBe(false)
  })

  it('should find contingent formulas satisfiable', () => {
    expect(resolution(fVar('A'))).toBe(true)
  })

  it('should handle complex satisfiable formulas', () => {
    // (A | B) & (A | ~B) entails A must be true
    const sat_f = fAnd(fOr(fVar('A'), fVar('B')), fOr(fVar('A'), fNot(fVar('B'))))
    expect(resolution(sat_f)).toBe(true)
  })

  it('should handle complex unsatisfiable formulas', () => {
    // (A | B) & (~A) & (~B) is unsat
    const unsat_f = fAnd(fAnd(fOr(fVar('A'), fVar('B')), fNot(fVar('A'))), fNot(fVar('B')))
    expect(resolution(unsat_f)).toBe(false)
  })
})

describe('ProofCalculus: prove', () => {
  it('should prove tautologies', () => {
    expect(prove(fOr(fVar('A'), fNot(fVar('A'))))).toBe(true)
  })

  it('should not prove non-tautologies', () => {
    expect(prove(fAnd(fVar('A'), fVar('B')))).toBe(false)
  })

  it('should prove contrapositive', () => {
    const contrapositive = fIff(
      fImplies(fVar('A'), fVar('B')),
      fImplies(fNot(fVar('B')), fNot(fVar('A')))
    )
    expect(prove(contrapositive)).toBe(true)
  })
})

describe('ProofCalculus: prenexNormalForm', () => {
  it('should move quantifiers to the front', () => {
    // A & (Forall x. P(x)) becomes Forall x. (A & P(x))
    const f = fAnd(fVar('A'), fForall('x', fVar('x')))
    const pnf = prenexNormalForm(f)
    expect(pnf.tag === 'forall').toBe(true)
  })

  it('should preserve semantics for first-order formulas', () => {
    const f = fImplies(fForall('x', fVar('x')), fExists('y', fVar('y')))
    const pnf = prenexNormalForm(f)
    const domain = [true, false]
    const val1 = evaluate(f, new Map(), domain)
    const val2 = evaluate(pnf, new Map(), domain)
    expect(val1).toBe(val2)
  })
})

describe('ProofCalculus: runProofCalculusTheorems', () => {
  it('should return a non-empty array of results', () => {
    const results = runProofCalculusTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 12 theorems', () => {
    const results = runProofCalculusTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
  })

  it('should have all theorems pass', () => {
    const results = runProofCalculusTheorems()
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })

  it('should include Law of Excluded Middle theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Excluded Middle'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Double Negation theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Double Negation'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include De Morgan theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('De Morgan'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Modus Ponens theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Modus Ponens'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include CNF conversion theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('CNF'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include DNF conversion theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('DNF'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Resolution soundness theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Resolution'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Contrapositive theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Contrapositive'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Distributive theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Distributive'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Exportation theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Exportation'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Hypothetical Syllogism theorem', () => {
    const results = runProofCalculusTheorems()
    const thm = results.find(r => r.name.includes('Syllogism'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })
})
