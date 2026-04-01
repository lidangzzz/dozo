import { describe, it, expect } from 'vitest'
import {
  createProofTheoryEnv,
  pAtom,
  pTop,
  pBot,
  pNot,
  pAnd,
  pOr,
  pImplies,
  isTautology,
  isContradiction,
  isSatisfiable,
  entails,
  sequentCalculus,
  cutElimination,
  hilbertSystem,
  resolutionRefutation,
  deductionTheorem,
  isConsistent,
  normalizeProof,
  curryHoward,
  evalProp,
  naturalDeduction,
  runProofTheoryTheorems,
} from '../src/Logic/ProofTheory'

describe('Proof Theory', () => {
  const A = pAtom('A')
  const B = pAtom('B')
  const C = pAtom('C')

  it('creates environment', () => {
    const env = createProofTheoryEnv()
    expect(env.has('ProofTheory')).toBe(true)
    expect(env.has('NaturalDeduction')).toBe(true)
    expect(env.has('SequentCalculus')).toBe(true)
  })

  it('identity A -> A is tautology', () => {
    expect(isTautology(pImplies(A, A))).toBe(true)
  })

  it('excluded middle is tautology', () => {
    expect(isTautology(pOr(A, pNot(A)))).toBe(true)
  })

  it('A is not tautology', () => {
    expect(isTautology(A)).toBe(false)
  })

  it('A & ~A is contradiction', () => {
    expect(isContradiction(pAnd(A, pNot(A)))).toBe(true)
  })

  it('A is satisfiable', () => {
    expect(isSatisfiable(A)).toBe(true)
  })

  it('entailment: A |= A', () => {
    expect(entails(A, A)).toBe(true)
  })

  it('natural deduction: proves identity', () => {
    const proof = {
      tag: 'implIntro' as const,
      discharged: 'x',
      body: { tag: 'assumption' as const, name: 'x' },
    }
    expect(naturalDeduction(proof, pImplies(A, A))).toBe(true)
  })

  it('sequent calculus: identity', () => {
    expect(sequentCalculus({ left: [], right: [pImplies(A, A)] })).toBe(true)
  })

  it('sequent calculus: excluded middle', () => {
    expect(sequentCalculus({ left: [], right: [pOr(A, pNot(A))] })).toBe(true)
  })

  it('sequent calculus: contrapositive', () => {
    const cp = pImplies(pImplies(A, B), pImplies(pNot(B), pNot(A)))
    expect(sequentCalculus({ left: [], right: [cp] })).toBe(true)
  })

  it('sequent calculus: distributive law', () => {
    const dist = pImplies(pAnd(A, pOr(B, C)), pOr(pAnd(A, B), pAnd(A, C)))
    expect(sequentCalculus({ left: [], right: [dist] })).toBe(true)
  })

  it('cut elimination for A -> A', () => {
    expect(cutElimination(pImplies(A, A))).toBe(true)
  })

  it('cut elimination for De Morgan', () => {
    const dm = pImplies(pNot(pAnd(A, B)), pOr(pNot(A), pNot(B)))
    expect(cutElimination(dm)).toBe(true)
  })

  it('Hilbert system: identity is provable', () => {
    expect(hilbertSystem(pImplies(A, A))).toBe(true)
  })

  it('resolution: excluded middle not refuted', () => {
    expect(!resolutionRefutation(pOr(A, pNot(A)))).toBe(true)
  })

  it('resolution: A is not a tautology', () => {
    expect(resolutionRefutation(A)).toBe(true)
  })

  it('deduction theorem', () => {
    expect(deductionTheorem(A, B, pImplies(A, B))).toBe(true)
  })

  it('consistency', () => {
    expect(isConsistent()).toBe(true)
  })

  it('proof normalization removes detour', () => {
    const detour = {
      tag: 'andElimLeft' as const,
      sub: {
        tag: 'andIntro' as const,
        left: { tag: 'assumption' as const, name: 'x' },
        right: { tag: 'assumption' as const, name: 'y' },
      },
    }
    const norm = normalizeProof(detour)
    expect(norm.tag).toBe('assumption')
    if (norm.tag === 'assumption') expect(norm.name).toBe('x')
  })

  it('Curry-Howard: identity term', () => {
    const idTerm = {
      tag: 'lambda' as const,
      varName: 'x',
      varType: A,
      body: { tag: 'var' as const, name: 'x' },
    }
    expect(curryHoward(idTerm)).toBe(true)
  })

  it('evaluation: basic truth values', () => {
    const tt = new Map([['A', true], ['B', true]])
    expect(evalProp(pAnd(A, B), tt)).toBe(true)
    expect(evalProp(pOr(A, B), tt)).toBe(true)
    expect(evalProp(pNot(A), tt)).toBe(false)
    expect(evalProp(pImplies(A, B), tt)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runProofTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
