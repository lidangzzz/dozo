/**
 * Tests for Proof Complexity
 */

import { describe, it, expect } from 'vitest'
import {
  createProofComplexityEnv,
  pos,
  neg,
  negateLiteral,
  isComplementary,
  resolve,
  subsumes,
  isEmptyClause,
  emptyClause,
  resolutionRefutation,
  pigeonholeCNF,
  pigeonholeProofSizeLowerBound,
  cuttingPlaneAdd,
  cuttingPlaneMultiply,
  cuttingPlaneDivide,
  isFregeAxiom,
  verifyFregeProof,
  boundedExists,
  boundedForAll,
  craigInterpolation,
  resolutionProofSize,
  runProofComplexityTheorems,
  type Clause,
  type PropFormula,
  type FregeProof,
  type CuttingPlaneConstraint,
} from '../src/Logic/ProofComplexity'

describe('Proof Complexity', () => {
  it('should create environment', () => {
    const env = createProofComplexityEnv()
    expect(env.has('Resolution')).toBe(true)
    expect(env.has('FregeSystem')).toBe(true)
    expect(env.has('BoundedArithmetic')).toBe(true)
  })

  // --- Literals and clauses ---

  it('should create positive and negative literals', () => {
    const p = pos(1)
    expect(p.variable).toBe(1)
    expect(p.negated).toBe(false)

    const n = neg(1)
    expect(n.variable).toBe(1)
    expect(n.negated).toBe(true)
  })

  it('should negate literals', () => {
    const p = pos(1)
    const np = negateLiteral(p)
    expect(np.variable).toBe(1)
    expect(np.negated).toBe(true)

    const nn = negateLiteral(np)
    expect(nn.negated).toBe(false)
  })

  it('should detect complementary literals', () => {
    expect(isComplementary(pos(0), neg(0))).toBe(true)
    expect(isComplementary(neg(0), pos(0))).toBe(true)
    expect(isComplementary(pos(0), pos(0))).toBe(false)
    expect(isComplementary(pos(0), neg(1))).toBe(false)
  })

  // --- Resolution ---

  it('should resolve two unit clauses', () => {
    const result = resolve([pos(0)], [neg(0)], 0)
    expect(result).not.toBeNull()
    expect(isEmptyClause(result!)).toBe(true)
  })

  it('should resolve larger clauses', () => {
    // (x ∨ y) and (¬x ∨ z) resolves to (y ∨ z) on x
    const c1: Clause = [pos(0), pos(1)]
    const c2: Clause = [neg(0), pos(2)]
    const result = resolve(c1, c2, 0)
    expect(result).not.toBeNull()
    expect(result!.length).toBe(2)
    expect(result!.some(l => l.variable === 1 && !l.negated)).toBe(true)
    expect(result!.some(l => l.variable === 2 && !l.negated)).toBe(true)
  })

  it('should return null for non-resolvable clauses', () => {
    const c1: Clause = [pos(0), pos(1)]
    const c2: Clause = [pos(2), pos(3)]
    const result = resolve(c1, c2, 0)
    expect(result).toBeNull()
  })

  // --- Subsumption ---

  it('should check clause subsumption', () => {
    expect(subsumes([pos(0)], [pos(0), pos(1)])).toBe(true)
    expect(subsumes([pos(0), pos(1)], [pos(0)])).toBe(false)
    expect(subsumes([], [pos(0)])).toBe(true) // empty subsumes everything
    expect(subsumes([pos(0)], [pos(0)])).toBe(true)
  })

  // --- Resolution refutation ---

  it('should refute contradictory unit clauses', () => {
    const formula = [[pos(0)], [neg(0)]]
    const steps = resolutionRefutation(formula)
    expect(steps).toBeGreaterThanOrEqual(1)
  })

  it('should refute simple UNSAT formula', () => {
    // (x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ y) ∧ (¬x ∨ ¬y)
    const formula: Clause[] = [
      [pos(0), pos(1)],
      [pos(0), neg(1)],
      [neg(0), pos(1)],
      [neg(0), neg(1)],
    ]
    const steps = resolutionRefutation(formula)
    expect(steps).toBeGreaterThanOrEqual(1)
  })

  // --- Pigeonhole ---

  it('should generate correct PHP(2) CNF', () => {
    const cnf = pigeonholeCNF(2)
    // 3 pigeon clauses + 6 hole clauses = 9
    expect(cnf.length).toBe(9)
    // First 3 clauses should be pigeon clauses (all positive for one pigeon)
    expect(cnf[0].length).toBe(2) // 2 holes
    expect(cnf[1].length).toBe(2)
    expect(cnf[2].length).toBe(2)
  })

  it('should refute PHP(2)', () => {
    const cnf = pigeonholeCNF(2)
    const steps = resolutionRefutation(cnf, 5000)
    expect(steps).toBeGreaterThan(0)
  })

  it('should give exponential lower bound for PHP', () => {
    const bound = pigeonholeProofSizeLowerBound(5)
    expect(bound).toBeGreaterThanOrEqual(32)
  })

  // --- Cutting planes ---

  it('should perform cutting plane addition', () => {
    const c1: CuttingPlaneConstraint = { coefficients: [1, 0], rhs: 1 }
    const c2: CuttingPlaneConstraint = { coefficients: [0, 1], rhs: 2 }
    const sum = cuttingPlaneAdd(c1, c2)
    expect(sum.coefficients).toEqual([1, 1])
    expect(sum.rhs).toBe(3)
  })

  it('should perform cutting plane multiplication', () => {
    const c: CuttingPlaneConstraint = { coefficients: [1, 2], rhs: 3 }
    const result = cuttingPlaneMultiply(c, 2)
    expect(result.coefficients).toEqual([2, 4])
    expect(result.rhs).toBe(6)
  })

  it('should perform cutting plane division with rounding', () => {
    const c: CuttingPlaneConstraint = { coefficients: [3], rhs: 4 }
    const result = cuttingPlaneDivide(c, 3)
    expect(result.coefficients[0]).toBe(1)  // floor(3/3) = 1
    expect(result.rhs).toBe(2)              // ceil(4/3) = 2
  })

  // --- Frege systems ---

  it('should recognize axiom A -> (B -> A)', () => {
    const axiom: PropFormula = {
      tag: 'implies',
      left: { tag: 'var', name: 'A' },
      right: {
        tag: 'implies',
        left: { tag: 'var', name: 'B' },
        right: { tag: 'var', name: 'A' },
      },
    }
    expect(isFregeAxiom(axiom)).toBe(true)
  })

  it('should recognize axiom (A & B) -> A', () => {
    const axiom: PropFormula = {
      tag: 'implies',
      left: { tag: 'and', left: { tag: 'var', name: 'A' }, right: { tag: 'var', name: 'B' } },
      right: { tag: 'var', name: 'A' },
    }
    expect(isFregeAxiom(axiom)).toBe(true)
  })

  it('should recognize axiom ~~A -> A', () => {
    const axiom: PropFormula = {
      tag: 'implies',
      left: { tag: 'not', sub: { tag: 'not', sub: { tag: 'var', name: 'A' } } },
      right: { tag: 'var', name: 'A' },
    }
    expect(isFregeAxiom(axiom)).toBe(true)
  })

  it('should reject non-axiom formulas', () => {
    const nonAxiom: PropFormula = {
      tag: 'implies',
      left: { tag: 'var', name: 'A' },
      right: { tag: 'var', name: 'B' },
    }
    expect(isFregeAxiom(nonAxiom)).toBe(false)
  })

  it('should verify simple Frege proof', () => {
    const proof: FregeProof = {
      steps: [
        {
          formula: {
            tag: 'implies',
            left: { tag: 'var', name: 'A' },
            right: {
              tag: 'implies',
              left: { tag: 'var', name: 'B' },
              right: { tag: 'var', name: 'A' },
            },
          },
          justification: 'axiom',
        },
      ],
    }
    expect(verifyFregeProof(proof)).toBe(true)
  })

  // --- Bounded arithmetic ---

  it('should evaluate bounded existential', () => {
    expect(boundedExists(5, x => x === 3)).toBe(true)
    expect(boundedExists(3, x => x === 5)).toBe(false)
    expect(boundedExists(10, x => x % 3 === 0)).toBe(true)
  })

  it('should evaluate bounded universal', () => {
    expect(boundedForAll(5, x => x < 10)).toBe(true)
    expect(boundedForAll(5, x => x < 3)).toBe(false)
    expect(boundedForAll(3, x => x >= 0)).toBe(true)
  })

  // --- Interpolation ---

  it('should compute Craig interpolant', () => {
    const clausesA = [[pos(0)]]
    const clausesB = [[neg(0)]]
    const interpolant = craigInterpolation(clausesA, clausesB, [0])
    expect(interpolant).not.toBeNull()

    const assignment1 = new Map<number, boolean>()
    assignment1.set(0, true)
    expect(interpolant!(assignment1)).toBe(true)

    const assignment2 = new Map<number, boolean>()
    assignment2.set(0, false)
    expect(interpolant!(assignment2)).toBe(false)
  })

  // --- Theorems ---

  it('should pass all theorem tests', () => {
    const results = runProofComplexityTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
