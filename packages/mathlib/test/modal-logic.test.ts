/**
 * Tests for Modal Logic module (Kripke semantics)
 */

import { describe, it, expect } from 'vitest'
import {
  createModalLogicEnv,
  // Types
  type ModalFormula,
  type KripkeFrame,
  // Smart constructors
  atom,
  mNot,
  mAnd,
  mOr,
  mImplies,
  mBox,
  mDiamond,
  // Helpers
  modalAtoms,
  modalFormulaEq,
  modalFormulaToString,
  // Evaluation
  evalModal,
  // Frame property checks
  isReflexive,
  isTransitive,
  isSymmetric,
  isEquivalenceRelation,
  // Validity checking
  isValidInFrame,
  isTautologyK,
  isTautologyS4,
  isTautologyS5,
  // Axioms and rules
  boxDistributivity,
  modalModusPonens,
  necessitation,
  // Bisimulation
  bisimulationCheck,
  // Theorems runner
  runModalLogicTheorems,
} from '../src/Logic/ModalLogic'

// ============================================================================
// Helpers
// ============================================================================

function makeFrame(
  worlds: number[],
  relations: [number, number][],
  valuation: [number, string[]][]
): KripkeFrame {
  const vMap = new Map<number, Set<string>>()
  for (const [w, atoms] of valuation) {
    vMap.set(w, new Set(atoms))
  }
  return { worlds, relations, valuation: vMap }
}

describe('ModalLogic: Environment', () => {
  it('should create environment with KripkeFrame, ModalFormula, Accessibility axioms', () => {
    const env = createModalLogicEnv()
    expect(env.has('KripkeFrame')).toBe(true)
    expect(env.has('ModalFormula')).toBe(true)
    expect(env.has('Accessibility')).toBe(true)
  })

  it('should have all axioms marked as axioms (no definitions)', () => {
    const env = createModalLogicEnv()
    for (const name of ['KripkeFrame', 'ModalFormula', 'Accessibility']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('ModalLogic: Formula constructors', () => {
  it('should construct atom formulas', () => {
    const f = atom('p')
    expect(f.tag).toBe('atom')
    expect(f.name).toBe('p')
  })

  it('should construct negation', () => {
    const f = mNot(atom('p'))
    expect(f.tag).toBe('not')
    expect(f.sub.tag).toBe('atom')
  })

  it('should construct binary connectives', () => {
    expect(mAnd(atom('p'), atom('q')).tag).toBe('and')
    expect(mOr(atom('p'), atom('q')).tag).toBe('or')
    expect(mImplies(atom('p'), atom('q')).tag).toBe('implies')
  })

  it('should construct modal operators', () => {
    expect(mBox(atom('p')).tag).toBe('box')
    expect(mDiamond(atom('p')).tag).toBe('diamond')
  })
})

describe('ModalLogic: modalAtoms', () => {
  it('should collect atoms from a simple formula', () => {
    const f = mAnd(atom('p'), atom('q'))
    expect(modalAtoms(f)).toEqual(new Set(['p', 'q']))
  })

  it('should collect atoms from nested modal formulas', () => {
    const f = mBox(mOr(atom('p'), mDiamond(atom('q'))))
    expect(modalAtoms(f)).toEqual(new Set(['p', 'q']))
  })

  it('should handle single atom', () => {
    expect(modalAtoms(atom('p'))).toEqual(new Set(['p']))
  })
})

describe('ModalLogic: modalFormulaEq', () => {
  it('should find identical formulas equal', () => {
    expect(modalFormulaEq(atom('p'), atom('p'))).toBe(true)
  })

  it('should find different atoms unequal', () => {
    expect(modalFormulaEq(atom('p'), atom('q'))).toBe(false)
  })

  it('should compare modal formulas deeply', () => {
    const a = mImplies(mBox(atom('p')), mDiamond(atom('q')))
    const b = mImplies(mBox(atom('p')), mDiamond(atom('q')))
    expect(modalFormulaEq(a, b)).toBe(true)
  })

  it('should find structurally different formulas unequal', () => {
    const a = mBox(atom('p'))
    const b = mDiamond(atom('p'))
    expect(modalFormulaEq(a, b)).toBe(false)
  })
})

describe('ModalLogic: modalFormulaToString', () => {
  it('should render an atom', () => {
    expect(modalFormulaToString(atom('p'))).toBe('p')
  })

  it('should render negation', () => {
    expect(modalFormulaToString(mNot(atom('p')))).toBe('¬p')
  })

  it('should render binary connectives with parentheses', () => {
    expect(modalFormulaToString(mAnd(atom('p'), atom('q')))).toBe('(p ∧ q)')
  })

  it('should render box', () => {
    expect(modalFormulaToString(mBox(atom('p')))).toBe('□p')
  })

  it('should render diamond', () => {
    expect(modalFormulaToString(mDiamond(atom('p')))).toBe('◇p')
  })
})

describe('ModalLogic: evalModal (basic evaluation)', () => {
  // Simple frame: world 0, relation 0->0, p is true at 0
  const simpleFrame = makeFrame([0], [[0, 0]], [[0, ['p']]])

  it('should evaluate atom as true when in valuation', () => {
    expect(evalModal(simpleFrame, 0, atom('p'))).toBe(true)
  })

  it('should evaluate atom as false when not in valuation', () => {
    expect(evalModal(simpleFrame, 0, atom('q'))).toBe(false)
  })

  it('should evaluate negation', () => {
    expect(evalModal(simpleFrame, 0, mNot(atom('p')))).toBe(false)
    expect(evalModal(simpleFrame, 0, mNot(atom('q')))).toBe(true)
  })

  it('should evaluate conjunction', () => {
    expect(evalModal(simpleFrame, 0, mAnd(atom('p'), atom('p')))).toBe(true)
    expect(evalModal(simpleFrame, 0, mAnd(atom('p'), atom('q')))).toBe(false)
  })

  it('should evaluate disjunction', () => {
    expect(evalModal(simpleFrame, 0, mOr(atom('p'), atom('q')))).toBe(true)
    expect(evalModal(simpleFrame, 0, mOr(atom('q'), atom('q')))).toBe(false)
  })

  it('should evaluate implication', () => {
    // p -> p is true
    expect(evalModal(simpleFrame, 0, mImplies(atom('p'), atom('p')))).toBe(true)
    // p -> q is false (p true, q false)
    expect(evalModal(simpleFrame, 0, mImplies(atom('p'), atom('q')))).toBe(false)
    // q -> p is true (q false)
    expect(evalModal(simpleFrame, 0, mImplies(atom('q'), atom('p')))).toBe(true)
  })
})

describe('ModalLogic: evalModal (box and diamond)', () => {
  // Two-world frame: 0 -> 1, 0 -> 0
  //   0: p true;  1: q true
  const twoWorldFrame = makeFrame(
    [0, 1],
    [[0, 0], [0, 1]],
    [[0, ['p']], [1, ['q']]]
  )

  it('should evaluate Box p at world 0: p must be true at 0 and 1', () => {
    // p is true at 0 but false at 1 => Box p is false at 0
    expect(evalModal(twoWorldFrame, 0, mBox(atom('p')))).toBe(false)
  })

  it('should evaluate Box p at world 1: no successors => vacuously true', () => {
    // World 1 has no outgoing edges, so Box p is vacuously true at 1
    expect(evalModal(twoWorldFrame, 1, mBox(atom('p')))).toBe(true)
  })

  it('should evaluate Diamond q at world 0: q is true at 1', () => {
    // 0 sees 0 (q false) and 1 (q true), so Diamond q is true
    expect(evalModal(twoWorldFrame, 0, mDiamond(atom('q')))).toBe(true)
  })

  it('should evaluate Diamond q at world 1: no successors => false', () => {
    expect(evalModal(twoWorldFrame, 1, mDiamond(atom('q')))).toBe(false)
  })

  it('should evaluate Box atom with no successors as vacuously true', () => {
    // Isolated world frame
    const isolatedFrame = makeFrame([0], [], [[0, ['p']]])
    expect(evalModal(isolatedFrame, 0, mBox(atom('q')))).toBe(true)
  })

  it('should evaluate Diamond atom with no successors as false', () => {
    const isolatedFrame = makeFrame([0], [], [[0, ['p']]])
    expect(evalModal(isolatedFrame, 0, mDiamond(atom('p')))).toBe(false)
  })
})

describe('ModalLogic: evalModal (complex formulas)', () => {
  // Three-world frame: 0->1, 1->2
  //   0: p true;  1: p true;  2: q true
  const threeWorldFrame = makeFrame(
    [0, 1, 2],
    [[0, 1], [1, 2]],
    [[0, ['p']], [1, ['p']], [2, ['q']]]
  )

  it('should evaluate Box(Box p) at world 0', () => {
    // World 0 sees 1; Box p at 1: 1 sees 2; p is false at 2 => Box p false at 1
    // So Box(Box p) is false at 0
    expect(evalModal(threeWorldFrame, 0, mBox(mBox(atom('p'))))).toBe(false)
  })

  it('should evaluate Box p at world 1', () => {
    // 1 sees 2; p is false at 2 => Box p false at 1
    expect(evalModal(threeWorldFrame, 1, mBox(atom('p')))).toBe(false)
  })

  it('should evaluate Diamond(Diamond q) at world 0', () => {
    // 0 sees 1; Diamond q at 1: 1 sees 2, q true at 2 => Diamond q true at 1
    // So Diamond(Diamond q) true at 0
    expect(evalModal(threeWorldFrame, 0, mDiamond(mDiamond(atom('q'))))).toBe(true)
  })
})

describe('ModalLogic: Frame properties', () => {
  it('should detect reflexive frames', () => {
    const reflexive = makeFrame([0, 1], [[0, 0], [1, 1]], [[0, []], [1, []]])
    expect(isReflexive(reflexive)).toBe(true)
  })

  it('should detect non-reflexive frames', () => {
    const nonReflexive = makeFrame([0, 1], [[0, 1]], [[0, []], [1, []]])
    expect(isReflexive(nonReflexive)).toBe(false)
  })

  it('should detect transitive frames', () => {
    const transitive = makeFrame(
      [0, 1, 2],
      [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]],
      [[0, []], [1, []], [2, []]]
    )
    expect(isTransitive(transitive)).toBe(true)
  })

  it('should detect non-transitive frames', () => {
    const nonTransitive = makeFrame(
      [0, 1, 2],
      [[0, 1], [1, 2]],
      [[0, []], [1, []], [2, []]]
    )
    expect(isTransitive(nonTransitive)).toBe(false)
  })

  it('should detect symmetric frames', () => {
    const symmetric = makeFrame([0, 1], [[0, 1], [1, 0]], [[0, []], [1, []]])
    expect(isSymmetric(symmetric)).toBe(true)
  })

  it('should detect non-symmetric frames', () => {
    const nonSymmetric = makeFrame([0, 1], [[0, 1]], [[0, []], [1, []]])
    expect(isSymmetric(nonSymmetric)).toBe(false)
  })

  it('should detect equivalence relation frames', () => {
    const eqFrame = makeFrame(
      [0, 1],
      [[0, 0], [0, 1], [1, 0], [1, 1]],
      [[0, []], [1, []]]
    )
    expect(isEquivalenceRelation(eqFrame)).toBe(true)
  })

  it('should detect non-equivalence relation frames', () => {
    const nonEqFrame = makeFrame(
      [0, 1],
      [[0, 0], [0, 1], [1, 1]],
      [[0, []], [1, []]]
    )
    expect(isEquivalenceRelation(nonEqFrame)).toBe(false)
  })
})

describe('ModalLogic: isValidInFrame', () => {
  const frame = makeFrame(
    [0, 1],
    [[0, 1]],
    [[0, ['p']], [1, ['q']]]
  )

  it('should find p->p valid in all worlds', () => {
    expect(isValidInFrame(frame, mImplies(atom('p'), atom('p')))).toBe(true)
  })

  it('should find p not valid (false at world 1)', () => {
    expect(isValidInFrame(frame, atom('p'))).toBe(false)
  })
})

describe('ModalLogic: K axiom (boxDistributivity)', () => {
  it('should hold in a simple two-world frame', () => {
    const frame = makeFrame(
      [0, 1],
      [[0, 1]],
      [[0, ['p']], [1, ['q']]]
    )
    expect(boxDistributivity(atom('p'), atom('q'), frame)).toBe(true)
  })

  it('should hold in a reflexive single-world frame', () => {
    const frame = makeFrame([0], [[0, 0]], [[0, ['p', 'q']]])
    expect(boxDistributivity(atom('p'), atom('q'), frame)).toBe(true)
  })

  it('should hold in a frame with no relations', () => {
    const frame = makeFrame([0, 1], [], [[0, ['p']], [1, ['q']]])
    expect(boxDistributivity(atom('p'), atom('q'), frame)).toBe(true)
  })
})

describe('ModalLogic: modalModusPonens', () => {
  it('should always return true', () => {
    expect(modalModusPonens(atom('p'), atom('q'))).toBe(true)
    expect(modalModusPonens(mBox(atom('p')), atom('q'))).toBe(true)
  })
})

describe('ModalLogic: necessitation', () => {
  it('should hold for a tautology-like formula p->p', () => {
    const frames = [
      makeFrame([0], [[0, 0]], [[0, ['p']]]),
      makeFrame([0, 1], [[0, 1]], [[0, ['p']], [1, ['q']]]),
    ]
    // p->p is valid in all frames (always true regardless of valuation)
    expect(necessitation(mImplies(atom('p'), atom('p')), frames)).toBe(true)
  })
})

describe('ModalLogic: isTautologyK', () => {
  const frames = [
    makeFrame([0], [[0, 0]], [[0, ['p']]]),
    makeFrame([0, 1], [[0, 1]], [[0, ['p']], [1, ['q']]]),
  ]

  it('should find K axiom valid across all frames', () => {
    const kAxiom = mImplies(
      mBox(mImplies(atom('p'), atom('q'))),
      mImplies(mBox(atom('p')), mBox(atom('q')))
    )
    expect(isTautologyK(kAxiom, frames)).toBe(true)
  })

  it('should find Box p not K-valid (not valid in all frames)', () => {
    // Box p is false at world 0 in frame2 (0 sees 1, p false at 1)
    expect(isTautologyK(mBox(atom('p')), frames)).toBe(false)
  })
})

describe('ModalLogic: isTautologyS4', () => {
  const s4Frames = [
    makeFrame([0], [[0, 0]], [[0, ['p']]]),
    makeFrame(
      [0, 1],
      [[0, 0], [0, 1], [1, 1]],
      [[0, ['p']], [1, ['q']]]
    ),
  ]

  it('should find S4 axiom valid in S4 frames', () => {
    const s4Axiom = mImplies(mBox(atom('p')), mBox(mBox(atom('p'))))
    expect(isTautologyS4(s4Axiom, s4Frames)).toBe(true)
  })

  it('should find T axiom valid in S4 frames (which are reflexive)', () => {
    const tAxiom = mImplies(mBox(atom('p')), atom('p'))
    expect(isTautologyS4(tAxiom, s4Frames)).toBe(true)
  })
})

describe('ModalLogic: isTautologyS5', () => {
  const s5Frames = [
    makeFrame([0], [[0, 0]], [[0, ['p']]]),
    makeFrame(
      [0, 1],
      [[0, 0], [0, 1], [1, 0], [1, 1]],
      [[0, ['p']], [1, ['q']]]
    ),
  ]

  it('should find S5 axiom valid in S5 frames', () => {
    const s5Axiom = mImplies(mDiamond(atom('p')), mBox(mDiamond(atom('p'))))
    expect(isTautologyS5(s5Axiom, s5Frames)).toBe(true)
  })

  it('should find S4 axiom valid in S5 frames (S5 extends S4)', () => {
    const s4Axiom = mImplies(mBox(atom('p')), mBox(mBox(atom('p'))))
    expect(isTautologyS5(s4Axiom, s5Frames)).toBe(true)
  })

  it('should find T axiom valid in S5 frames', () => {
    const tAxiom = mImplies(mBox(atom('p')), atom('p'))
    expect(isTautologyS5(tAxiom, s5Frames)).toBe(true)
  })
})

describe('ModalLogic: Duality', () => {
  const frame = makeFrame(
    [0, 1],
    [[0, 0], [0, 1]],
    [[0, ['p']], [1, []]]
  )

  it('should show Diamond p implies Not Box Not p', () => {
    const impl = mImplies(mDiamond(atom('p')), mNot(mBox(mNot(atom('p')))))
    expect(isValidInFrame(frame, impl)).toBe(true)
  })

  it('should show Not Box Not p implies Diamond p', () => {
    const impl = mImplies(mNot(mBox(mNot(atom('p')))), mDiamond(atom('p')))
    expect(isValidInFrame(frame, impl)).toBe(true)
  })
})

describe('ModalLogic: bisimulationCheck', () => {
  it('should find identical frames bisimilar', () => {
    const frameA = makeFrame(
      [0, 1],
      [[0, 1], [1, 0]],
      [[0, ['p']], [1, ['q']]]
    )
    const frameB = makeFrame(
      [0, 1],
      [[0, 1], [1, 0]],
      [[0, ['p']], [1, ['q']]]
    )
    expect(bisimulationCheck(frameA, frameB)).toBe(true)
  })

  it('should find single-world frames with same atoms bisimilar', () => {
    const frameA = makeFrame([0], [[0, 0]], [[0, ['p']]])
    const frameB = makeFrame([0], [[0, 0]], [[0, ['p']]])
    expect(bisimulationCheck(frameA, frameB)).toBe(true)
  })

  it('should not find structurally different frames bisimilar', () => {
    const frameA = makeFrame(
      [0, 1],
      [[0, 1]],
      [[0, ['p']], [1, ['q']]]
    )
    const frameB = makeFrame([0], [[0, 0]], [[0, ['p']]])
    expect(bisimulationCheck(frameA, frameB)).toBe(false)
  })

  it('should not find frames with different valuations bisimilar', () => {
    const frameA = makeFrame([0], [[0, 0]], [[0, ['p']]])
    const frameB = makeFrame([0], [[0, 0]], [[0, ['q']]])
    expect(bisimulationCheck(frameA, frameB)).toBe(false)
  })

  it('should find bisimilar frames with relabelled worlds', () => {
    // Frame A: 0->1, atoms: 0 has p, 1 has q
    const frameA = makeFrame(
      [0, 1],
      [[0, 1]],
      [[0, ['p']], [1, ['q']]]
    )
    // Frame B: same structure with worlds 5,6
    const frameB = makeFrame(
      [5, 6],
      [[5, 6]],
      [[5, ['p']], [6, ['q']]]
    )
    expect(bisimulationCheck(frameA, frameB)).toBe(true)
  })
})

describe('ModalLogic: runModalLogicTheorems', () => {
  it('should return a non-empty array of results', () => {
    const results = runModalLogicTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 10 theorems', () => {
    const results = runModalLogicTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
  })

  it('should have all theorems pass', () => {
    const results = runModalLogicTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })

  it('should include K Axiom theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('K Axiom'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include T Axiom theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('T Axiom'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include S4 Axiom theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('S4 Axiom'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include S5 Axiom theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('S5 Axiom'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Necessitation theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('Necessitation'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Modal Modus Ponens theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('Modus Ponens'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Duality theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('Duality'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Bisimulation theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('Bisimulation'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Box-Conjunction theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('Box-Conjunction:'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })

  it('should include Box-Conjunction Converse theorem', () => {
    const results = runModalLogicTheorems()
    const thm = results.find(r => r.name.includes('Box-Conjunction Converse'))
    expect(thm).toBeDefined()
    expect(thm!.result).toBe(true)
  })
})
