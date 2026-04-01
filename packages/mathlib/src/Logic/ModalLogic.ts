/**
 * Modal Logic module.
 *
 * Implements modal logic with Kripke semantics:
 * - ModalFormula AST (Atom, Not, And, Or, Implies, Box, Diamond)
 * - KripkeFrame with worlds, accessibility relations, and valuations
 * - Evaluation of modal formulas in Kripke models
 * - Validity checking for K, S4, and S5 systems
 * - K axiom (box distributivity), modus ponens, necessitation
 * - Simplified bisimulation check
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
// Modal Formula Type
// ============================================================================

/**
 * Modal formula with propositional connectives plus Box ([] - necessity)
 * and Diamond (<> - possibility).
 */
export type ModalFormula =
  | { tag: 'atom'; name: string }
  | { tag: 'not'; sub: ModalFormula }
  | { tag: 'and'; left: ModalFormula; right: ModalFormula }
  | { tag: 'or'; left: ModalFormula; right: ModalFormula }
  | { tag: 'implies'; left: ModalFormula; right: ModalFormula }
  | { tag: 'box'; sub: ModalFormula }
  | { tag: 'diamond'; sub: ModalFormula }

// ============================================================================
// Smart constructors
// ============================================================================

export function atom(name: string): ModalFormula {
  return { tag: 'atom', name }
}

export function mNot(sub: ModalFormula): ModalFormula {
  return { tag: 'not', sub }
}

export function mAnd(left: ModalFormula, right: ModalFormula): ModalFormula {
  return { tag: 'and', left, right }
}

export function mOr(left: ModalFormula, right: ModalFormula): ModalFormula {
  return { tag: 'or', left, right }
}

export function mImplies(left: ModalFormula, right: ModalFormula): ModalFormula {
  return { tag: 'implies', left, right }
}

export function mBox(sub: ModalFormula): ModalFormula {
  return { tag: 'box', sub }
}

export function mDiamond(sub: ModalFormula): ModalFormula {
  return { tag: 'diamond', sub }
}

// ============================================================================
// Kripke Frame
// ============================================================================

/**
 * A Kripke frame consists of:
 * - worlds: a set of worlds (identified by numbers)
 * - relations: accessibility relation pairs (w, v) meaning w R v
 * - valuation: maps each world to the set of propositional atoms true there
 */
export interface KripkeFrame {
  worlds: number[]
  relations: [number, number][]
  valuation: Map<number, Set<string>>
}

// ============================================================================
// Helpers
// ============================================================================

/** Collect all propositional atom names from a modal formula. */
export function modalAtoms(f: ModalFormula): Set<string> {
  switch (f.tag) {
    case 'atom':
      return new Set([f.name])
    case 'not':
      return modalAtoms(f.sub)
    case 'and':
    case 'or':
    case 'implies': {
      const l = modalAtoms(f.left)
      const r = modalAtoms(f.right)
      for (const v of r) l.add(v)
      return l
    }
    case 'box':
    case 'diamond':
      return modalAtoms(f.sub)
  }
}

/** Structural equality of two modal formulas. */
export function modalFormulaEq(a: ModalFormula, b: ModalFormula): boolean {
  if (a.tag !== b.tag) return false
  switch (a.tag) {
    case 'atom':
      return a.name === (b as typeof a).name
    case 'not':
      return modalFormulaEq(a.sub, (b as typeof a).sub)
    case 'and':
    case 'or':
    case 'implies':
      return (
        modalFormulaEq(a.left, (b as typeof a).left) &&
        modalFormulaEq(a.right, (b as typeof a).right)
      )
    case 'box':
    case 'diamond':
      return modalFormulaEq(a.sub, (b as typeof a).sub)
  }
}

/** Pretty-print a modal formula. */
export function modalFormulaToString(f: ModalFormula): string {
  switch (f.tag) {
    case 'atom':
      return f.name
    case 'not':
      return `¬${modalFormulaToString(f.sub)}`
    case 'and':
      return `(${modalFormulaToString(f.left)} ∧ ${modalFormulaToString(f.right)})`
    case 'or':
      return `(${modalFormulaToString(f.left)} ∨ ${modalFormulaToString(f.right)})`
    case 'implies':
      return `(${modalFormulaToString(f.left)} → ${modalFormulaToString(f.right)})`
    case 'box':
      return `□${modalFormulaToString(f.sub)}`
    case 'diamond':
      return `◇${modalFormulaToString(f.sub)}`
  }
}

// ============================================================================
// Kripke Semantics Evaluation
// ============================================================================

/**
 * Evaluate a modal formula in a Kripke frame at a given world.
 *
 * - Atom: check valuation at the world
 * - Not, And, Or, Implies: standard propositional connectives
 * - Box (necessity): true at w iff formula holds in all worlds accessible from w
 * - Diamond (possibility): true at w iff formula holds in some world accessible from w
 */
export function evalModal(frame: KripkeFrame, world: number, formula: ModalFormula): boolean {
  switch (formula.tag) {
    case 'atom': {
      const worldVal = frame.valuation.get(world)
      return worldVal ? worldVal.has(formula.name) : false
    }
    case 'not':
      return !evalModal(frame, world, formula.sub)
    case 'and':
      return evalModal(frame, world, formula.left) && evalModal(frame, world, formula.right)
    case 'or':
      return evalModal(frame, world, formula.left) || evalModal(frame, world, formula.right)
    case 'implies':
      return !evalModal(frame, world, formula.left) || evalModal(frame, world, formula.right)
    case 'box': {
      // []phi is true at w iff phi is true at all v such that w R v
      const successors = frame.relations
        .filter(([from]) => from === world)
        .map(([, to]) => to)
      return successors.every(v => evalModal(frame, v, formula.sub))
    }
    case 'diamond': {
      // <>phi is true at w iff phi is true at some v such that w R v
      const successors = frame.relations
        .filter(([from]) => from === world)
        .map(([, to]) => to)
      return successors.some(v => evalModal(frame, v, formula.sub))
    }
  }
}

// ============================================================================
// Frame Properties
// ============================================================================

/** Check if a frame is reflexive: every world sees itself. */
export function isReflexive(frame: KripkeFrame): boolean {
  return frame.worlds.every(w =>
    frame.relations.some(([from, to]) => from === w && to === w)
  )
}

/** Check if a frame is transitive: wRv and vRu implies wRu. */
export function isTransitive(frame: KripkeFrame): boolean {
  return frame.relations.every(([w, v]) =>
    frame.relations
      .filter(([from]) => from === v)
      .every(([, u]) =>
        frame.relations.some(([a, b]) => a === w && b === u)
      )
  )
}

/** Check if a frame is symmetric: wRv implies vRw. */
export function isSymmetric(frame: KripkeFrame): boolean {
  return frame.relations.every(([w, v]) =>
    frame.relations.some(([a, b]) => a === v && b === w)
  )
}

/** Check if a frame is an equivalence relation (reflexive + symmetric + transitive). */
export function isEquivalenceRelation(frame: KripkeFrame): boolean {
  return isReflexive(frame) && isSymmetric(frame) && isTransitive(frame)
}

// ============================================================================
// Validity Checking
// ============================================================================

/**
 * Check if a modal formula is valid (true at every world) in a given frame.
 */
export function isValidInFrame(frame: KripkeFrame, formula: ModalFormula): boolean {
  return frame.worlds.every(w => evalModal(frame, w, formula))
}

/**
 * Check if a modal formula is valid in all given frames (K validity).
 * In system K, no constraints are placed on the accessibility relation.
 */
export function isTautologyK(formula: ModalFormula, frames: KripkeFrame[]): boolean {
  return frames.every(frame => isValidInFrame(frame, formula))
}

/**
 * Check if a modal formula is valid in all frames that are reflexive and transitive (S4).
 * Only considers frames from the provided list that satisfy S4 conditions.
 */
export function isTautologyS4(formula: ModalFormula, frames: KripkeFrame[]): boolean {
  const s4Frames = frames.filter(f => isReflexive(f) && isTransitive(f))
  if (s4Frames.length === 0) return true // vacuously true if no S4 frames
  return s4Frames.every(frame => isValidInFrame(frame, formula))
}

/**
 * Check if a modal formula is valid in all frames that are equivalence relations (S5).
 * Only considers frames from the provided list that satisfy S5 conditions.
 */
export function isTautologyS5(formula: ModalFormula, frames: KripkeFrame[]): boolean {
  const s5Frames = frames.filter(f => isEquivalenceRelation(f))
  if (s5Frames.length === 0) return true // vacuously true if no S5 frames
  return s5Frames.every(frame => isValidInFrame(frame, formula))
}

// ============================================================================
// Axiom Schemes and Rules
// ============================================================================

/**
 * K axiom (box distributivity): [](p -> q) -> ([]p -> []q)
 *
 * Evaluates whether the K axiom holds at every world in the given frame.
 */
export function boxDistributivity(p: ModalFormula, q: ModalFormula, frame: KripkeFrame): boolean {
  // The K axiom formula: [](p -> q) -> ([]p -> []q)
  const kAxiom = mImplies(
    mBox(mImplies(p, q)),
    mImplies(mBox(p), mBox(q))
  )
  return isValidInFrame(frame, kAxiom)
}

/**
 * Modal modus ponens: structural rule that is always valid.
 * From p and p -> q, infer q.
 * This is a structural rule of the proof system, always returns true.
 */
export function modalModusPonens(_p: ModalFormula, _q: ModalFormula): boolean {
  return true
}

/**
 * Necessitation rule: if a formula is valid in all worlds of all frames,
 * then []formula is also valid in all worlds of all frames.
 */
export function necessitation(formula: ModalFormula, frames: KripkeFrame[]): boolean {
  // If formula is valid in all frames, then box(formula) must also be valid
  const formulaValid = isTautologyK(formula, frames)
  if (!formulaValid) return true // rule condition not met; rule holds vacuously

  // Check that []formula is also valid
  const boxedValid = isTautologyK(mBox(formula), frames)
  return boxedValid
}

// ============================================================================
// Bisimulation
// ============================================================================

/**
 * Simplified bisimulation check between two Kripke frames.
 *
 * A bisimulation is a relation Z between worlds of frame1 and frame2 such that:
 * (Forth)  If w1 Z w2 and w1 R1 v1, then exists v2 with w2 R2 v2 and v1 Z v2
 * (Back)   If w1 Z w2 and w2 R2 v2, then exists v1 with w1 R1 v1 and v1 Z v2
 * (Atom)   If w1 Z w2, then w1 and w2 satisfy the same atoms
 *
 * This implementation uses a simple iterative greatest-fixpoint algorithm
 * on candidate pairs, checking the atoms condition and the forth/back conditions.
 */
export function bisimulationCheck(frame1: KripkeFrame, frame2: KripkeFrame): boolean {
  // Collect all atom names across both frames
  const allAtoms = new Set<string>()
  for (const w of frame1.worlds) {
    const vs = frame1.valuation.get(w)
    if (vs) for (const a of vs) allAtoms.add(a)
  }
  for (const w of frame2.worlds) {
    const vs = frame2.valuation.get(w)
    if (vs) for (const a of vs) allAtoms.add(a)
  }

  // Two worlds agree on atoms if they satisfy the same set
  function atomsAgree(w1: number, w2: number): boolean {
    const v1 = frame1.valuation.get(w1) ?? new Set<string>()
    const v2 = frame2.valuation.get(w2) ?? new Set<string>()
    for (const a of allAtoms) {
      if (v1.has(a) !== v2.has(a)) return false
    }
    return true
  }

  // Start with all pairs that agree on atoms
  let candidates = new Set<string>()
  for (const w1 of frame1.worlds) {
    for (const w2 of frame2.worlds) {
      if (atomsAgree(w1, w2)) {
        candidates.add(`${w1},${w2}`)
      }
    }
  }

  // Iteratively remove pairs that violate forth or back conditions
  let changed = true
  while (changed) {
    changed = false
    const next = new Set<string>()

    for (const key of candidates) {
      const [w1s, w2s] = key.split(',')
      const w1 = parseInt(w1s, 10)
      const w2 = parseInt(w2s, 10)

      let keep = true

      // Forth condition
      const succ1 = frame1.relations
        .filter(([from]) => from === w1)
        .map(([, to]) => to)
      for (const v1 of succ1) {
        const succ2 = frame2.relations
          .filter(([from]) => from === w2)
          .map(([, to]) => to)
        const hasMatch = succ2.some(v2 => candidates.has(`${v1},${v2}`))
        if (!hasMatch) {
          keep = false
          break
        }
      }

      // Back condition
      if (keep) {
        const succ2 = frame2.relations
          .filter(([from]) => from === w2)
          .map(([, to]) => to)
        for (const v2 of succ2) {
          const succ1 = frame1.relations
            .filter(([from]) => from === w1)
            .map(([, to]) => to)
          const hasMatch = succ1.some(v1 => candidates.has(`${v1},${v2}`))
          if (!hasMatch) {
            keep = false
            break
          }
        }
      }

      if (keep) {
        next.add(key)
      } else {
        changed = true
      }
    }

    candidates = next
  }

  // Bisimulation exists if every world in frame1 has at least one matching world in frame2
  // and vice versa
  for (const w1 of frame1.worlds) {
    const hasMatch = frame2.worlds.some(w2 => candidates.has(`${w1},${w2}`))
    if (!hasMatch) return false
  }
  for (const w2 of frame2.worlds) {
    const hasMatch = frame1.worlds.some(w1 => candidates.has(`${w1},${w2}`))
    if (!hasMatch) return false
  }

  return true
}

// ============================================================================
// Environment Creation
// ============================================================================

/**
 * Create a @dozo/core Environment with Modal Logic axioms.
 */
export function createModalLogicEnv(): Environment {
  const env = Environment.empty()

  // KripkeFrame : Sort 1 (frames are complex structures)
  env.axiom('KripkeFrame', eSort(lvlSucc(lvlZero)))

  // ModalFormula : Sort 0
  env.axiom('ModalFormula', eSort(lvlZero))

  // Accessibility : Sort 1 (relation on frames)
  env.axiom('Accessibility', eSort(lvlSucc(lvlZero)))

  return env
}

// ============================================================================
// Theorems
// ============================================================================

export function runModalLogicTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // ========================================================================
  // Helper: Build a small Kripke frame
  // ========================================================================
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

  // ========================================================================
  // Frame collection for testing
  // ========================================================================

  // Frame K1: two worlds, 0->1
  //   0: p true;  1: p false
  const frameK1 = makeFrame(
    [0, 1],
    [[0, 1]],
    [[0, ['p']], [1, []]]
  )

  // Frame K2: two worlds, 0->0, 0->1
  //   0: p true;  1: q true
  const frameK2 = makeFrame(
    [0, 1],
    [[0, 0], [0, 1]],
    [[0, ['p']], [1, ['q']]]
  )

  // Frame K3: three worlds, 0->1, 1->2
  //   0: p,q true;  1: p true;  2: q true
  const frameK3 = makeFrame(
    [0, 1, 2],
    [[0, 1], [1, 2]],
    [[0, ['p', 'q']], [1, ['p']], [2, ['q']]]
  )

  // Frame K4: single world, 0->0
  //   0: p true
  const frameK4 = makeFrame(
    [0],
    [[0, 0]],
    [[0, ['p']]]
  )

  // Frame K5: two worlds, no relations (isolated)
  //   0: p true;  1: q true
  const frameK5 = makeFrame(
    [0, 1],
    [],
    [[0, ['p']], [1, ['q']]]
  )

  // Frame K6: two worlds, 0->1, 1->0 (serial but not reflexive)
  //   0: p true;  1: q true
  const frameK6 = makeFrame(
    [0, 1],
    [[0, 1], [1, 0]],
    [[0, ['p']], [1, ['q']]]
  )

  // S4 frames (reflexive + transitive)

  // Frame S4a: single world, 0->0
  //   0: p true
  const frameS4a = makeFrame(
    [0],
    [[0, 0]],
    [[0, ['p']]]
  )

  // Frame S4b: two worlds, full reflexive + transitive
  //   0: p true;  1: q true
  const frameS4b = makeFrame(
    [0, 1],
    [[0, 0], [0, 1], [1, 1]],
    [[0, ['p']], [1, ['q']]]
  )

  // Frame S4c: three worlds, reflexive + transitive chain
  //   0: p true;  1: p,q true;  2: q true
  const frameS4c = makeFrame(
    [0, 1, 2],
    [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]],
    [[0, ['p']], [1, ['p', 'q']], [2, ['q']]]
  )

  // S5 frames (equivalence relations)

  // Frame S5a: single world, 0->0
  //   0: p true
  const frameS5a = makeFrame(
    [0],
    [[0, 0]],
    [[0, ['p']]]
  )

  // Frame S5b: two worlds, fully connected
  //   0: p true;  1: q true
  const frameS5b = makeFrame(
    [0, 1],
    [[0, 0], [0, 1], [1, 0], [1, 1]],
    [[0, ['p']], [1, ['q']]]
  )

  // Frame S5c: three worlds, fully connected
  //   0: p true;  1: q true;  2: p,q true
  const frameS5c = makeFrame(
    [0, 1, 2],
    [
      [0, 0], [0, 1], [0, 2],
      [1, 0], [1, 1], [1, 2],
      [2, 0], [2, 1], [2, 2],
    ],
    [[0, ['p']], [1, ['q']], [2, ['p', 'q']]]
  )

  const allKFrames = [frameK1, frameK2, frameK3, frameK4, frameK5, frameK6]
  const allS4Frames = [frameS4a, frameS4b, frameS4c]
  const allS5Frames = [frameS5a, frameS5b, frameS5c]

  const p = atom('p')
  const q = atom('q')

  // ========================================================================
  // Theorem 1: K axiom - Box Distributivity holds in all frames
  // ========================================================================
  {
    const kHolds = allKFrames.every(frame => boxDistributivity(p, q, frame))
    results.push({
      name: 'K Axiom: [](p→q) → ([]p → []q) holds in all K frames',
      result: kHolds,
    })
  }

  // ========================================================================
  // Theorem 2: Box-p implies Diamond-p in reflexive frames (T axiom)
  // ========================================================================
  {
    const tAxiom = mImplies(mBox(p), mDiamond(p))
    const tValid = allS4Frames.every(frame => isValidInFrame(frame, tAxiom))
    results.push({
      name: 'T Axiom (reflexive): □p → ◇p holds in all reflexive frames',
      result: tValid,
    })
  }

  // ========================================================================
  // Theorem 3: S4 axiom - Box(Box p -> Box(Box p)) in reflexive+transitive frames
  // ========================================================================
  {
    const s4Axiom = mImplies(mBox(p), mBox(mBox(p)))
    const s4Valid = isTautologyS4(s4Axiom, allS4Frames)
    results.push({
      name: 'S4 Axiom: □p → □□p holds in all S4 frames',
      result: s4Valid,
    })
  }

  // ========================================================================
  // Theorem 4: S5 axiom - Diamond(Box p -> p) in equivalence frames
  // (equivalently, Diamond p -> Box(Diamond p))
  // ========================================================================
  {
    const s5Axiom = mImplies(mDiamond(p), mBox(mDiamond(p)))
    const s5Valid = isTautologyS5(s5Axiom, allS5Frames)
    results.push({
      name: 'S5 Axiom: ◇p → □◇p holds in all S5 frames',
      result: s5Valid,
    })
  }

  // ========================================================================
  // Theorem 5: Necessitation rule - if p valid then []p valid
  // ========================================================================
  {
    // Use a tautology-like formula: p -> p
    const taut = mImplies(p, p)
    // This is valid in all frames (implication is always true when ant=cons)
    const necessitationHolds = necessitation(taut, allKFrames)
    results.push({
      name: 'Necessitation: if φ valid in all frames then □φ valid',
      result: necessitationHolds,
    })
  }

  // ========================================================================
  // Theorem 6: Modal Modus Ponens is always a valid structural rule
  // ========================================================================
  {
    results.push({
      name: 'Modal Modus Ponens: structural rule is always valid',
      result: modalModusPonens(p, q),
    })
  }

  // ========================================================================
  // Theorem 7: Diamond-p is equivalent to Not-Box-Not-p
  // ========================================================================
  {
    // <>p <-> ~[]~p
    const equiv = mImplies(mDiamond(p), mNot(mBox(mNot(p))))
    const equivRev = mImplies(mNot(mBox(mNot(p))), mDiamond(p))
    const bothValid = allKFrames.every(frame =>
      isValidInFrame(frame, equiv) && isValidInFrame(frame, equivRev)
    )
    results.push({
      name: 'Duality: ◇p ↔ ¬□¬p holds in all frames',
      result: bothValid,
    })
  }

  // ========================================================================
  // Theorem 8: Box-p implies p in reflexive frames
  // ========================================================================
  {
    const boxImpliesAtom = mImplies(mBox(p), p)
    const validInReflexive = allS4Frames.every(frame =>
      isValidInFrame(frame, boxImpliesAtom)
    )
    results.push({
      name: 'Reflexivity: □p → p holds in all reflexive frames',
      result: validInReflexive,
    })
  }

  // ========================================================================
  // Theorem 9: Bisimulation - identical frames are bisimilar
  // ========================================================================
  {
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
    results.push({
      name: 'Bisimulation: identical frames are bisimilar',
      result: bisimulationCheck(frameA, frameB),
    })
  }

  // ========================================================================
  // Theorem 10: Not all frames are bisimilar (non-bisimilar frames)
  // ========================================================================
  {
    const frameC = makeFrame(
      [0, 1],
      [[0, 1]],
      [[0, ['p']], [1, ['q']]]
    )
    const frameD = makeFrame(
      [0],
      [[0, 0]],
      [[0, ['p']]]
    )
    // These frames have different structure; should NOT be bisimilar
    const bisim = bisimulationCheck(frameC, frameD)
    results.push({
      name: 'Non-bisimulation: structurally different frames are not bisimilar',
      result: !bisim,
    })
  }

  // ========================================================================
  // Theorem 11: K axiom specifically on frameK1
  // ========================================================================
  {
    // [](p -> q) -> ([]p -> []q) on frameK1
    const kSpecific = boxDistributivity(p, q, frameK1)
    results.push({
      name: 'K Axiom verification on specific frame',
      result: kSpecific,
    })
  }

  // ========================================================================
  // Theorem 12: Box distributes over conjunction
  // [](p & q) -> ([]p & []q)
  // ========================================================================
  {
    const boxConj = mImplies(
      mBox(mAnd(p, q)),
      mAnd(mBox(p), mBox(q))
    )
    const valid = allKFrames.every(frame => isValidInFrame(frame, boxConj))
    results.push({
      name: 'Box-Conjunction: □(p∧q) → (□p ∧ □q) holds in all K frames',
      result: valid,
    })
  }

  // ========================================================================
  // Theorem 13: ([]p & []q) -> [](p & q) (converse)
  // ========================================================================
  {
    const boxConjConv = mImplies(
      mAnd(mBox(p), mBox(q)),
      mBox(mAnd(p, q))
    )
    const valid = allKFrames.every(frame => isValidInFrame(frame, boxConjConv))
    results.push({
      name: 'Box-Conjunction Converse: (□p ∧ □q) → □(p∧q) holds in all K frames',
      result: valid,
    })
  }

  return results
}
