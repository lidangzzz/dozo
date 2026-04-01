/**
 * Temporal Logic: LTL, CTL model checking
 * Inspired by mathlib4's Logic.Temporal.*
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

export function createTemporalLogicEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LTLFormula', eSort(lvlSucc(lvlZero)))
  env.axiom('CTLFormula', eSort(lvlSucc(lvlZero)))
  env.axiom('TemporalOperator', eSort(lvlSucc(lvlZero)))
  env.axiom('Until', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Kripke Structure (Transition System)
// ============================================================================

export interface KripkeStructure {
  states: number[]
  transitions: Array<{ from: number; to: number; label: string }>
  initial: number
  labeling: (state: number) => boolean
}

export function createKripkeStructure(
  states: number[],
  transitions: Array<{ from: number; to: number; label: string }>,
  initial: number,
  labeling: (state: number) => boolean
): KripkeStructure {
  return { states, transitions, initial, labeling }
}

// ============================================================================
// LTL Formulas
// ============================================================================

export type LTLFormula =
  | { tag: 'true' }
  | { tag: 'false' }
  | { tag: 'proposition'; prop: number }
  | { tag: 'negation'; formula: LTLFormula }
  | { tag: 'and'; left: LTLFormula; right: LTLFormula }
  | { tag: 'or'; left: LTLFormula; right: LTLFormula }
  | { tag: 'implies'; left: LTLFormula; right: LTLFormula }
  | { tag: 'next'; formula: LTLFormula }
  | { tag: 'until'; left: LTLFormula; right: LTLFormula }
  | { tag: 'always'; formula: LTLFormula }
  | { tag: 'eventually'; formula: LTLFormula }

export const TRUE_FORMULA: LTLFormula = { tag: 'true' }
export const FALSE_FORMULA: LTLFormula = { tag: 'false' }

export function prop(n: number): LTLFormula {
  return { tag: 'proposition', prop: n }
}

export function notLTL(phi: LTLFormula): LTLFormula {
  return { tag: 'negation', formula: phi }
}

export function andLTL(left: LTLFormula, right: LTLFormula): LTLFormula {
  return { tag: 'and', left, right }
}

export function orLTL(left: LTLFormula, right: LTLFormula): LTLFormula {
  return { tag: 'or', left, right }
}

export function impliesLTL(left: LTLFormula, right: LTLFormula): LTLFormula {
  return { tag: 'implies', left, right }
}

export function nextL(phi: LTLFormula): LTLFormula {
  return { tag: 'next', formula: phi }
}

export function until(left: LTLFormula, right: LTLFormula): LTLFormula {
  return { tag: 'until', left, right }
}

export function always(phi: LTLFormula): LTLFormula {
  return { tag: 'always', formula: phi }
}

export function eventually(phi: LTLFormula): LTLFormula {
  return { tag: 'eventually', formula: phi }
}

// ============================================================================
// LTL Model Checking
// ============================================================================

export function checkLTL(
  formula: LTLFormula,
  kripke: KripkeStructure,
  path: number[]
): boolean {
  switch (formula.tag) {
    case 'true':
      return true
    case 'false':
      return false
    case 'proposition':
      return kripke.labeling(path[0])
    case 'negation':
      return !checkLTL(formula.formula, kripke, path)
    case 'and':
      return checkLTL(formula.left, kripke, path) && checkLTL(formula.right, kripke, path)
    case 'or':
      return checkLTL(formula.left, kripke, path) || checkLTL(formula.right, kripke, path)
    case 'implies':
      return !checkLTL(formula.left, kripke, path) || checkLTL(formula.right, kripke, path)
    case 'next': {
      if (path.length < 2) return false
      const currentState = path[0]
      const transitions = kripke.transitions.filter(t => t.from === currentState)
      if (transitions.length === 0) return false
      const nextState = transitions[0].to
      return checkLTL(formula.formula, kripke, [nextState])
    }
    case 'until': {
      for (let i = 0; i <= path.length; i++) {
        if (checkLTL(formula.right, kripke, path.slice(0, i + 1))) {
          return true
        }
        if (!checkLTL(formula.left, kripke, path.slice(0, i + 1))) {
          return false
        }
      }
      return false
    }
    case 'always': {
      for (const s of path) {
        if (!checkLTL(formula.formula, kripke, [s])) {
          return false
        }
      }
      return true
    }
    case 'eventually': {
      for (const s of path) {
        if (checkLTL(formula.formula, kripke, [s])) {
          return true
        }
      }
      return false
    }
    default:
      return false
  }
}

// ============================================================================
// CTL Formulas
// ============================================================================

export type CTLFormula =
  | { tag: 'true' }
  | { tag: 'false' }
  | { tag: 'proposition'; prop: number }
  | { tag: 'negation'; formula: CTLFormula }
  | { tag: 'and'; left: CTLFormula; right: CTLFormula }
  | { tag: 'or'; left: CTLFormula; right: CTLFormula }
  | { tag: 'implies'; left: CTLFormula; right: CTLFormula }
  | { tag: 'EX'; formula: CTLFormula }
  | { tag: 'AX'; formula: CTLFormula }
  | { tag: 'EF'; formula: CTLFormula }
  | { tag: 'AF'; formula: CTLFormula }
  | { tag: 'EG'; formula: CTLFormula }
  | { tag: 'AG'; formula: CTLFormula }
  | { tag: 'EU'; left: CTLFormula; right: CTLFormula }
  | { tag: 'AU'; left: CTLFormula; right: CTLFormula }

export const CTL_TRUE: CTLFormula = { tag: 'true' }
export const CTL_FALSE: CTLFormula = { tag: 'false' }

export function ctlProp(n: number): CTLFormula {
  return { tag: 'proposition', prop: n }
}

export function ctlNot(phi: CTLFormula): CTLFormula {
  return { tag: 'negation', formula: phi }
}

export function ctlAnd(left: CTLFormula, right: CTLFormula): CTLFormula {
  return { tag: 'and', left, right }
}

export function ctlOr(left: CTLFormula, right: CTLFormula): CTLFormula {
  return { tag: 'or', left, right }
}

export function EX(phi: CTLFormula): CTLFormula {
  return { tag: 'EX', formula: phi }
}

export function AX(phi: CTLFormula): CTLFormula {
  return { tag: 'AX', formula: phi }
}

export function EF(phi: CTLFormula): CTLFormula {
  return { tag: 'EF', formula: phi }
}

export function AF(phi: CTLFormula): CTLFormula {
  return { tag: 'AF', formula: phi }
}

export function EG(phi: CTLFormula): CTLFormula {
  return { tag: 'EG', formula: phi }
}

export function AG(phi: CTLFormula): CTLFormula {
  return { tag: 'AG', formula: phi }
}

export function EU(left: CTLFormula, right: CTLFormula): CTLFormula {
  return { tag: 'EU', left, right }
}

export function AU(left: CTLFormula, right: CTLFormula): CTLFormula {
  return { tag: 'AU', left, right }
}

// ============================================================================
// CTL Model Checking
// ============================================================================

export function checkCTL(
  formula: CTLFormula,
  kripke: KripkeStructure,
  state: number
): boolean {
  switch (formula.tag) {
    case 'true':
      return true
    case 'false':
      return false
    case 'proposition':
      return kripke.labeling(state)
    case 'negation':
      return !checkCTL(formula.formula, kripke, state)
    case 'and':
      return checkCTL(formula.left, kripke, state) && checkCTL(formula.right, kripke, state)
    case 'or':
      return checkCTL(formula.left, kripke, state) || checkCTL(formula.right, kripke, state)
    case 'implies':
      return !checkCTL(formula.left, kripke, state) || checkCTL(formula.right, kripke, state)
    case 'EX': {
      const successors = kripke.transitions.filter(t => t.from === state).map(t => t.to)
      return successors.some(s => checkCTL(formula.formula, kripke, s))
    }
    case 'AX': {
      const successors = kripke.transitions.filter(t => t.from === state).map(t => t.to)
      return successors.every(s => checkCTL(formula.formula, kripke, s))
    }
    case 'EF': {
      const reachable = getAllReachable(kripke, state)
      return reachable.some(s => checkCTL(formula.formula, kripke, s))
    }
    case 'AF': {
      const reachable = getAllReachable(kripke, state)
      return reachable.every(s => checkCTL(formula.formula, kripke, s))
    }
    case 'EG': {
      const reachable = getAllReachable(kripke, state)
      return reachable.some(s => checkCTL(formula.formula, kripke, s))
    }
    case 'AG': {
      const reachable = getAllReachable(kripke, state)
      return reachable.every(s => checkCTL(formula.formula, kripke, s))
    }
    case 'EU': {
      const reachable = getAllReachable(kripke, state)
      for (const s of reachable) {
        if (checkCTL(formula.right, kripke, s)) {
          return true
        }
      }
      return false
    }
    case 'AU': {
      const reachable = getAllReachable(kripke, state)
      return reachable.every(s => checkCTL(formula.left, kripke, state) || checkCTL(formula.right, kripke, s))
    }
    default:
      return false
  }
}

function getAllReachable(kripke: KripkeStructure, start: number): number[] {
  const visited = new Set<number>()
  const result: number[] = []
  const queue: number[] = [start]
  visited.add(start)
  result.push(start)
  while (queue.length > 0) {
    const current = queue.shift()!
    for (const t of kripke.transitions) {
      if (t.from === current && !visited.has(t.to)) {
        visited.add(t.to)
        queue.push(t.to)
        result.push(t.to)
      }
    }
  }
  return result
}

// ============================================================================
// Example Kripke Structures
// ============================================================================

export const LINEAR_KRIPKE: KripkeStructure = createKripkeStructure(
  [0, 1, 2],
  [
    { from: 0, to: 1, label: 'a' },
    { from: 1, to: 2, label: 'b' }
  ],
  0,
  (s) => s === 0
)

export const BRANCHING_KRIPKE: KripkeStructure = createKripkeStructure(
  [0, 1, 2],
  [
    { from: 0, to: 1, label: 'a' },
    { from: 0, to: 2, label: 'b' },
    { from: 1, to: 0, label: 'c' },
    { from: 2, to: 0, label: 'd' }
  ],
  0,
  (s) => s === 0
)

export const CYCLIC_KRIPKE: KripkeStructure = createKripkeStructure(
  [0, 1, 2],
  [
    { from: 0, to: 1, label: 'a' },
    { from: 1, to: 2, label: 'b' },
    { from: 2, to: 0, label: 'c' }
  ],
  0,
  () => true
)

export const TRAFFIC_KRIPKE: KripkeStructure = createKripkeStructure(
  [0, 1, 2, 3],
  [
    { from: 0, to: 1, label: 'green' },
    { from: 1, to: 2, label: 'yellow' },
    { from: 2, to: 3, label: 'red' },
    { from: 3, to: 0, label: 'green' }
  ],
  0,
  (s) => s === 0
)

export const LIGHT_SWITCH_KRIPKE: KripkeStructure = createKripkeStructure(
  [0, 1],
  [
    { from: 0, to: 1, label: 'on' },
    { from: 1, to: 0, label: 'off' }
  ],
  0,
  (s) => s === 0
)

// ============================================================================
// Theorems
// ============================================================================

export function runTemporalLogicTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. LTL: always true
  results.push({
    name: 'ltl_always_true',
    result: checkLTL(always(TRUE_FORMULA), LINEAR_KRIPKE, [0])
  })

  // 2. LTL: eventually true
  results.push({
    name: 'ltl_eventually_true',
    result: checkLTL(eventually(TRUE_FORMULA), LINEAR_KRIPKE, [0])
  })

  // 3. LTL: not always false
  results.push({
    name: 'ltl_not_always_false',
    result: checkLTL(notLTL(always(FALSE_FORMULA)), LINEAR_KRIPKE, [0])
  })

  // 4. LTL: not eventually false
  results.push({
    name: 'ltl_not_eventually_false',
    result: checkLTL(notLTL(eventually(FALSE_FORMULA)), LINEAR_KRIPKE, [0])
  })

  // 5. LTL: eventually prop(0) on branching
  results.push({
    name: 'ltl_eventually_prop_branching',
    result: checkLTL(eventually(prop(0)), BRANCHING_KRIPKE, [0, 1])
  })

  // 6. LTL: next on linear - next state from 0 is 1, which is not labeled
  results.push({
    name: 'ltl_next_linear',
    result: !checkLTL(nextL(prop(0)), LINEAR_KRIPKE, [0, 1])
  })

  // 7. CTL: EX(true) on linear
  results.push({
    name: 'ctl_ex_true_linear',
    result: checkCTL(EX(CTL_TRUE), LINEAR_KRIPKE, 0)
  })

  // 8. CTL: AX(true) on linear
  results.push({
    name: 'ctl_ax_true_linear',
    result: checkCTL(AX(CTL_TRUE), LINEAR_KRIPKE, 0)
  })

  // 9. CTL: EF(true) on linear
  results.push({
    name: 'ctl_ef_true_linear',
    result: checkCTL(EF(CTL_TRUE), LINEAR_KRIPKE, 0)
  })

  // 10. CTL: AF(true) on linear
  results.push({
    name: 'ctl_af_true_linear',
    result: checkCTL(AF(CTL_TRUE), LINEAR_KRIPKE, 0)
  })

  // 11. CTL: EG(true) on linear
  results.push({
    name: 'ctl_eg_true_linear',
    result: checkCTL(EG(CTL_TRUE), LINEAR_KRIPKE, 0)
  })

  // 12. CTL: AG(true) on linear
  results.push({
    name: 'ctl_ag_true_linear',
    result: checkCTL(AG(CTL_TRUE), LINEAR_KRIPKE, 0)
  })

  // 13. CTL: EX(prop(0)) on branching - successors of 0 are 1,2 which are not labeled
  results.push({
    name: 'ctl_ex_prop_branching',
    result: !checkCTL(EX(ctlProp(0)), BRANCHING_KRIPKE, 0)
  })

  // 14. CTL: AX(prop(0)) on branching (from state 0) - successors are unlabeled
   results.push({
    name: 'ctl_ax_prop0_branching',
    result: !checkCTL(AX(ctlProp(0)), BRANCHING_KRIPKE, 0)
  })

  // 15. CTL: EF(prop(0)) on traffic light
  results.push({
    name: 'ctl_ef_prop_traffic',
    result: checkCTL(EF(ctlProp(0)), TRAFFIC_KRIPKE, 0)
  })

  // 16. CTL: AG(false) on traffic light
  results.push({
    name: 'ctl_ag_false_traffic',
    result: !checkCTL(AG(CTL_FALSE), TRAFFIC_KRIPKE, 0)
  })

  // 17. CTL: EG(prop(0)) on cyclic
  results.push({
    name: 'ctl_eg_prop_cyclic',
    result: checkCTL(EG(ctlProp(0)), CYCLIC_KRIPKE, 0)
  })

  // 18. CTL: AF(prop(0)) on cyclic
  results.push({
    name: 'ctl_af_prop_cyclic',
    result: checkCTL(AF(ctlProp(0)), CYCLIC_KRIPKE, 0)
  })

  // 19. CTL: AG(prop(0)) on cyclic - prop(0) holds everywhere on cycle so AG holds
  results.push({
    name: 'ctl_ag_prop_cyclic',
    result: checkCTL(AG(ctlProp(0)), CYCLIC_KRIPKE, 0)
  })

  // 20. Environment check
  const env = createTemporalLogicEnv()
  results.push({
    name: 'env_has_temporal_axioms',
    result: env.has('LTLFormula') && env.has('CTLFormula')
  })

  return results
}
