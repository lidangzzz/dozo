/**
 * Tests for Temporal Logic (LTL/CTL model checking, inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createTemporalLogicEnv,
  createKripkeStructure,
  checkLTL,
  checkCTL,
  TRUE_FORMULA,
  FALSE_FORMULA,
  prop,
  notLTL,
  andLTL,
  orLTL,
  impliesLTL,
  nextL,
  until,
  always,
  eventually,
  CTL_TRUE,
  CTL_FALSE,
  ctlProp,
  ctlNot,
  ctlAnd,
  ctlOr,
  EX,
  AX,
  EF,
  AF,
  EG,
  AG,
  EU,
  AU,
  LINEAR_KRIPKE,
  BRANCHING_KRIPKE,
  CYCLIC_KRIPKE,
  TRAFFIC_KRIPKE,
  LIGHT_SWITCH_KRIPKE,
  runTemporalLogicTheorems,
} from '../src/Logic/TemporalLogic'

describe('Temporal Logic', () => {
  it('should create environment with temporal logic definitions', () => {
    const env = createTemporalLogicEnv()
    expect(env.has('LTLFormula')).toBe(true)
    expect(env.has('CTLFormula')).toBe(true)
    expect(env.has('TemporalOperator')).toBe(true)
    expect(env.has('Until')).toBe(true)
  })

  describe('LTL Formulas', () => {
    it('should evaluate TRUE/FALSE correctly', () => {
      expect(checkLTL(TRUE_FORMULA, LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(FALSE_FORMULA, LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate propositions', () => {
      // LINEAR_KRIPKE labels state 0 as true
      expect(checkLTL(prop(0), LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(prop(0), LINEAR_KRIPKE, [1])).toBe(false)
    })

    it('should evaluate negation', () => {
      expect(checkLTL(notLTL(TRUE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
      expect(checkLTL(notLTL(FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(true)
    })

    it('should evaluate conjunction', () => {
      expect(checkLTL(andLTL(TRUE_FORMULA, TRUE_FORMULA), LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(andLTL(TRUE_FORMULA, FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate disjunction', () => {
      expect(checkLTL(orLTL(TRUE_FORMULA, FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(orLTL(FALSE_FORMULA, FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate implication', () => {
      expect(checkLTL(impliesLTL(TRUE_FORMULA, TRUE_FORMULA), LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(impliesLTL(FALSE_FORMULA, TRUE_FORMULA), LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(impliesLTL(TRUE_FORMULA, FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate always operator', () => {
      expect(checkLTL(always(TRUE_FORMULA), LINEAR_KRIPKE, [0, 1, 2])).toBe(true)
      expect(checkLTL(always(FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate eventually operator', () => {
      expect(checkLTL(eventually(TRUE_FORMULA), LINEAR_KRIPKE, [0])).toBe(true)
      expect(checkLTL(eventually(FALSE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate next operator', () => {
      // State 0 transitions to state 1, which is not labeled
      expect(checkLTL(nextL(TRUE_FORMULA), LINEAR_KRIPKE, [0, 1])).toBe(true)
      // Single state path: no next state
      expect(checkLTL(nextL(TRUE_FORMULA), LINEAR_KRIPKE, [0])).toBe(false)
    })

    it('should evaluate until operator', () => {
      // Eventually we reach a state where prop(0) is false, before that always true
      const formula = until(TRUE_FORMULA, prop(0))
      expect(checkLTL(formula, LINEAR_KRIPKE, [0])).toBe(true)
    })
  })

  describe('CTL Formulas', () => {
    it('should evaluate CTL TRUE/FALSE', () => {
      expect(checkCTL(CTL_TRUE, LINEAR_KRIPKE, 0)).toBe(true)
      expect(checkCTL(CTL_FALSE, LINEAR_KRIPKE, 0)).toBe(false)
    })

    it('should evaluate CTL propositions', () => {
      expect(checkCTL(ctlProp(0), LINEAR_KRIPKE, 0)).toBe(true)
      expect(checkCTL(ctlProp(0), LINEAR_KRIPKE, 1)).toBe(false)
    })

    it('should evaluate CTL negation', () => {
      expect(checkCTL(ctlNot(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(false)
      expect(checkCTL(ctlNot(CTL_FALSE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate CTL conjunction and disjunction', () => {
      expect(checkCTL(ctlAnd(CTL_TRUE, CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
      expect(checkCTL(ctlAnd(CTL_TRUE, CTL_FALSE), LINEAR_KRIPKE, 0)).toBe(false)
      expect(checkCTL(ctlOr(CTL_TRUE, CTL_FALSE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate EX (exists next)', () => {
      expect(checkCTL(EX(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate AX (all next)', () => {
      expect(checkCTL(AX(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate EF (exists eventually)', () => {
      expect(checkCTL(EF(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
      expect(checkCTL(EF(ctlProp(0)), TRAFFIC_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate AF (all eventually)', () => {
      expect(checkCTL(AF(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate EG (exists always)', () => {
      expect(checkCTL(EG(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate AG (all always)', () => {
      expect(checkCTL(AG(CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
      expect(checkCTL(AG(CTL_TRUE), CYCLIC_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate EU (exists until)', () => {
      expect(checkCTL(EU(CTL_TRUE, CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
    })

    it('should evaluate AU (all until)', () => {
      expect(checkCTL(AU(CTL_TRUE, CTL_TRUE), LINEAR_KRIPKE, 0)).toBe(true)
    })
  })

  describe('Kripke Structures', () => {
    it('should create custom Kripke structure', () => {
      const ks = createKripkeStructure(
        [0, 1],
        [{ from: 0, to: 1, label: 'a' }],
        0,
        (s) => s === 0,
      )
      expect(ks.states).toEqual([0, 1])
      expect(ks.initial).toBe(0)
      expect(ks.labeling(0)).toBe(true)
      expect(ks.labeling(1)).toBe(false)
    })

    it('should check LTL on light switch', () => {
      // Light switch: state 0 (labeled) -> state 1 (not labeled) -> state 0 (labeled)
      expect(checkLTL(eventually(prop(0)), LIGHT_SWITCH_KRIPKE, [0])).toBe(true)
      // always(prop(0)) on [0] is true since only state 0 is in path and it's labeled
      expect(checkLTL(always(prop(0)), LIGHT_SWITCH_KRIPKE, [0])).toBe(true)
      // always(prop(0)) on [0, 1] is false since state 1 is not labeled
      expect(checkLTL(always(prop(0)), LIGHT_SWITCH_KRIPKE, [0, 1])).toBe(false)
    })

    it('should check CTL on traffic light', () => {
      // Traffic: 0->1->2->3->0, labeling: state 0 is true
      expect(checkCTL(EF(ctlProp(0)), TRAFFIC_KRIPKE, 2)).toBe(true)
      expect(checkCTL(AG(CTL_FALSE), TRAFFIC_KRIPKE, 0)).toBe(false)
    })
  })

  it('should pass all theorem tests', () => {
    const results = runTemporalLogicTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
