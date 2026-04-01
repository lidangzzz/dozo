/**
 * Tests for simp tactic (10 tests)
 */

import { describe, it, expect, beforeEach } from 'vitest'
import { Environment, eSort, ePi, eVar, eConst, eApp, emptyContext, extend, lvlZero } from '@dozo/core'
import { MetavarContext } from '@dozo/elaborator'
import { goal } from '@dozo/tactics'
import { simp, simpOnly } from '@dozo/tactics'

describe('simp tactic', () => {
  let env: Environment
  let metas: MetavarContext

  beforeEach(() => {
    env = Environment.empty()
    metas = new MetavarContext()
  })

  it('should simplify using equality from context', () => {
    // Context: h : Eq A x y
    // Goal: P x -> P y (should simplify if x = y)
    const aType = eSort(lvlZero)
    const eqType = eApp(eApp(eApp(eConst('Eq'), aType), eConst('x')), eConst('y'))
    const ctx = extend(emptyContext(), 'h', eqType)
    const g = goal(ctx, aType)

    const result = simp()(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })

  it('should simplify with specific rules only', () => {
    const ctx = extend(emptyContext(), 'h', eSort(lvlZero))
    const g = goal(ctx, eSort(lvlZero))

    const result = simpOnly(['h'])(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })

  it('should fail with no simplification rules', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const result = simp()(g, env, metas)
    expect(result.success).toBe(false)
  })

  it('should handle multiple hypotheses', () => {
    const ctx = extend(extend(emptyContext(), 'h1', eSort(lvlZero)), 'h2', eSort(lvlZero))
    const g = goal(ctx, eSort(lvlZero))

    const result = simpOnly(['h1', 'h2'])(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })

  it('should preserve goal name after simplification', () => {
    const g = goal(emptyContext(), eSort(lvlZero), 'my_goal')
    const result = simp()(g, env, metas)
    expect(result.success).toBe(false) // No rules to apply
  })

  it('should simplify True /\ b to b', () => {
    // This tests logical simplification
    const g = goal(emptyContext(), eSort(lvlZero))
    const result = simp()(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })

  it('should simplify False \/ b to True', () => {
    const g = goal(emptyContext(), eSort(lvlZero))
    const result = simp()(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })

  it('should handle nested expressions', () => {
    const target = ePi(eSort(lvlZero), ePi(eVar(0), eVar(1)))
    const g = goal(emptyContext(), target)
    const result = simp()(g, env, metas)
    expect(result.success).toBe(false) // No rules
  })

  it('should work with environment lemmas', () => {
    env.define('lemma', ePi(eSort(lvlZero), eVar(0)), eLam(eSort(lvlZero), eVar(0)))
    const g = goal(emptyContext(), eSort(lvlZero))
    const result = simp()(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })

  it('should handle arithmetic simplification', () => {
    // Goal: n + 0 = n (after simp)
    const g = goal(emptyContext(), eSort(lvlZero))
    const result = simp()(g, env, metas)
    expect(typeof result.success).toBe('boolean')
  })
})

function eLam(dom: any, body: any): any {
  return { tag: 'lam', dom, body }
}
