/**
 * Tests for substitution and de Bruijn indices.
 */

import { describe, it, expect } from 'vitest'
import {
  eVar,
  eLam,
  eApp,
  ePi,
  eSort,
  lvlZero,
} from '@dozo/core'
import { lift, subst, subst0, exprEq } from '@dozo/core'

describe('De Bruijn Indices', () => {
  describe('lift', () => {
    it('should lift free variables', () => {
      // #0 -> #1
      const e = eVar(0)
      const lifted = lift(e, 0)
      expect(exprEq(lifted, eVar(1))).toBe(true)
    })

    it('should not lift bound variables', () => {
      // #0 under binder should stay #0
      const e = eLam(eSort(lvlZero), eVar(0))
      const lifted = lift(e, 0)
      expect(exprEq(lifted, e)).toBe(true)
    })
  })

  describe('subst', () => {
    it('should substitute free variables', () => {
      // subst #0 with #1 in #0 -> #1
      const e = eVar(0)
      const s = eVar(1)
      const result = subst(0, s, e)
      expect(exprEq(result, eVar(1))).toBe(true)
    })

    it('should not substitute bound variables', () => {
      // subst #0 with #1 in λ. #0 -> λ. #0
      const e = eLam(eSort(lvlZero), eVar(0))
      const s = eVar(1)
      const result = subst(0, s, e)
      expect(exprEq(result, e)).toBe(true)
    })

    it('should handle β-reduction manually', () => {
      // (λ. #0) #1 -> subst #0 with #1 in #0 -> #1
      const lam = eLam(eSort(lvlZero), eVar(0))
      const arg = eVar(1)
      const result = subst0(arg, lam.body)
      // subst0 replaces #0 with arg, so #0 becomes arg (which is #1)
      expect(exprEq(result, arg)).toBe(true)
    })
  })

  describe('exprEq', () => {
    it('should detect equal expressions', () => {
      expect(exprEq(eVar(0), eVar(0))).toBe(true)
      expect(exprEq(eSort(lvlZero), eSort(lvlZero))).toBe(true)
    })

    it('should detect unequal expressions', () => {
      expect(exprEq(eVar(0), eVar(1))).toBe(false)
    })

    it('should compare complex expressions', () => {
      const e1 = eApp(eVar(0), eVar(1))
      const e2 = eApp(eVar(0), eVar(1))
      expect(exprEq(e1, e2)).toBe(true)
    })
  })
})
