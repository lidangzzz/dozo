/**
 * Tests for Lambda Calculus (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createLambdaCalculusEnv,
  LamTerm,
  lamVar,
  lamAbs,
  lamApp,
  prettyLam,
  shift,
  subst,
  isValue,
  betaStep,
  betaNormalize,
  alphaEquiv,
  churchNum,
  churchTrue,
  churchFalse,
  churchIf,
  churchSucc,
  churchAdd,
  churchMul,
  churchPair,
  churchFst,
  churchSnd,
  yCombinator,
  LamType,
  baseType,
  arrowType,
  prettyType,
  typeEqual,
  TypeContext,
  inferType,
  checkType,
  countRedexes,
  lamSize,
  runLambdaCalculusTheorems
} from '../src/Logic/LambdaCalculus'

describe('Lambda Calculus', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createLambdaCalculusEnv()
      expect(env.has('LamTerm')).toBe(true)
      expect(env.has('LamType')).toBe(true)
      expect(env.has('Reduction')).toBe(true)
      expect(env.has('Normalization')).toBe(true)
    })
  })

  describe('Terms', () => {
    it('should create variables', () => {
      const t = lamVar(0)
      expect(t.tag).toBe('var')
    })

    it('should create abstractions', () => {
      const t = lamAbs(lamVar(0))
      expect(t.tag).toBe('lam')
    })

    it('should create applications', () => {
      const t = lamApp(lamVar(0), lamVar(1))
      expect(t.tag).toBe('app')
    })

    it('should pretty-print', () => {
      expect(prettyLam(lamVar(0))).toBe('0')
      expect(prettyLam(lamAbs(lamVar(0)))).toBe('λ.0')
    })

    it('should detect values', () => {
      expect(isValue(lamAbs(lamVar(0)))).toBe(true)
      expect(isValue(lamVar(0))).toBe(false)
    })

    it('should compute size', () => {
      expect(lamSize(lamVar(0))).toBe(1)
      expect(lamSize(lamAbs(lamVar(0)))).toBe(2)
      expect(lamSize(lamApp(lamVar(0), lamVar(1)))).toBe(3)
    })
  })

  describe('Substitution', () => {
    it('should shift variables', () => {
      const t = shift(lamVar(0), 2)
      expect(t).toEqual({ tag: 'var', idx: 2 })
    })

    it('should not shift bound variables', () => {
      const t = lamAbs(lamVar(0))
      const shifted = shift(t, 2)
      // λ.0 should become λ.0 (index 0 is bound)
      expect(shifted).toEqual({ tag: 'lam', body: { tag: 'var', idx: 0 } })
    })

    it('should substitute', () => {
      const result = subst(lamVar(0), 0, lamVar(5))
      expect(alphaEquiv(result, lamVar(5))).toBe(true)
    })
  })

  describe('Beta Reduction', () => {
    it('should reduce identity application', () => {
      // (λ.0) x → x
      const id = lamAbs(lamVar(0))
      const app = lamApp(id, lamVar(0))
      const result = betaStep(app)
      expect(result).not.toBeNull()
      expect(alphaEquiv(result!, lamVar(0))).toBe(true)
    })

    it('should normalize', () => {
      const id = lamAbs(lamVar(0))
      const app = lamApp(id, id)
      const nf = betaNormalize(app)
      expect(nf.tag).toBe('lam')
    })

    it('should not reduce normal forms', () => {
      expect(betaStep(lamVar(0))).toBeNull()
      expect(betaStep(lamAbs(lamVar(0)))).toBeNull()
    })
  })

  describe('Alpha Equivalence', () => {
    it('should be reflexive', () => {
      const t = lamAbs(lamAbs(lamApp(lamVar(0), lamVar(1))))
      expect(alphaEquiv(t, t)).toBe(true)
    })

    it('should detect non-equivalence', () => {
      expect(alphaEquiv(lamVar(0), lamVar(1))).toBe(false)
    })
  })

  describe('Church Encodings', () => {
    it('should create Church numeral 0', () => {
      const zero = churchNum(0)
      expect(zero.tag).toBe('lam')
      if (zero.tag === 'lam') {
        expect(zero.body.tag).toBe('lam')
      }
    })

    it('should create Church numeral 1', () => {
      const one = churchNum(1)
      expect(one.tag).toBe('lam')
    })

    it('should create Church booleans', () => {
      expect(churchTrue.tag).toBe('lam')
      expect(churchFalse.tag).toBe('lam')
    })

    it('should apply successor', () => {
      const one = churchNum(1)
      const result = betaNormalize(lamApp(churchSucc, one), 100)
      expect(result.tag).toBe('lam')
    })

    it('should add Church numerals', () => {
      const one = churchNum(1)
      const two = churchNum(2)
      const sum = lamApp(lamApp(churchAdd, one), two)
      const result = betaNormalize(sum, 200)
      expect(result.tag).toBe('lam')
    })

    it('should multiply Church numerals', () => {
      const two = churchNum(2)
      const three = churchNum(3)
      const prod = lamApp(lamApp(churchMul, two), three)
      const result = betaNormalize(prod, 200)
      expect(result.tag).toBe('lam')
    })
  })

  describe('Types', () => {
    it('should create base types', () => {
      const t = baseType('Nat')
      expect(t.tag).toBe('base')
    })

    it('should create arrow types', () => {
      const t = arrowType(baseType('Nat'), baseType('Bool'))
      expect(t.tag).toBe('arrow')
    })

    it('should check type equality', () => {
      const t1 = arrowType(baseType('A'), baseType('B'))
      const t2 = arrowType(baseType('A'), baseType('B'))
      expect(typeEqual(t1, t2)).toBe(true)
    })

    it('should detect type inequality', () => {
      const t1 = arrowType(baseType('A'), baseType('B'))
      const t2 = arrowType(baseType('B'), baseType('A'))
      expect(typeEqual(t1, t2)).toBe(false)
    })

    it('should pretty-print types', () => {
      expect(prettyType(baseType('Nat'))).toBe('Nat')
      expect(prettyType(arrowType(baseType('A'), baseType('B')))).toBe('A → B')
    })

    it('should check identity type', () => {
      const a = baseType('A')
      const identity = lamAbs(lamVar(0))
      expect(checkType([], identity, arrowType(a, a))).toBe(true)
    })
  })

  describe('Counting', () => {
    it('should count redexes', () => {
      const id = lamAbs(lamVar(0))
      const app = lamApp(id, lamVar(0))
      expect(countRedexes(app)).toBe(1)
      expect(countRedexes(lamVar(0))).toBe(0)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runLambdaCalculusTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
