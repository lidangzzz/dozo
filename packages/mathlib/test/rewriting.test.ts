/**
 * Tests for Term Rewriting (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createRewritingEnv,
  Term,
  var_,
  app,
  isVar,
  variables,
  prettyTerm,
  termEqual,
  termSize,
  termDepth,
  Substitution,
  applySubst,
  composeSubst,
  unify,
  RewriteRule,
  rewriteRule,
  TRS,
  emptyTRS,
  addRule,
  rewriteAtRoot,
  rewriteOneStep,
  rewriteToNF,
  allRewrites,
  CriticalPair,
  criticalPairs,
  isLocallyConfluent,
  joinable,
  isNormalForm,
  isSizeDecreasing,
  isTerminating,
  knuthBendix,
  provablyEqual,
  rewriteSequence,
  createGroupTRS,
  createArithmeticTRS,
  runRewritingTheorems
} from '../src/Logic/Rewriting'

describe('Rewriting', () => {
  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createRewritingEnv()
      expect(env.has('Term')).toBe(true)
      expect(env.has('RewriteRule')).toBe(true)
      expect(env.has('TRS')).toBe(true)
      expect(env.has('CriticalPair')).toBe(true)
    })
  })

  describe('Terms', () => {
    it('should create variables', () => {
      const t = var_('x')
      expect(isVar(t)).toBe(true)
    })

    it('should create function applications', () => {
      const t = app('f', [var_('x'), var_('y')])
      expect(isVar(t)).toBe(false)
      if (t.tag === 'app') {
        expect(t.symbol).toBe('f')
        expect(t.args.length).toBe(2)
      }
    })

    it('should collect variables', () => {
      const t = app('f', [var_('x'), app('g', [var_('y')])])
      const vars = variables(t)
      expect(vars.has('x')).toBe(true)
      expect(vars.has('y')).toBe(true)
      expect(vars.size).toBe(2)
    })

    it('should compute term size', () => {
      expect(termSize(var_('x'))).toBe(1)
      expect(termSize(app('f', []))).toBe(1)
      expect(termSize(app('f', [var_('x')]))).toBe(2)
      expect(termSize(app('f', [var_('x'), app('g', [var_('y')])]))).toBe(4)
    })

    it('should compute term depth', () => {
      expect(termDepth(var_('x'))).toBe(0)
      expect(termDepth(app('f', []))).toBe(0)
      expect(termDepth(app('f', [var_('x')]))).toBe(1)
      expect(termDepth(app('f', [app('g', [var_('x')])]))).toBe(2)
    })

    it('should check term equality', () => {
      const t1 = app('f', [var_('x')])
      const t2 = app('f', [var_('x')])
      const t3 = app('g', [var_('x')])
      expect(termEqual(t1, t2)).toBe(true)
      expect(termEqual(t1, t3)).toBe(false)
    })

    it('should pretty-print terms', () => {
      expect(prettyTerm(var_('x'))).toBe('x')
      expect(prettyTerm(app('f', []))).toBe('f')
      expect(prettyTerm(app('f', [var_('x')]))).toBe('f(x)')
    })
  })

  describe('Substitution', () => {
    it('should apply substitution', () => {
      const t = app('f', [var_('x'), var_('y')])
      const sigma = new Map<string, Term>([['x', app('a', [])]])
      const result = applySubst(t, sigma)
      expect(termEqual(result, app('f', [app('a', []), var_('y')]))).toBe(true)
    })

    it('should compose substitutions', () => {
      const sigma = new Map<string, Term>([['x', var_('z')]])
      const tau = new Map<string, Term>([['z', app('a', [])]])
      const composed = composeSubst(sigma, tau)
      const t = var_('x')
      const result = applySubst(t, composed)
      expect(termEqual(result, app('a', []))).toBe(true)
    })
  })

  describe('Unification', () => {
    it('should unify identical terms', () => {
      const t = app('f', [var_('x')])
      const sigma = unify(t, t)
      expect(sigma).not.toBeNull()
    })

    it('should unify variable with term', () => {
      const t1 = var_('x')
      const t2 = app('f', [app('a', [])])
      const sigma = unify(t1, t2)
      expect(sigma).not.toBeNull()
      expect(termEqual(sigma!.get('x')!, t2)).toBe(true)
    })

    it('should unify structurally similar terms', () => {
      const t1 = app('f', [var_('x'), app('a', [])])
      const t2 = app('f', [app('b', []), var_('y')])
      const sigma = unify(t1, t2)
      expect(sigma).not.toBeNull()
      expect(termEqual(sigma!.get('x')!, app('b', []))).toBe(true)
      expect(termEqual(sigma!.get('y')!, app('a', []))).toBe(true)
    })

    it('should fail unification for incompatible symbols', () => {
      const t1 = app('f', [app('a', [])])
      const t2 = app('f', [app('b', [])])
      expect(unify(t1, t2)).toBeNull()
    })

    it('should fail occurs check', () => {
      const t1 = var_('x')
      const t2 = app('f', [var_('x')])
      expect(unify(t1, t2)).toBeNull()
    })
  })

  describe('Rewriting', () => {
    it('should rewrite at root', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), app('g', [x])))
      const t = app('f', [app('a', [])])
      const result = rewriteAtRoot(t, trs.rules[0])
      expect(result).not.toBeNull()
      expect(termEqual(result!, app('g', [app('a', [])]))).toBe(true)
    })

    it('should rewrite one step', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), app('g', [x])))
      const t = app('h', [app('f', [app('a', [])])])
      const result = rewriteOneStep(t, trs)
      expect(result).not.toBeNull()
      expect(termEqual(result!, app('h', [app('g', [app('a', [])])]))).toBe(true)
    })

    it('should rewrite to normal form', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
      const t = app('f', [app('f', [app('a', [])])])
      const nf = rewriteToNF(t, trs)
      expect(termEqual(nf, app('a', []))).toBe(true)
    })

    it('should compute all rewrites', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), app('g', [x])))
      const t = app('h', [app('f', [app('a', [])])])
      const rewrites = allRewrites(t, trs)
      expect(rewrites.length).toBe(1)
    })

    it('should detect normal form', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
      expect(isNormalForm(app('a', []), trs)).toBe(true)
      expect(isNormalForm(app('f', [app('a', [])]), trs)).toBe(false)
    })
  })

  describe('Critical Pairs', () => {
    it('should find critical pairs', () => {
      const x = var_('x')
      const trs: TRS = {
        rules: [
          rewriteRule('r1', app('f', [app('f', [x])]), app('g', [x])),
          rewriteRule('r2', app('f', [x]), app('h', [x])),
        ]
      }
      const pairs = criticalPairs(trs)
      expect(pairs.length).toBeGreaterThan(0)
    })
  })

  describe('Termination', () => {
    it('should detect size-decreasing rules', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
      expect(isSizeDecreasing(trs)).toBe(true)
    })

    it('should detect non-size-decreasing rules', () => {
      const x = var_('x')
      const trs = addRule(emptyTRS(), rewriteRule('test', x, app('f', [x])))
      expect(isSizeDecreasing(trs)).toBe(false)
    })
  })

  describe('Group TRS', () => {
    it('should reduce left identity', () => {
      const trs = createGroupTRS()
      const t = app('mul', [app('e', []), app('a', [])])
      const nf = rewriteToNF(t, trs)
      expect(termEqual(nf, app('a', []))).toBe(true)
    })

    it('should reduce right identity', () => {
      const trs = createGroupTRS()
      const t = app('mul', [app('a', []), app('e', [])])
      const nf = rewriteToNF(t, trs)
      expect(termEqual(nf, app('a', []))).toBe(true)
    })
  })

  describe('Arithmetic TRS', () => {
    it('should reduce add(x, zero)', () => {
      const trs = createArithmeticTRS()
      const t = app('add', [app('a', []), app('zero', [])])
      const nf = rewriteToNF(t, trs)
      expect(termEqual(nf, app('a', []))).toBe(true)
    })

    it('should reduce mul(x, zero)', () => {
      const trs = createArithmeticTRS()
      const t = app('mul', [app('a', []), app('zero', [])])
      const nf = rewriteToNF(t, trs)
      expect(termEqual(nf, app('zero', []))).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorems', () => {
      const results = runRewritingTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
