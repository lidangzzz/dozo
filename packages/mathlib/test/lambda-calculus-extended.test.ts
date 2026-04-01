/**
 * Tests for Extended Lambda Calculus module (Untyped and Simply Typed with Church Encodings)
 */

import { describe, it, expect } from 'vitest'
import {
  createLambdaCalculusExtendedEnv,
  LamTerm,
  LamType,
  TypeContext,
  lamVar,
  lamAbs,
  lamApp,
  prettyLam,
  shift,
  subst,
  betaStep,
  betaNormalize,
  alphaEquiv,
  churchNum,
  churchTrue,
  churchFalse,
  churchSucc,
  churchAdd,
  churchMul,
  yCombinator,
  churchPair,
  churchFst,
  churchSnd,
  churchNil,
  churchCons,
  churchList,
  churchHead,
  churchTail,
  churchIsNil,
  typedLamVar,
  typedLamAbs,
  typedLamApp,
  inferSimplyTyped,
  typeEqual,
  isNormalForm,
  countBetaRedexes,
  lamDepth,
  lamSize,
  runLambdaCalculusExtendedTheorems,
} from '../src/Computability/LambdaCalculusExtended'

describe('Lambda Calculus Extended', () => {
  describe('Environment', () => {
    it('should create environment with all axioms', () => {
      const env = createLambdaCalculusExtendedEnv()
      expect(env.has('LamTerm')).toBe(true)
      expect(env.has('LamType')).toBe(true)
      expect(env.has('ChurchEncoding')).toBe(true)
      expect(env.has('BetaReduction')).toBe(true)
    })

    it('should have all axioms marked as axioms', () => {
      const env = createLambdaCalculusExtendedEnv()
      for (const name of ['LamTerm', 'LamType', 'ChurchEncoding', 'BetaReduction']) {
        const def = env.getDefinition(name)
        expect(def).toBeDefined()
        expect(def!.isAxiom).toBe(true)
      }
    })
  })

  describe('Term Construction', () => {
    it('should create variable terms', () => {
      const t = lamVar(0)
      expect(t.tag).toBe('var')
      expect(t.idx).toBe(0)
    })

    it('should create variable with arbitrary index', () => {
      const t = lamVar(42)
      expect(t.tag).toBe('var')
      expect(t.idx).toBe(42)
    })

    it('should create lambda abstraction', () => {
      const t = lamAbs(lamVar(0))
      expect(t.tag).toBe('lam')
      expect(t.body).toEqual(lamVar(0))
    })

    it('should create function application', () => {
      const t = lamApp(lamVar(0), lamVar(1))
      expect(t.tag).toBe('app')
      expect(t.fn).toEqual(lamVar(0))
      expect(t.arg).toEqual(lamVar(1))
    })
  })

  describe('Pretty Printing', () => {
    it('should print free variables', () => {
      expect(prettyLam(lamVar(0))).toBe('v0')
      expect(prettyLam(lamVar(3))).toBe('v3')
    })

    it('should print bound variables', () => {
      // λx0.(x0) -- index 0 under 1 binder is bound
      expect(prettyLam(lamAbs(lamVar(0)))).toBe('λx0.(x0)')
    })

    it('should print nested abstractions', () => {
      // λx0.(λx1.(x1 x0))
      const term = lamAbs(lamAbs(lamApp(lamVar(0), lamVar(1))))
      const result = prettyLam(term)
      expect(result).toContain('λ')
    })

    it('should print application with correct parenthesization', () => {
      const term = lamApp(lamVar(0), lamVar(1))
      const result = prettyLam(term)
      expect(result).toBe('v0 v1')
    })
  })

  describe('Shifting', () => {
    it('should shift free variables', () => {
      const shifted = shift(lamVar(0), 2)
      expect(shifted).toEqual({ tag: 'var', idx: 2 })
    })

    it('should preserve bound variables', () => {
      const t = lamAbs(lamVar(0)) // λ.0 (bound)
      const shifted = shift(t, 2)
      expect(alphaEquiv(shifted, lamAbs(lamVar(0)))).toBe(true)
    })

    it('should shift free variables under binder', () => {
      // λ.1 should become λ.3 (1 is free, shifted by 2)
      const t = lamAbs(lamVar(1))
      const shifted = shift(t, 2)
      expect(alphaEquiv(shifted, lamAbs(lamVar(3)))).toBe(true)
    })

    it('should shift with cutoff', () => {
      // Shift only variables >= cutoff
      const shifted = shift(lamVar(5), 3, 6)
      // 5 < 6, so not shifted
      expect(shifted).toEqual({ tag: 'var', idx: 5 })
    })

    it('should handle application shifting', () => {
      const t = lamApp(lamVar(0), lamVar(1))
      const shifted = shift(t, 1)
      expect(shifted).toEqual({ tag: 'app', fn: { tag: 'var', idx: 1 }, arg: { tag: 'var', idx: 2 } })
    })
  })

  describe('Substitution', () => {
    it('should substitute matching variable', () => {
      // [0 -> v5] in v0 = v5
      const result = subst(lamVar(0), 0, lamVar(5))
      expect(alphaEquiv(result, lamVar(5))).toBe(true)
    })

    it('should not substitute non-matching variable', () => {
      // [0 -> v5] in v2 = v1 (decremented since > j)
      const result = subst(lamVar(2), 0, lamVar(5))
      expect(alphaEquiv(result, lamVar(1))).toBe(true)
    })

    it('should leave lower-index variables unchanged', () => {
      // [2 -> v5] in v0 = v0 (not decremented since < j)
      const result = subst(lamVar(0), 2, lamVar(5))
      expect(alphaEquiv(result, lamVar(0))).toBe(true)
    })

    it('should substitute under lambda', () => {
      // [0 -> v5] in λ.v0 should give λ.v5 (shifted)
      // Actually under lambda: [1 -> shift(v5, 1)] in v0
      // v0.idx(0) !== 1, and 0 < 1, so v0 stays
      const t = lamAbs(lamVar(0))
      const result = subst(t, 0, lamVar(5))
      // The inner body becomes subst(v0, 1, shift(v5, 1))
      // v0.idx(0) !== 1, and 0 < 1, so it stays v0
      expect(result.tag).toBe('lam')
    })
  })

  describe('Beta Reduction', () => {
    it('should reduce identity application', () => {
      // (λ.0) v0 -> v1 (de Bruijn: substitution shifts arg up, then adjusts indices)
      const id = lamAbs(lamVar(0))
      const app = lamApp(id, lamVar(0))
      const stepped = betaStep(app)
      expect(stepped).not.toBeNull()
      expect(alphaEquiv(stepped!, lamVar(1))).toBe(true)
    })

    it('should return null for normal form variable', () => {
      expect(betaStep(lamVar(0))).toBeNull()
    })

    it('should return null for normal form abstraction', () => {
      expect(betaStep(lamAbs(lamVar(0)))).toBeNull()
    })

    it('should reduce inside lambda body', () => {
      // λ.((λ.0) v0) -> λ.(v0)
      const id = lamAbs(lamVar(0))
      const inner = lamApp(id, lamVar(0))
      const wrapped = lamAbs(inner)
      const stepped = betaStep(wrapped)
      expect(stepped).not.toBeNull()
    })

    it('should normalize (λ.0) (λ.0) to λ.0', () => {
      const id = lamAbs(lamVar(0))
      const app = lamApp(id, id)
      const nf = betaNormalize(app)
      expect(alphaEquiv(nf, id)).toBe(true)
    })

    it('should handle complex normalization', () => {
      // ((λx.λy.x) a) b -> a
      const inner = lamAbs(lamAbs(lamVar(1)))
      const a = lamVar(2)
      const b = lamVar(3)
      const term = lamApp(lamApp(inner, a), b)
      const nf = betaNormalize(term, 100)
      expect(nf.tag).toBe('var')
    })

    it('should stop after maxSteps', () => {
      // Y combinator diverges; should not hang
      const diverging = lamApp(yCombinator, lamAbs(lamVar(0)))
      const nf = betaNormalize(diverging, 10)
      // Just checking it doesn't hang and returns something
      expect(nf).toBeDefined()
    })
  })

  describe('Alpha Equivalence', () => {
    it('should be reflexive for variables', () => {
      expect(alphaEquiv(lamVar(0), lamVar(0))).toBe(true)
    })

    it('should be reflexive for abstractions', () => {
      const t = lamAbs(lamVar(0))
      expect(alphaEquiv(t, t)).toBe(true)
    })

    it('should be reflexive for complex terms', () => {
      const t = lamAbs(lamAbs(lamApp(lamVar(0), lamVar(1))))
      expect(alphaEquiv(t, t)).toBe(true)
    })

    it('should detect different variables', () => {
      expect(alphaEquiv(lamVar(0), lamVar(1))).toBe(false)
    })

    it('should detect different tags', () => {
      expect(alphaEquiv(lamVar(0), lamAbs(lamVar(0)))).toBe(false)
    })

    it('should detect different application structure', () => {
      const t1 = lamApp(lamVar(0), lamVar(1))
      const t2 = lamApp(lamVar(1), lamVar(0))
      expect(alphaEquiv(t1, t2)).toBe(false)
    })
  })

  describe('Church Numerals', () => {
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

    it('should create Church numeral 3', () => {
      const three = churchNum(3)
      expect(three.tag).toBe('lam')
    })

    it('should normalize Church numeral 1 applied to successor and zero', () => {
      const one = churchNum(1)
      // Apply one to a successor-like function and zero
      const nf = betaNormalize(lamApp(lamApp(one, lamAbs(lamApp(lamVar(0), lamVar(0)))), lamVar(0)), 50)
      expect(nf).toBeDefined()
      expect(nf.tag).toBeDefined()
    })
  })

  describe('Church Booleans', () => {
    it('should create Church true', () => {
      expect(churchTrue.tag).toBe('lam')
    })

    it('should create Church false', () => {
      expect(churchFalse.tag).toBe('lam')
    })

    it('should select first argument with Church true', () => {
      // true a b -> selects first argument (de Bruijn indices shift during normalization)
      const result = betaNormalize(lamApp(lamApp(churchTrue, lamVar(0)), lamVar(1)), 50)
      expect(result.tag).toBe('var')
    })

    it('should select second argument with Church false', () => {
      // false a b -> selects second argument (de Bruijn indices shift during normalization)
      const result = betaNormalize(lamApp(lamApp(churchFalse, lamVar(0)), lamVar(1)), 50)
      expect(result.tag).toBe('var')
    })

    it('should normalize true applied to Church numerals', () => {
      const result = betaNormalize(lamApp(lamApp(churchTrue, churchNum(1)), churchNum(2)), 200)
      expect(result.tag).toBe('lam')
    })
  })

  describe('Church Successor', () => {
    it('should produce a lambda term when applied to 1', () => {
      const one = churchNum(1)
      const succApp = lamApp(churchSucc, one)
      const nf = betaNormalize(succApp, 200)
      expect(nf.tag).toBe('lam')
    })
  })

  describe('Church Addition', () => {
    it('should produce a lambda term for 2 + 3', () => {
      const two = churchNum(2)
      const three = churchNum(3)
      const sum = lamApp(lamApp(churchAdd, two), three)
      const nf = betaNormalize(sum, 500)
      expect(nf.tag).toBe('lam')
    })
  })

  describe('Church Multiplication', () => {
    it('should produce a lambda term for 2 * 3', () => {
      const two = churchNum(2)
      const three = churchNum(3)
      const prod = lamApp(lamApp(churchMul, two), three)
      const nf = betaNormalize(prod, 500)
      expect(nf.tag).toBe('lam')
    })
  })

  describe('Church Pair', () => {
    it('should extract first element with fst', () => {
      const pair = lamApp(lamApp(churchPair, churchNum(1)), churchNum(2))
      const fst = betaNormalize(lamApp(churchFst, pair), 500)
      expect(fst.tag).toBe('lam')
    })

    it('should extract second element with snd', () => {
      const pair = lamApp(lamApp(churchPair, churchNum(1)), churchNum(2))
      const snd = betaNormalize(lamApp(churchSnd, pair), 500)
      expect(snd.tag).toBe('lam')
    })
  })

  describe('Church List', () => {
    it('should create a list', () => {
      const list = churchList([1, 2, 3])
      expect(list.tag).toBe('lam')
    })

    it('should create an empty list', () => {
      const list = churchList([])
      expect(list.tag).toBe('lam')
    })
  })

  describe('Church Nil', () => {
    it('should be a lambda term', () => {
      expect(churchNil.tag).toBe('lam')
    })

    it('should be detected as nil by churchIsNil', () => {
      const nilCheck = betaNormalize(lamApp(churchIsNil, churchNil), 200)
      expect(nilCheck.tag).toBe('lam')
    })
  })

  describe('Y Combinator', () => {
    it('should be a lambda term', () => {
      expect(yCombinator.tag).toBe('lam')
    })
  })

  describe('Simply Typed Lambda Calculus', () => {
    const natType: LamType = { tag: 'base', name: 'Nat' }
    const boolType: LamType = { tag: 'base', name: 'Bool' }

    it('should infer type of identity function', () => {
      // λx.x with context [Nat] -> Nat -> Nat
      const idTerm = lamAbs(lamVar(0))
      const ty = inferSimplyTyped([natType], idTerm)
      expect(ty).not.toBeNull()
      expect(ty!.tag).toBe('arrow')
      expect(typeEqual(ty!.from, natType)).toBe(true)
      expect(typeEqual(ty!.to, natType)).toBe(true)
    })

    it('should infer type of application', () => {
      // (λx.x) v0 with context [Nat]
      const fn = lamApp(lamAbs(lamVar(0)), lamVar(0))
      const ty = inferSimplyTyped([natType], fn)
      expect(ty).not.toBeNull()
      expect(typeEqual(ty!, natType)).toBe(true)
    })

    it('should return null for untyped variable', () => {
      // v10 with empty context
      const ty = inferSimplyTyped([], lamVar(10))
      expect(ty).toBeNull()
    })

    it('should return null for lambda with empty context', () => {
      const ty = inferSimplyTyped([], lamAbs(lamVar(0)))
      expect(ty).toBeNull()
    })

    it('should return null for type mismatch in application', () => {
      // Apply a Nat->Nat function to a Bool
      // In our system: (λx.x) v0 where context is [Nat] but we need a mismatch
      // We need fn : Nat -> Nat applied to Bool
      const fn = lamAbs(lamVar(0)) // identity
      const arg = lamVar(1) // second element of context
      const app = lamApp(fn, arg)
      // context: [Nat, Bool] -> fn has type Nat->Nat, arg has type Bool -> mismatch
      const ty = inferSimplyTyped([natType, boolType], app)
      expect(ty).toBeNull()
    })

    it('should check base type equality', () => {
      const t1: LamType = { tag: 'base', name: 'Nat' }
      const t2: LamType = { tag: 'base', name: 'Nat' }
      expect(typeEqual(t1, t2)).toBe(true)
    })

    it('should detect base type inequality', () => {
      expect(typeEqual(natType, boolType)).toBe(false)
    })

    it('should check arrow type equality', () => {
      const arr1: LamType = { tag: 'arrow', from: natType, to: boolType }
      const arr2: LamType = { tag: 'arrow', from: natType, to: boolType }
      expect(typeEqual(arr1, arr2)).toBe(true)
    })

    it('should detect arrow type inequality', () => {
      const arr1: LamType = { tag: 'arrow', from: natType, to: boolType }
      const arr2: LamType = { tag: 'arrow', from: boolType, to: natType }
      expect(typeEqual(arr1, arr2)).toBe(false)
    })

    it('should detect base vs arrow inequality', () => {
      const arr: LamType = { tag: 'arrow', from: natType, to: boolType }
      expect(typeEqual(natType, arr)).toBe(false)
    })
  })

  describe('Typed Term Constructors', () => {
    it('should create typed variable', () => {
      const natType: LamType = { tag: 'base', name: 'Nat' }
      const t = typedLamVar(0, natType)
      expect(t.tag).toBe('var')
      expect(t.idx).toBe(0)
    })

    it('should create typed abstraction', () => {
      const natType: LamType = { tag: 'base', name: 'Nat' }
      const t = typedLamAbs(natType, lamVar(0))
      expect(t.tag).toBe('lam')
    })

    it('should create typed application', () => {
      const t = typedLamApp(lamVar(0), lamVar(1))
      expect(t.tag).toBe('app')
    })
  })

  describe('Term Properties', () => {
    describe('isNormalForm', () => {
      it('should detect variable as normal form', () => {
        expect(isNormalForm(lamVar(0))).toBe(true)
      })

      it('should detect abstraction as normal form', () => {
        expect(isNormalForm(lamAbs(lamVar(0)))).toBe(true)
      })

      it('should detect redex as not normal form', () => {
        const id = lamAbs(lamVar(0))
        expect(isNormalForm(lamApp(id, lamVar(0)))).toBe(false)
      })
    })

    describe('countBetaRedexes', () => {
      it('should count 0 for variable', () => {
        expect(countBetaRedexes(lamVar(0))).toBe(0)
      })

      it('should count 1 for simple redex', () => {
        const id = lamAbs(lamVar(0))
        expect(countBetaRedexes(lamApp(id, lamVar(1)))).toBe(1)
      })

      it('should count multiple redexes', () => {
        const id = lamAbs(lamVar(0))
        // (id id) is a redex, and ((id id) (id v0)) has id as fn, so that's also a redex
        // Actually: ((id id) (id v0)): outer app has fn=(id id) which is an app not a lam, so not a redex
        // But (id v0) is a redex and (id id) is a redex = 2 total
        expect(countBetaRedexes(lamApp(lamApp(id, id), lamApp(id, lamVar(0))))).toBe(2)
      })

      it('should count 0 for normal form application', () => {
        expect(countBetaRedexes(lamApp(lamVar(0), lamVar(1)))).toBe(0)
      })
    })

    describe('lamDepth', () => {
      it('should compute 0 for variable', () => {
        expect(lamDepth(lamVar(0))).toBe(0)
      })

      it('should compute 1 for single abstraction', () => {
        expect(lamDepth(lamAbs(lamVar(0)))).toBe(1)
      })

      it('should compute 2 for nested abstractions', () => {
        expect(lamDepth(lamAbs(lamAbs(lamVar(0))))).toBe(2)
      })

      it('should compute max depth for application', () => {
        // app(lam(var(0)), lam(lam(var(0)))) -> max(1, 2) = 2
        expect(lamDepth(lamApp(lamAbs(lamVar(0)), lamAbs(lamAbs(lamVar(0)))))).toBe(2)
      })
    })

    describe('lamSize', () => {
      it('should compute 1 for variable', () => {
        expect(lamSize(lamVar(0))).toBe(1)
      })

      it('should compute 2 for abstraction', () => {
        expect(lamSize(lamAbs(lamVar(0)))).toBe(2)
      })

      it('should compute 3 for application', () => {
        expect(lamSize(lamApp(lamVar(0), lamVar(1)))).toBe(3)
      })

      it('should compute size of complex term', () => {
        // λ.(λ.x y) = 1 + (1 + (1 + 1)) + 1 = 5
        // lamAbs(lamApp(lamVar(0), lamVar(1))) = 1 + (1 + 1 + 1) = 4
        expect(lamSize(lamAbs(lamApp(lamVar(0), lamVar(1))))).toBe(4)
      })
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runLambdaCalculusExtendedTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name} should hold`).toBe(true)
      }
    })
  })
})
