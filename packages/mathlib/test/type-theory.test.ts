/**
 * Tests for Type Theory module (Calculus of Constructions type checker)
 */

import { describe, it, expect } from 'vitest'
import {
  createTypeTheoryEnv,
  runTypeTheoryTheorems,
  // Expression types
  type TTExpr,
  type Level,
  type Context,
  lvlZeroL,
  lvlSuccL,
  lvlMaxL,
  isLevelZeroL,
  levelEqL,
  ttVar,
  ttSort,
  ttPi,
  ttLam,
  ttApp,
  ttConst,
  // Context operations
  emptyContext,
  extendContext,
  lookupContext,
  // Type checking
  inferType,
  checkType,
  isType,
  // Reduction
  whnf,
  normalize,
  betaReduce,
  // Conversion checking
  isConvertible,
  isDefEq,
} from '../src/Logic/TypeTheory'

describe('TypeTheory: Environment', () => {
  it('should create environment with Prop, Type, DependentType axioms', () => {
    const env = createTypeTheoryEnv()
    expect(env.has('Prop')).toBe(true)
    expect(env.has('Type')).toBe(true)
    expect(env.has('DependentType')).toBe(true)
  })

  it('should have Prop as an axiom (no definition)', () => {
    const env = createTypeTheoryEnv()
    const prop = env.getDefinition('Prop')
    expect(prop).toBeDefined()
    expect(prop!.isAxiom).toBe(true)
  })

  it('should have Type as an axiom', () => {
    const env = createTypeTheoryEnv()
    const type = env.getDefinition('Type')
    expect(type).toBeDefined()
    expect(type!.isAxiom).toBe(true)
  })

  it('should have DependentType as an axiom', () => {
    const env = createTypeTheoryEnv()
    const dt = env.getDefinition('DependentType')
    expect(dt).toBeDefined()
    expect(dt!.isAxiom).toBe(true)
  })
})

describe('TypeTheory: Level operations', () => {
  it('should recognize zero level', () => {
    expect(isLevelZeroL(lvlZeroL)).toBe(true)
    expect(isLevelZeroL(lvlSuccL(lvlZeroL))).toBe(false)
  })

  it('should compare levels for equality', () => {
    expect(levelEqL(lvlZeroL, lvlZeroL)).toBe(true)
    expect(levelEqL(lvlSuccL(lvlZeroL), lvlSuccL(lvlZeroL))).toBe(true)
    expect(levelEqL(lvlZeroL, lvlSuccL(lvlZeroL))).toBe(false)
    expect(levelEqL(lvlMaxL(lvlZeroL, lvlSuccL(lvlZeroL)), lvlMaxL(lvlZeroL, lvlSuccL(lvlZeroL)))).toBe(true)
    expect(levelEqL(lvlMaxL(lvlZeroL, lvlZeroL), lvlMaxL(lvlSuccL(lvlZeroL), lvlZeroL))).toBe(false)
  })
})

describe('TypeTheory: Context operations', () => {
  it('should create an empty context', () => {
    const ctx = emptyContext()
    expect(ctx).toEqual([])
  })

  it('should extend context with bindings', () => {
    const ctx = emptyContext()
    const sort = ttSort(lvlSuccL(lvlZeroL))
    const ctx1 = extendContext(ctx, 'x', sort)
    expect(ctx1).toHaveLength(1)
    expect(ctx1[0].name).toBe('x')
    expect(ctx1[0].type).toBe(sort)
  })

  it('should look up bindings by index', () => {
    const ctx = emptyContext()
    const sortA = ttSort(lvlSuccL(lvlZeroL))
    const sortB = ttSort(lvlSuccL(lvlSuccL(lvlZeroL)))
    const ctx1 = extendContext(extendContext(ctx, 'x', sortA), 'y', sortB)

    // Index 0 is innermost (y)
    const entry0 = lookupContext(ctx1, 0)
    expect(entry0).not.toBeNull()
    expect(entry0!.name).toBe('y')

    // Index 1 is next (x)
    const entry1 = lookupContext(ctx1, 1)
    expect(entry1).not.toBeNull()
    expect(entry1!.name).toBe('x')
  })

  it('should return null for out-of-bounds lookup', () => {
    const ctx = emptyContext()
    expect(lookupContext(ctx, 0)).toBeNull()
    expect(lookupContext(ctx, -1)).toBeNull()
  })
})

describe('TypeTheory: Reduction', () => {
  it('should reduce identity application via whnf', () => {
    // (lambda x : Type. x) Prop => Prop
    const term = ttApp(ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0)), ttSort(lvlZeroL))
    const result = whnf(term)
    expect(result.tag).toBe('sort')
  })

  it('should normalize fully under binders', () => {
    const idFn = ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0))
    const applied = ttApp(idFn, ttSort(lvlZeroL))
    const result = normalize(applied)
    expect(result.tag).toBe('sort')
    if (result.tag === 'sort') {
      expect(levelEqL(result.level, lvlZeroL)).toBe(true)
    }
  })

  it('should perform beta reduction', () => {
    const term = ttApp(ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0)), ttSort(lvlZeroL))
    const reduced = betaReduce(term)
    expect(reduced.tag).toBe('sort')
    if (reduced.tag === 'sort') {
      expect(levelEqL(reduced.level, lvlZeroL)).toBe(true)
    }
  })

  it('should handle nested beta reduction', () => {
    // (lambda x. (lambda y. x)) a b => a
    const inner = ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(1))
    const applied1 = ttApp(inner, ttSort(lvlSuccL(lvlSuccL(lvlZeroL))))
    const applied2 = ttApp(ttLam(ttSort(lvlSuccL(lvlZeroL)), applied1), ttSort(lvlZeroL))
    const result = normalize(applied2)
    expect(result.tag).toBe('sort')
    if (result.tag === 'sort') {
      expect(levelEqL(result.level, lvlZeroL)).toBe(true)
    }
  })

  it('should not reduce non-redex', () => {
    // Sort 0 is already in WHNF
    const sort = ttSort(lvlZeroL)
    expect(whnf(sort)).toBe(sort)
  })
})

describe('TypeTheory: Conversion checking', () => {
  it('should find identical expressions convertible', () => {
    const a = ttSort(lvlZeroL)
    const b = ttSort(lvlZeroL)
    expect(isConvertible(a, b)).toBe(true)
  })

  it('should find beta-equivalent expressions convertible', () => {
    // (lambda x. x) y is convertible to y
    const lhs = ttApp(ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0)), ttSort(lvlZeroL))
    const rhs = ttSort(lvlZeroL)
    expect(isConvertible(lhs, rhs)).toBe(true)
  })

  it('should find non-equivalent expressions not convertible', () => {
    const a = ttSort(lvlZeroL)
    const b = ttSort(lvlSuccL(lvlZeroL))
    expect(isConvertible(a, b)).toBe(false)
  })

  it('definitional equality should match convertibility', () => {
    const a = ttApp(ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0)), ttSort(lvlZeroL))
    const b = ttSort(lvlZeroL)
    expect(isDefEq(a, b)).toBe(true)
    expect(isDefEq(ttSort(lvlZeroL), ttSort(lvlSuccL(lvlZeroL)))).toBe(false)
  })
})

describe('TypeTheory: Type checking', () => {
  it('should check isType for sorts', () => {
    expect(isType(ttSort(lvlZeroL))).toBe(true)
    expect(isType(ttSort(lvlSuccL(lvlZeroL)))).toBe(true)
  })

  it('should check isType for Pi types', () => {
    const piType = ttPi(ttSort(lvlZeroL), ttSort(lvlZeroL))
    expect(isType(piType)).toBe(true)
  })

  it('should not consider variables as types', () => {
    expect(isType(ttVar(0))).toBe(false)
  })

  it('should infer type of Sort', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    const result = inferType(env, ctx, ttSort(lvlZeroL))
    expect(result).not.toBeNull()
    expect(result!.tag).toBe('sort')
    if (result!.tag === 'sort') {
      // Sort 0 : Sort 1
      expect(levelEqL(result!.level, lvlSuccL(lvlZeroL))).toBe(true)
    }
  })

  it('should infer type of identity function', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    const A = ttSort(lvlSuccL(lvlZeroL))
    const idFn = ttLam(A, ttVar(0))
    const result = inferType(env, ctx, idFn)
    expect(result).not.toBeNull()
    // Should be Pi (x : A) -> A
    expect(result!.tag).toBe('pi')
  })

  it('should check type of identity function', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    const A = ttSort(lvlSuccL(lvlZeroL))
    const idFn = ttLam(A, ttVar(0))
    const idType = ttPi(A, A)
    expect(checkType(env, ctx, idFn, idType)).toBe(true)
  })

  it('should check type of const function', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    const A = ttSort(lvlSuccL(lvlZeroL))
    const B = ttSort(lvlSuccL(lvlSuccL(lvlZeroL)))
    const constFn = ttLam(A, ttLam(B, ttVar(1)))
    const constType = ttPi(A, ttPi(B, A))
    expect(checkType(env, ctx, constFn, constType)).toBe(true)
  })

  it('should reject ill-typed application', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    // Trying to apply a non-function
    const bad = ttApp(ttSort(lvlZeroL), ttSort(lvlZeroL))
    const result = inferType(env, ctx, bad)
    expect(result).toBeNull()
  })

  it('should look up constants from environment', () => {
    const env = { entries: new Map() }
    env.entries.set('Prop', {
      name: 'Prop',
      type: ttSort(lvlSuccL(lvlZeroL)),
      isAxiom: true,
    })
    const ctx = emptyContext()
    const result = inferType(env, ctx, ttConst('Prop'))
    expect(result).not.toBeNull()
    expect(result!.tag).toBe('sort')
  })

  it('should return null for undefined constants', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    const result = inferType(env, ctx, ttConst('Unknown'))
    expect(result).toBeNull()
  })
})

describe('TypeTheory: Church numerals', () => {
  const env = { entries: new Map() }
  const ctx = emptyContext()
  const A = ttSort(lvlSuccL(lvlZeroL))

  it('should type-check Church zero', () => {
    const churchType = ttPi(ttPi(A, A), ttPi(A, A))
    const zero = ttLam(ttPi(A, A), ttLam(A, ttVar(0)))
    expect(checkType(env, ctx, zero, churchType)).toBe(true)
  })

  it('should type-check Church one', () => {
    const churchType = ttPi(ttPi(A, A), ttPi(A, A))
    const one = ttLam(ttPi(A, A), ttLam(A, ttApp(ttVar(1), ttVar(0))))
    expect(checkType(env, ctx, one, churchType)).toBe(true)
  })

  it('should type-check Church two', () => {
    const churchType = ttPi(ttPi(A, A), ttPi(A, A))
    const two = ttLam(ttPi(A, A), ttLam(A, ttApp(ttVar(1), ttApp(ttVar(1), ttVar(0)))))
    expect(checkType(env, ctx, two, churchType)).toBe(true)
  })

  it('should type-check Church successor', () => {
    const churchType = ttPi(ttPi(A, A), ttPi(A, A))
    const succ = ttLam(
      churchType,
      ttLam(
        ttPi(A, A),
        ttLam(A, ttApp(ttVar(1), ttApp(ttApp(ttVar(2), ttVar(1)), ttVar(0))))
      )
    )
    const succType = ttPi(churchType, churchType)
    const result = inferType(env, ctx, succ)
    expect(result).not.toBeNull()
    expect(isConvertible(result!, succType, env)).toBe(true)
  })
})

describe('TypeTheory: Prop and impredicativity', () => {
  it('should have Prop : Sort 1', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    const result = inferType(env, ctx, ttSort(lvlZeroL))
    expect(result).not.toBeNull()
    expect(result!.tag).toBe('sort')
    if (result!.tag === 'sort') {
      expect(levelEqL(result!.level, lvlSuccL(lvlZeroL))).toBe(true)
    }
  })

  it('should demonstrate impredicativity for dependent Prop quantification', () => {
    const env = { entries: new Map() }
    const ctx = emptyContext()
    // Pi(A:Prop). Pi(_:A). A : Prop (impredicative)
    const impredType = ttPi(
      ttSort(lvlZeroL),
      ttPi(ttVar(0), ttVar(1))
    )
    const result = inferType(env, ctx, impredType)
    expect(result).not.toBeNull()
    expect(result!.tag).toBe('sort')
    if (result!.tag === 'sort') {
      // The body Pi(_:A). A is in Prop because:
      // Under (A:Prop, _:A), body var(1) has type Prop (Sort 0)
      // So the inner Pi : Prop, outer Pi : Prop (impredicative)
      expect(levelEqL(result!.level, lvlZeroL)).toBe(true)
    }
  })
})

describe('TypeTheory: runTypeTheoryTheorems', () => {
  it('should return a non-empty array of results', () => {
    const results = runTypeTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have all theorems pass', () => {
    const results = runTypeTheoryTheorems()
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })

  it('should include identity function theorem', () => {
    const results = runTypeTheoryTheorems()
    const idThm = results.find(r => r.name.includes('Identity function'))
    expect(idThm).toBeDefined()
    expect(idThm!.result).toBe(true)
  })

  it('should include const function theorem', () => {
    const results = runTypeTheoryTheorems()
    const constThm = results.find(r => r.name.includes('Const function'))
    expect(constThm).toBeDefined()
    expect(constThm!.result).toBe(true)
  })

  it('should include Church numerals theorem', () => {
    const results = runTypeTheoryTheorems()
    const churchThms = results.filter(r => r.name.includes('Church numerals'))
    expect(churchThms.length).toBeGreaterThan(0)
    for (const t of churchThms) {
      expect(t.result).toBe(true)
    }
  })

  it('should include Prop is a type theorem', () => {
    const results = runTypeTheoryTheorems()
    const propThms = results.filter(r => r.name.includes('Prop is a type'))
    expect(propThms.length).toBeGreaterThan(0)
    for (const t of propThms) {
      expect(t.result).toBe(true)
    }
  })

  it('should include beta reduction theorem', () => {
    const results = runTypeTheoryTheorems()
    const betaThms = results.filter(r => r.name.includes('Beta reduction'))
    expect(betaThms.length).toBeGreaterThan(0)
    for (const t of betaThms) {
      expect(t.result).toBe(true)
    }
  })

  it('should include universe hierarchy theorem', () => {
    const results = runTypeTheoryTheorems()
    const univThms = results.filter(r => r.name.includes('Universe hierarchy'))
    expect(univThms.length).toBeGreaterThan(0)
    for (const t of univThms) {
      expect(t.result).toBe(true)
    }
  })
})
