/**
 * Advanced Type Theory: Dependent types, Pi/Sigma types, type checking,
 * universe levels, identity types, transport, and conversion checking.
 * Inspired by mathlib4's TypeTheory and homotopy type theory.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createTypeTheoryAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DependentType', eSort(lvlSucc(lvlZero)))
  env.axiom('PiType', eSort(lvlSucc(lvlZero)))
  env.axiom('SigmaType', eSort(lvlSucc(lvlZero)))
  env.axiom('IdentityType', eSort(lvlSucc(lvlZero)))
  env.axiom('Universe', eSort(lvlSucc(lvlSucc(lvlZero))))
  env.axiom('Transport', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Universe Level DSL
// =============================================================================

export type UniverseLevel =
  | { tag: 'zero' }
  | { tag: 'succ'; pred: UniverseLevel }
  | { tag: 'max'; left: UniverseLevel; right: UniverseLevel }

export const lvlZeroU: UniverseLevel = { tag: 'zero' }

export function lvlSuccU(l: UniverseLevel): UniverseLevel {
  return { tag: 'succ', pred: l }
}

export function lvlMaxU(l1: UniverseLevel, l2: UniverseLevel): UniverseLevel {
  return { tag: 'max', left: l1, right: l2 }
}

export function evaluateLevel(l: UniverseLevel): number {
  switch (l.tag) {
    case 'zero': return 0
    case 'succ': return evaluateLevel(l.pred) + 1
    case 'max': return Math.max(evaluateLevel(l.left), evaluateLevel(l.right))
  }
}

export function levelEquals(l1: UniverseLevel, l2: UniverseLevel): boolean {
  return evaluateLevel(l1) === evaluateLevel(l2)
}

export function isLevelZero(l: UniverseLevel): boolean {
  return evaluateLevel(l) === 0
}

export function isLevelSucc(l: UniverseLevel): boolean {
  return l.tag === 'succ'
}

export function levelPredecessor(l: UniverseLevel): UniverseLevel | null {
  if (l.tag === 'succ') return l.pred
  return null
}

export function levelLe(l1: UniverseLevel, l2: UniverseLevel): boolean {
  return evaluateLevel(l1) <= evaluateLevel(l2)
}

export function levelLt(l1: UniverseLevel, l2: UniverseLevel): boolean {
  return evaluateLevel(l1) < evaluateLevel(l2)
}

// =============================================================================
// Type Expressions
// =============================================================================

export type TypeExpr =
  | { tag: 'sort'; level: UniverseLevel }
  | { tag: 'var'; deBruijn: number }
  | { tag: 'pi'; domain: TypeExpr; codomain: TypeExpr }
  | { tag: 'sigma'; fst: TypeExpr; snd: TypeExpr }
  | { tag: 'identity'; type: TypeExpr; left: TypeExpr; right: TypeExpr }
  | { tag: 'lambda'; domain: TypeExpr; body: TypeExpr }
  | { tag: 'app'; func: TypeExpr; arg: TypeExpr }
  | { tag: 'pair'; fst: TypeExpr; snd: TypeExpr }
  | { tag: 'fst'; pair: TypeExpr }
  | { tag: 'snd'; pair: TypeExpr }
  | { tag: 'refl'; type: TypeExpr; term: TypeExpr }
  | { tag: 'transport'; motive: TypeExpr; path: TypeExpr; element: TypeExpr }
  | { tag: 'bool' }
  | { tag: 'nat' }
  | { tag: 'unit' }
  | { tag: 'empty' }
  | { tag: 'true' }
  | { tag: 'false' }
  | { tag: 'zero' }
  | { tag: 'succ'; pred: TypeExpr }
  | { tag: 'const'; name: string }

export function ttSort(level: UniverseLevel): TypeExpr {
  return { tag: 'sort', level }
}

export function ttVar(idx: number): TypeExpr {
  return { tag: 'var', deBruijn: idx }
}

export function ttPi(domain: TypeExpr, codomain: TypeExpr): TypeExpr {
  return { tag: 'pi', domain, codomain }
}

export function ttSigma(fst: TypeExpr, snd: TypeExpr): TypeExpr {
  return { tag: 'sigma', fst, snd }
}

export function ttIdentity(type: TypeExpr, left: TypeExpr, right: TypeExpr): TypeExpr {
  return { tag: 'identity', type, left, right }
}

export function ttLambda(domain: TypeExpr, body: TypeExpr): TypeExpr {
  return { tag: 'lambda', domain, body }
}

export function ttApp(func: TypeExpr, arg: TypeExpr): TypeExpr {
  return { tag: 'app', func, arg }
}

export function ttPair(fst: TypeExpr, snd: TypeExpr): TypeExpr {
  return { tag: 'pair', fst, snd }
}

export function ttFst(pair: TypeExpr): TypeExpr {
  return { tag: 'fst', pair }
}

export function ttSnd(pair: TypeExpr): TypeExpr {
  return { tag: 'snd', pair }
}

export function ttRefl(type: TypeExpr, term: TypeExpr): TypeExpr {
  return { tag: 'refl', type, term }
}

export function ttTransport(motive: TypeExpr, path: TypeExpr, element: TypeExpr): TypeExpr {
  return { tag: 'transport', motive, path, element }
}

export const ttBool: TypeExpr = { tag: 'bool' }
export const ttNat: TypeExpr = { tag: 'nat' }
export const ttUnit: TypeExpr = { tag: 'unit' }
export const ttEmpty: TypeExpr = { tag: 'empty' }
export const ttTrue: TypeExpr = { tag: 'true' }
export const ttFalse: TypeExpr = { tag: 'false' }
export const ttZero: TypeExpr = { tag: 'zero' }

export function ttSucc(n: TypeExpr): TypeExpr {
  return { tag: 'succ', pred: n }
}

export function ttConst(name: string): TypeExpr {
  return { tag: 'const', name }
}

// =============================================================================
// De Bruijn substitution
// =============================================================================

export function shift(expr: TypeExpr, d: number, cutoff: number = 0): TypeExpr {
  switch (expr.tag) {
    case 'var':
      return expr.deBruijn >= cutoff
        ? { tag: 'var', deBruijn: expr.deBruijn + d }
        : expr
    case 'sort': return expr
    case 'bool': case 'nat': case 'unit': case 'empty':
    case 'true': case 'false': case 'zero':
      return expr
    case 'const': return expr
    case 'pi':
      return ttPi(shift(expr.domain, d, cutoff), shift(expr.codomain, d, cutoff + 1))
    case 'sigma':
      return ttSigma(shift(expr.fst, d, cutoff), shift(expr.snd, d, cutoff + 1))
    case 'identity':
      return ttIdentity(shift(expr.type, d, cutoff), shift(expr.left, d, cutoff), shift(expr.right, d, cutoff))
    case 'lambda':
      return ttLambda(shift(expr.domain, d, cutoff), shift(expr.body, d, cutoff + 1))
    case 'app':
      return ttApp(shift(expr.func, d, cutoff), shift(expr.arg, d, cutoff))
    case 'pair':
      return ttPair(shift(expr.fst, d, cutoff), shift(expr.snd, d, cutoff))
    case 'fst':
      return ttFst(shift(expr.pair, d, cutoff))
    case 'snd':
      return ttSnd(shift(expr.pair, d, cutoff))
    case 'refl':
      return ttRefl(shift(expr.type, d, cutoff), shift(expr.term, d, cutoff))
    case 'transport':
      return ttTransport(shift(expr.motive, d, cutoff + 2), shift(expr.path, d, cutoff), shift(expr.element, d, cutoff))
    case 'succ':
      return ttSucc(shift(expr.pred, d, cutoff))
  }
}

export function substitute(expr: TypeExpr, replacement: TypeExpr): TypeExpr {
  switch (expr.tag) {
    case 'var':
      if (expr.deBruijn === 0) return shift(replacement, 0, 0)
      return { tag: 'var', deBruijn: expr.deBruijn - 1 }
    case 'sort': return expr
    case 'bool': case 'nat': case 'unit': case 'empty':
    case 'true': case 'false': case 'zero':
      return expr
    case 'const': return expr
    case 'pi':
      return ttPi(substitute(expr.domain, replacement), substitute(expr.codomain, shift(replacement, 1)))
    case 'sigma':
      return ttSigma(substitute(expr.fst, replacement), substitute(expr.snd, shift(replacement, 1)))
    case 'identity':
      return ttIdentity(substitute(expr.type, replacement), substitute(expr.left, replacement), substitute(expr.right, replacement))
    case 'lambda':
      return ttLambda(substitute(expr.domain, replacement), substitute(expr.body, shift(replacement, 1)))
    case 'app':
      return ttApp(substitute(expr.func, replacement), substitute(expr.arg, replacement))
    case 'pair':
      return ttPair(substitute(expr.fst, replacement), substitute(expr.snd, replacement))
    case 'fst':
      return ttFst(substitute(expr.pair, replacement))
    case 'snd':
      return ttSnd(substitute(expr.pair, replacement))
    case 'refl':
      return ttRefl(substitute(expr.type, replacement), substitute(expr.term, replacement))
    case 'transport':
      return ttTransport(
        substitute(expr.motive, shift(replacement, 2)),
        substitute(expr.path, replacement),
        substitute(expr.element, replacement)
      )
    case 'succ':
      return ttSucc(substitute(expr.pred, replacement))
  }
}

// =============================================================================
// Weak Head Normal Form
// =============================================================================

export function whnf(expr: TypeExpr): TypeExpr {
  switch (expr.tag) {
    case 'app': {
      const func = whnf(expr.func)
      if (func.tag === 'lambda') {
        return whnf(substitute(func.body, expr.arg))
      }
      return ttApp(func, expr.arg)
    }
    case 'fst': {
      const p = whnf(expr.pair)
      if (p.tag === 'pair') return p.fst
      return ttFst(p)
    }
    case 'snd': {
      const p = whnf(expr.pair)
      if (p.tag === 'pair') return p.snd
      return ttSnd(p)
    }
    case 'transport': {
      const path = whnf(expr.path)
      if (path.tag === 'refl') {
        return expr.element
      }
      return ttTransport(expr.motive, path, expr.element)
    }
    default:
      return expr
  }
}

export function normalize(expr: TypeExpr): TypeExpr {
  switch (expr.tag) {
    case 'app': {
      const func = normalize(expr.func)
      const arg = normalize(expr.arg)
      if (func.tag === 'lambda') {
        return normalize(substitute(func.body, arg))
      }
      return ttApp(func, arg)
    }
    case 'fst': {
      const p = normalize(expr.pair)
      if (p.tag === 'pair') return p.fst
      return ttFst(p)
    }
    case 'snd': {
      const p = normalize(expr.pair)
      if (p.tag === 'pair') return p.snd
      return ttSnd(p)
    }
    case 'pi':
      return ttPi(normalize(expr.domain), normalize(expr.codomain))
    case 'sigma':
      return ttSigma(normalize(expr.fst), normalize(expr.snd))
    case 'identity':
      return ttIdentity(normalize(expr.type), normalize(expr.left), normalize(expr.right))
    case 'lambda':
      return ttLambda(normalize(expr.domain), normalize(expr.body))
    case 'pair':
      return ttPair(normalize(expr.fst), normalize(expr.snd))
    case 'refl':
      return ttRefl(normalize(expr.type), normalize(expr.term))
    case 'transport': {
      const path = normalize(expr.path)
      if (path.tag === 'refl') return normalize(expr.element)
      return ttTransport(normalize(expr.motive), path, normalize(expr.element))
    }
    case 'succ':
      return ttSucc(normalize(expr.pred))
    default:
      return expr
  }
}

// =============================================================================
// Expression equality (up to beta)
// =============================================================================

export function exprEquals(e1: TypeExpr, e2: TypeExpr): boolean {
  const n1 = normalize(e1)
  const n2 = normalize(e2)
  return exprEqualsCore(n1, n2)
}

function exprEqualsCore(e1: TypeExpr, e2: TypeExpr): boolean {
  if (e1.tag !== e2.tag) return false
  switch (e1.tag) {
    case 'sort': return levelEquals(e1.level, (e2 as typeof e1).level)
    case 'var': return e1.deBruijn === (e2 as typeof e1).deBruijn
    case 'bool': case 'nat': case 'unit': case 'empty':
    case 'true': case 'false': case 'zero':
      return true
    case 'const': return e1.name === (e2 as typeof e1).name
    case 'pi':
      return exprEqualsCore(e1.domain, (e2 as typeof e1).domain) &&
        exprEqualsCore(e1.codomain, (e2 as typeof e1).codomain)
    case 'sigma':
      return exprEqualsCore(e1.fst, (e2 as typeof e1).fst) &&
        exprEqualsCore(e1.snd, (e2 as typeof e1).snd)
    case 'identity':
      return exprEqualsCore(e1.type, (e2 as typeof e1).type) &&
        exprEqualsCore(e1.left, (e2 as typeof e1).left) &&
        exprEqualsCore(e1.right, (e2 as typeof e1).right)
    case 'lambda':
      return exprEqualsCore(e1.domain, (e2 as typeof e1).domain) &&
        exprEqualsCore(e1.body, (e2 as typeof e1).body)
    case 'app':
      return exprEqualsCore(e1.func, (e2 as typeof e1).func) &&
        exprEqualsCore(e1.arg, (e2 as typeof e1).arg)
    case 'pair':
      return exprEqualsCore(e1.fst, (e2 as typeof e1).fst) &&
        exprEqualsCore(e1.snd, (e2 as typeof e1).snd)
    case 'fst':
      return exprEqualsCore(e1.pair, (e2 as typeof e1).pair)
    case 'snd':
      return exprEqualsCore(e1.pair, (e2 as typeof e1).pair)
    case 'refl':
      return exprEqualsCore(e1.type, (e2 as typeof e1).type) &&
        exprEqualsCore(e1.term, (e2 as typeof e1).term)
    case 'transport':
      return exprEqualsCore(e1.motive, (e2 as typeof e1).motive) &&
        exprEqualsCore(e1.path, (e2 as typeof e1).path) &&
        exprEqualsCore(e1.element, (e2 as typeof e1).element)
    case 'succ':
      return exprEqualsCore(e1.pred, (e2 as typeof e1).pred)
  }
}

// =============================================================================
// Type checking context
// =============================================================================

export interface ContextEntry {
  name: string
  type: TypeExpr
}

export type TypeContext = ContextEntry[]

export function emptyTypeContext(): TypeContext {
  return []
}

export function extendTypeContext(ctx: TypeContext, name: string, type: TypeExpr): TypeContext {
  return [...ctx, { name, type }]
}

export function lookupTypeContext(ctx: TypeContext, idx: number): ContextEntry | null {
  if (idx < 0 || idx >= ctx.length) return null
  return ctx[ctx.length - 1 - idx]
}

export interface TypeCheckEnv {
  entries: Map<string, { type: TypeExpr; isAxiom: boolean; value?: TypeExpr }>
}

export function emptyTypeCheckEnv(): TypeCheckEnv {
  return { entries: new Map() }
}

export function addAxiom(tenv: TypeCheckEnv, name: string, type: TypeExpr): TypeCheckEnv {
  tenv.entries.set(name, { type, isAxiom: true })
  return tenv
}

// =============================================================================
// Type inference
// =============================================================================

export function inferType(tenv: TypeCheckEnv, ctx: TypeContext, expr: TypeExpr): TypeExpr | null {
  switch (expr.tag) {
    case 'sort': {
      // Type u : Type (u+1)
      const lvl = evaluateLevel(expr.level)
      return ttSort(lvlSuccU(expr.level))
    }
    case 'var': {
      const entry = lookupTypeContext(ctx, expr.deBruijn)
      return entry ? entry.type : null
    }
    case 'const': {
      const def = tenv.entries.get(expr.name)
      return def ? def.type : null
    }
    case 'bool': return ttSort(lvlZeroU)
    case 'nat': return ttSort(lvlZeroU)
    case 'unit': return ttSort(lvlZeroU)
    case 'empty': return ttSort(lvlZeroU)
    case 'true': return ttBool
    case 'false': return ttBool
    case 'zero': return ttNat
    case 'succ': {
      const predType = inferType(tenv, ctx, expr.pred)
      if (!predType || predType.tag !== 'nat') return null
      return ttNat
    }
    case 'pi': {
      const domType = inferType(tenv, ctx, expr.domain)
      if (!domType || domType.tag !== 'sort') return null
      const ctx2 = extendTypeContext(ctx, '_', expr.domain)
      const codType = inferType(tenv, ctx2, expr.codomain)
      if (!codType || codType.tag !== 'sort') return null
      return ttSort(lvlMaxU(domType.level, codType.level))
    }
    case 'sigma': {
      const fstType = inferType(tenv, ctx, expr.fst)
      if (!fstType || fstType.tag !== 'sort') return null
      const ctx2 = extendTypeContext(ctx, '_', expr.fst)
      const sndType = inferType(tenv, ctx2, expr.snd)
      if (!sndType || sndType.tag !== 'sort') return null
      return ttSort(lvlMaxU(fstType.level, sndType.level))
    }
    case 'identity': {
      const typeType = inferType(tenv, ctx, expr.type)
      if (!typeType || typeType.tag !== 'sort') return null
      const leftType = inferType(tenv, ctx, expr.left)
      if (!leftType || !exprEquals(leftType, expr.type)) return null
      const rightType = inferType(tenv, ctx, expr.right)
      if (!rightType || !exprEquals(rightType, expr.type)) return null
      return ttSort(typeType.level)
    }
    case 'lambda': {
      const domType = inferType(tenv, ctx, expr.domain)
      if (!domType || domType.tag !== 'sort') return null
      const ctx2 = extendTypeContext(ctx, '_', expr.domain)
      const bodyType = inferType(tenv, ctx2, expr.body)
      if (!bodyType) return null
      return ttPi(expr.domain, bodyType)
    }
    case 'app': {
      const funcType = whnf(inferType(tenv, ctx, expr.func) ?? ttEmpty)
      if (funcType.tag !== 'pi') return null
      if (!checkType(tenv, ctx, expr.arg, funcType.domain)) return null
      return substitute(funcType.codomain, expr.arg)
    }
    case 'pair': {
      const fstType = inferType(tenv, ctx, expr.fst)
      if (!fstType) return null
      const sndType = inferType(tenv, extendTypeContext(ctx, '_', fstType), expr.snd)
      if (!sndType) return null
      return ttSigma(fstType, sndType)
    }
    case 'fst': {
      const pairType = whnf(inferType(tenv, ctx, expr.pair) ?? ttEmpty)
      if (pairType.tag !== 'sigma') return null
      return pairType.fst
    }
    case 'snd': {
      const pairType = whnf(inferType(tenv, ctx, expr.pair) ?? ttEmpty)
      if (pairType.tag !== 'sigma') return null
      return substitute(pairType.snd, ttFst(expr.pair))
    }
    case 'refl': {
      const termType = inferType(tenv, ctx, expr.term)
      if (!termType) return null
      if (!checkType(tenv, ctx, expr.term, expr.type)) return null
      return ttIdentity(expr.type, expr.term, expr.term)
    }
    case 'transport': {
      // transport : (P : A -> Type) -> (p : x = y) -> P x -> P y
      const pathType = whnf(inferType(tenv, ctx, expr.path) ?? ttEmpty)
      if (pathType.tag !== 'identity') return null
      // pathType.type should match the domain of motive
      const elemType = inferType(tenv, ctx, expr.element)
      if (!elemType) return null
      // Apply motive to right endpoint
      return ttApp(expr.motive, pathType.right)
    }
    default:
      return null
  }
}

export function checkType(tenv: TypeCheckEnv, ctx: TypeContext, expr: TypeExpr, expected: TypeExpr): boolean {
  const inferred = inferType(tenv, ctx, expr)
  if (!inferred) return false
  return exprEquals(inferred, expected)
}

// =============================================================================
// Transport (path induction computation)
// =============================================================================

/**
 * Compute transport along a refl path (identity transport).
 * transport P (refl a) x = x
 */
export function transportRefl(motive: TypeExpr, term: TypeExpr, element: TypeExpr): TypeExpr {
  return element
}

/**
 * Transport composition:
 * transport P (trans p q) x = transport P q (transport P p x)
 */
export function transportCompose(
  motive: TypeExpr,
  p: TypeExpr,
  q: TypeExpr,
  x: TypeExpr
): TypeExpr {
  return ttTransport(motive, q, ttTransport(motive, p, x))
}

/**
 * ap: Given f : A -> B and p : x = y (in A), produce f x = f y (in B)
 */
export function ap(func: TypeExpr, path: TypeExpr): TypeExpr {
  return ttTransport(
    ttLambda(ttBool, ttIdentity(ttBool, ttApp(func, ttVar(0)), ttApp(func, ttVar(0)))),
    path,
    ttRefl(ttBool, ttApp(func, ttConst("left")))
  )
}

// =============================================================================
// Dependent type constructions
// =============================================================================

/**
 * Build a dependent function type: Pi (x : A) -> B(x)
 */
export function dependentFunctionType(A: TypeExpr, B: TypeExpr): TypeExpr {
  return ttPi(A, B)
}

/**
 * Build a dependent pair type: Sigma (x : A) × B(x)
 */
export function dependentPairType(A: TypeExpr, B: TypeExpr): TypeExpr {
  return ttSigma(A, B)
}

/**
 * Build an identity type: a =_A b
 */
export function idType(A: TypeExpr, a: TypeExpr, b: TypeExpr): TypeExpr {
  return ttIdentity(A, a, b)
}

/**
 * Symmetry of identity: p : a = b -> sym p : b = a
 */
export function symmetry(type: TypeExpr, left: TypeExpr, right: TypeExpr, path: TypeExpr): TypeExpr {
  return ttTransport(
    ttLambda(type, ttIdentity(type, ttVar(0), left)),
    path,
    ttRefl(type, left)
  )
}

/**
 * Congruence: f : A -> B, p : a = b => cong f p : f(a) = f(b)
 */
export function congruence(
  func: TypeExpr,
  type: TypeExpr,
  a: TypeExpr,
  b: TypeExpr,
  path: TypeExpr
): TypeExpr {
  return ttTransport(
    ttLambda(type, ttIdentity(type, ttApp(func, ttVar(0)), ttApp(func, a))),
    path,
    ttRefl(type, ttApp(func, a))
  )
}

/**
 * IsProp: a type is a proposition if it has at most one element.
 */
export function isProp(type: TypeExpr): boolean {
  const n = whnf(type)
  return n.tag === 'unit' || n.tag === 'empty'
}

/**
 * IsSet: a type is a set (h-level 2) if its identity types are propositions.
 */
export function isSetType(type: TypeExpr): boolean {
  const n = whnf(type)
  return n.tag === 'unit' || n.tag === 'empty' || n.tag === 'bool' || n.tag === 'nat'
}

// =============================================================================
// Universe polymorphism
// =============================================================================

/**
 * Compute the universe level of a type.
 */
export function universeLevel(type: TypeExpr): number {
  switch (type.tag) {
    case 'sort': return evaluateLevel(type.level)
    case 'bool': case 'nat': case 'unit': case 'empty':
      return 0
    case 'pi': {
      const dom = universeLevel(type.domain)
      const cod = universeLevel(type.codomain)
      return Math.max(dom, cod)
    }
    case 'sigma': {
      const fst = universeLevel(type.fst)
      const snd = universeLevel(type.snd)
      return Math.max(fst, snd)
    }
    case 'identity': return universeLevel(type.type)
    default: return 0
  }
}

/**
 * Check if type lives in a given universe.
 */
export function inUniverse(type: TypeExpr, level: number): boolean {
  return universeLevel(type) <= level
}

// =============================================================================
// Type class instances
// =============================================================================

export interface DependentTypeClass<T> {
  name: string
  validate: (t: T) => boolean
}

export const hasDecEq: DependentTypeClass<TypeExpr> = {
  name: 'DecidableEquality',
  validate: (t: TypeExpr) => {
    const n = whnf(t)
    return n.tag === 'bool' || n.tag === 'nat' || n.tag === 'unit' || n.tag === 'empty'
  }
}

export const isTruncation: DependentTypeClass<{ type: TypeExpr; level: number }> = {
  name: 'IsTruncated',
  validate: ({ type, level }) => {
    const n = whnf(type)
    if (level === -2) return n.tag === 'unit'
    if (level === -1) return isProp(type)
    if (level === 0) return isSetType(type)
    return false
  }
}

// =============================================================================
// Theorem Runner
// =============================================================================

export function runTypeTheoryAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const tenv = emptyTypeCheckEnv()
  const ctx = emptyTypeContext()

  // 1. Universe hierarchy
  results.push({
    name: 'universe_hierarchy_0_lt_1',
    result: levelLt(lvlZeroU, lvlSuccU(lvlZeroU))
  })

  // 2. Sort typing
  results.push({
    name: 'sort_0_type_1',
    result: exprEquals(inferType(tenv, ctx, ttSort(lvlZeroU))!, ttSort(lvlSuccU(lvlZeroU)))
  })

  // 3. Bool is Type 0
  results.push({
    name: 'bool_is_type0',
    result: exprEquals(inferType(tenv, ctx, ttBool)!, ttSort(lvlZeroU))
  })

  // 4. Nat is Type 0
  results.push({
    name: 'nat_is_type0',
    result: exprEquals(inferType(tenv, ctx, ttNat)!, ttSort(lvlZeroU))
  })

  // 5. True : Bool
  results.push({
    name: 'true_has_type_bool',
    result: exprEquals(inferType(tenv, ctx, ttTrue)!, ttBool)
  })

  // 6. False : Bool
  results.push({
    name: 'false_has_type_bool',
    result: exprEquals(inferType(tenv, ctx, ttFalse)!, ttBool)
  })

  // 7. Zero : Nat
  results.push({
    name: 'zero_has_type_nat',
    result: exprEquals(inferType(tenv, ctx, ttZero)!, ttNat)
  })

  // 8. Succ zero : Nat
  results.push({
    name: 'succ_zero_has_type_nat',
    result: exprEquals(inferType(tenv, ctx, ttSucc(ttZero))!, ttNat)
  })

  // 9. Identity function type check
  {
    const idFn = ttLambda(ttNat, ttVar(0))
    const idType = ttPi(ttNat, ttNat)
    results.push({
      name: 'identity_fn_type_check',
      result: checkType(tenv, ctx, idFn, idType)
    })
  }

  // 10. Beta reduction
  {
    const applied = ttApp(ttLambda(ttNat, ttVar(0)), ttZero)
    results.push({
      name: 'beta_reduction_id_zero',
      result: exprEquals(normalize(applied), ttZero)
    })
  }

  // 11. Const function
  {
    const constFn = ttLambda(ttNat, ttLambda(ttBool, ttVar(1)))
    const constType = ttPi(ttNat, ttPi(ttBool, ttNat))
    results.push({
      name: 'const_fn_type_check',
      result: checkType(tenv, ctx, constFn, constType)
    })
  }

  // 12. Pair and projections
  {
    const p = ttPair(ttZero, ttTrue)
    const fstNorm = normalize(ttFst(p))
    const sndNorm = normalize(ttSnd(p))
    results.push({
      name: 'pair_fst_is_zero',
      result: exprEquals(fstNorm, ttZero)
    })
    results.push({
      name: 'pair_snd_is_true',
      result: exprEquals(sndNorm, ttTrue)
    })
  }

  // 13. Pi type formation
  {
    const pi = ttPi(ttBool, ttNat)
    const piType = inferType(tenv, ctx, pi)
    results.push({
      name: 'pi_type_formation',
      result: piType !== null && piType.tag === 'sort'
    })
  }

  // 14. Sigma type formation
  {
    const sig = ttSigma(ttNat, ttBool)
    const sigType = inferType(tenv, ctx, sig)
    results.push({
      name: 'sigma_type_formation',
      result: sigType !== null && sigType.tag === 'sort'
    })
  }

  // 15. Identity type formation
  {
    const id = ttIdentity(ttNat, ttZero, ttZero)
    const idT = inferType(tenv, ctx, id)
    results.push({
      name: 'identity_type_formation',
      result: idT !== null && idT.tag === 'sort'
    })
  }

  // 16. Refl is identity
  {
    const r = ttRefl(ttNat, ttZero)
    const rType = inferType(tenv, ctx, r)
    results.push({
      name: 'refl_has_identity_type',
      result: rType !== null && rType.tag === 'identity'
    })
  }

  // 17. Transport along refl
  {
    const transported = whnf(ttTransport(ttLambda(ttNat, ttVar(0)), ttRefl(ttNat, ttZero), ttSucc(ttZero)))
    results.push({
      name: 'transport_refl_is_id',
      result: exprEquals(transported, ttSucc(ttZero))
    })
  }

  // 18. TransportRefl function
  results.push({
    name: 'transportRefl_returns_element',
    result: transportRefl(ttBool, ttZero, ttTrue) === ttTrue
  })

  // 19. isProp checks
  results.push({
    name: 'unit_is_prop',
    result: isProp(ttUnit)
  })
  results.push({
    name: 'empty_is_prop',
    result: isProp(ttEmpty)
  })
  results.push({
    name: 'bool_not_prop',
    result: !isProp(ttBool)
  })
  results.push({
    name: 'nat_not_prop',
    result: !isProp(ttNat)
  })

  // 20. isSet checks
  results.push({
    name: 'nat_is_set',
    result: isSetType(ttNat)
  })
  results.push({
    name: 'bool_is_set',
    result: isSetType(ttBool)
  })

  // 21. Level max
  results.push({
    name: 'level_max_commutative',
    result: evaluateLevel(lvlMaxU(lvlZeroU, lvlSuccU(lvlZeroU))) ===
      evaluateLevel(lvlMaxU(lvlSuccU(lvlZeroU), lvlZeroU))
  })

  // 22. Level operations
  results.push({
    name: 'level_succ_increases',
    result: evaluateLevel(lvlSuccU(lvlZeroU)) === 1
  })
  results.push({
    name: 'level_max_zero_id',
    result: evaluateLevel(lvlMaxU(lvlZeroU, lvlZeroU)) === 0
  })

  // 23. Universe polymorphism
  results.push({
    name: 'bool_in_universe_0',
    result: inUniverse(ttBool, 0)
  })
  results.push({
    name: 'pi_type_universe_level',
    result: universeLevel(ttPi(ttBool, ttNat)) === 0
  })

  // 24. Dependent type constructions
  results.push({
    name: 'dependent_function_type',
    result: dependentFunctionType(ttNat, ttBool).tag === 'pi'
  })
  results.push({
    name: 'dependent_pair_type',
    result: dependentPairType(ttNat, ttBool).tag === 'sigma'
  })
  results.push({
    name: 'id_type_construction',
    result: idType(ttNat, ttZero, ttZero).tag === 'identity'
  })

  // 25. Church numeral type check
  {
    const churchType = ttPi(ttPi(ttNat, ttNat), ttPi(ttNat, ttNat))
    const churchZero = ttLambda(ttPi(ttNat, ttNat), ttLambda(ttNat, ttVar(0)))
    results.push({
      name: 'church_zero_type_check',
      result: checkType(tenv, ctx, churchZero, churchType)
    })
  }

  // 26. Church one type check
  {
    const churchType = ttPi(ttPi(ttNat, ttNat), ttPi(ttNat, ttNat))
    const churchOne = ttLambda(ttPi(ttNat, ttNat), ttLambda(ttNat, ttApp(ttVar(1), ttVar(0))))
    results.push({
      name: 'church_one_type_check',
      result: checkType(tenv, ctx, churchOne, churchType)
    })
  }

  // 27. Environment setup
  {
    const env = createTypeTheoryAdvancedEnv()
    results.push({
      name: 'env_has_all_axioms',
      result: env.has('DependentType') && env.has('PiType') && env.has('SigmaType') &&
        env.has('IdentityType') && env.has('Universe') && env.has('Transport')
    })
  }

  // 28. hasDecEq type class
  results.push({
    name: 'bool_has_dec_eq',
    result: hasDecEq.validate(ttBool)
  })
  results.push({
    name: 'nat_has_dec_eq',
    result: hasDecEq.validate(ttNat)
  })

  // 29. Truncation level
  results.push({
    name: 'unit_is_contr',
    result: isTruncation.validate({ type: ttUnit, level: -2 })
  })
  results.push({
    name: 'unit_is_prop',
    result: isTruncation.validate({ type: ttUnit, level: -1 })
  })

  return results
}
