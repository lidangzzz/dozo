/**
 * Type Theory: Dependent types, Pi types, Sigma types, Identity types,
 * universes, inductive types, and type checking.
 * Inspired by mathlib4's TypeTheory and homotopy type theory foundations.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createTypeTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Type', eSort(lvlSucc(lvlZero)))
  env.axiom('Universe', eSort(lvlSucc(lvlSucc(lvlZero))))
  env.axiom('PiType', eSort(lvlSucc(lvlZero)))
  env.axiom('SigmaType', eSort(lvlSucc(lvlZero)))
  env.axiom('IdentityType', eSort(lvlSucc(lvlZero)))
  env.axiom('InductiveType', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Type Representations
// ============================================================================

export type TypeTerm =
  | { kind: 'universe'; level: number }
  | { kind: 'pi'; domain: TypeTerm; codomain: TypeTerm }
  | { kind: 'sigma'; fst: TypeTerm; snd: TypeTerm }
  | { kind: 'identity'; type: TypeTerm; left: Term; right: Term }
  | { kind: 'function'; domain: TypeTerm; codomain: TypeTerm }
  | { kind: 'product'; fst: TypeTerm; snd: TypeTerm }
  | { kind: 'sum'; left: TypeTerm; right: TypeTerm }
  | { kind: 'bool' }
  | { kind: 'nat' }
  | { kind: 'unit' }
  | { kind: 'empty' }
  | { kind: 'list'; elem: TypeTerm }
  | { kind: 'vector'; elem: TypeTerm; length: number }
  | { kind: 'eq'; type: TypeTerm; left: Term; right: Term }

export type Term =
  | { kind: 'var'; name: string; type: TypeTerm }
  | { kind: 'lam'; param: string; paramType: TypeTerm; body: Term }
  | { kind: 'app'; func: Term; arg: Term }
  | { kind: 'pair'; fst: Term; snd: Term }
  | { kind: 'fst'; pair: Term }
  | { kind: 'snd'; pair: Term }
  | { kind: 'refl'; type: TypeTerm; term: Term }
  | { kind: 'J'; motive: Term; base: Term; path: Term }
  | { kind: 'bool'; value: boolean }
  | { kind: 'nat'; value: number }
  | { kind: 'unit' }
  | { kind: 'nil' }
  | { kind: 'cons'; head: Term; tail: Term }
  | { kind: 'zero' }
  | { kind: 'succ'; pred: Term }
  | { kind: 'natRec'; motive: Term; zeroCase: Term; succCase: Term; target: Term }
  | { kind: 'boolRec'; motive: Term; trueCase: Term; falseCase: Term; target: Term }

// Context for type checking
export type Context = Map<string, TypeTerm>

// ============================================================================
// Universe levels
// ============================================================================

export function universe(level: number): TypeTerm {
  return { kind: 'universe', level }
}

export function type0(): TypeTerm {
  return universe(0)
}

export function type1(): TypeTerm {
  return universe(1)
}

// ============================================================================
// Type constructors
// ============================================================================

export function piType(domain: TypeTerm, codomain: TypeTerm): TypeTerm {
  return { kind: 'pi', domain, codomain }
}

export function sigmaType(fst: TypeTerm, snd: TypeTerm): TypeTerm {
  return { kind: 'sigma', fst, snd }
}

export function identityType(type: TypeTerm, left: Term, right: Term): TypeTerm {
  return { kind: 'identity', type, left, right }
}

export function functionType(domain: TypeTerm, codomain: TypeTerm): TypeTerm {
  return { kind: 'function', domain, codomain }
}

export function productType(fst: TypeTerm, snd: TypeTerm): TypeTerm {
  return { kind: 'product', fst, snd }
}

export function sumType(left: TypeTerm, right: TypeTerm): TypeTerm {
  return { kind: 'sum', left, right }
}

export function boolType(): TypeTerm {
  return { kind: 'bool' }
}

export function natType(): TypeTerm {
  return { kind: 'nat' }
}

export function unitType(): TypeTerm {
  return { kind: 'unit' }
}

export function emptyType(): TypeTerm {
  return { kind: 'empty' }
}

export function listType(elem: TypeTerm): TypeTerm {
  return { kind: 'list', elem }
}

export function vectorType(elem: TypeTerm, length: number): TypeTerm {
  return { kind: 'vector', elem, length }
}

export function eqType(type: TypeTerm, left: Term, right: Term): TypeTerm {
  return { kind: 'eq', type, left, right }
}

// ============================================================================
// Term constructors
// ============================================================================

export function variable(name: string, type: TypeTerm): Term {
  return { kind: 'var', name, type }
}

export function lambda(param: string, paramType: TypeTerm, body: Term): Term {
  return { kind: 'lam', param, paramType, body }
}

export function application(func: Term, arg: Term): Term {
  return { kind: 'app', func, arg }
}

export function pair(fst: Term, snd: Term): Term {
  return { kind: 'pair', fst, snd }
}

export function first(pair: Term): Term {
  return { kind: 'fst', pair }
}

export function second(pair: Term): Term {
  return { kind: 'snd', pair }
}

export function refl(type: TypeTerm, term: Term): Term {
  return { kind: 'refl', type, term }
}

export function J(motive: Term, base: Term, path: Term): Term {
  return { kind: 'J', motive, base, path }
}

export function boolValue(value: boolean): Term {
  return { kind: 'bool', value }
}

export function natValue(value: number): Term {
  return { kind: 'nat', value }
}

export const unitTerm: Term = { kind: 'unit' }

export const trueTerm: Term = { kind: 'bool', value: true }
export const falseTerm: Term = { kind: 'bool', value: false }
export const zeroTerm: Term = { kind: 'zero' }
export const succTerm = (n: Term): Term => ({ kind: 'succ', pred: n })

// ============================================================================
// Type checking
// ============================================================================

export function typeEquals(t1: TypeTerm, t2: TypeTerm): boolean {
  if (t1.kind !== t2.kind) return false

  switch (t1.kind) {
    case 'universe':
      return t1.level === (t2 as typeof t1).level
    case 'pi':
    case 'function':
    case 'product':
    case 'sigma':
    case 'sum':
      return typeEquals(
        t1.kind === 'pi' ? t1.domain : (t1 as any).domain,
        (t2 as any).domain
      ) && typeEquals(
        t1.kind === 'pi' ? t1.codomain : (t1 as any).codomain,
        (t2 as any).codomain
      )
    case 'bool':
    case 'nat':
    case 'unit':
    case 'empty':
      return true
    case 'list':
      return typeEquals(t1.elem, (t2 as typeof t1).elem)
    case 'vector':
      return typeEquals(t1.elem, (t2 as typeof t1).elem) &&
        t1.length === (t2 as typeof t1).length
    case 'identity':
    case 'eq':
      return typeEquals(t1.type, (t2 as typeof t1).type)
    default:
      return false
  }
}

export function inferType(ctx: Context, term: Term): TypeTerm | null {
  switch (term.kind) {
    case 'var':
      return ctx.get(term.name) ?? null

    case 'bool':
      return boolType()

    case 'nat':
      return natType()

    case 'unit':
      return unitType()

    case 'zero':
      return natType()

    case 'succ':
      const predType = inferType(ctx, term.pred)
      if (!predType || predType.kind !== 'nat') return null
      return natType()

    case 'lam': {
      const newCtx = new Map(ctx)
      newCtx.set(term.param, term.paramType)
      const bodyType = inferType(newCtx, term.body)
      if (!bodyType) return null
      return piType(term.paramType, bodyType)
    }

    case 'app': {
      const funcType = inferType(ctx, term.func)
      if (!funcType) return null
      if (funcType.kind === 'pi') {
        if (!checkType(ctx, term.arg, funcType.domain)) return null
        return funcType.codomain
      }
      if (funcType.kind === 'function') {
        if (!checkType(ctx, term.arg, funcType.domain)) return null
        return funcType.codomain
      }
      return null
    }

    case 'pair': {
      const fstType = inferType(ctx, term.fst)
      if (!fstType) return null
      const sndType = inferType(ctx, term.snd)
      if (!sndType) return null
      return sigmaType(fstType, sndType)
    }

    case 'fst': {
      const pairType = inferType(ctx, term.pair)
      if (!pairType || pairType.kind !== 'sigma') return null
      return pairType.fst
    }

    case 'snd': {
      const pairType = inferType(ctx, term.pair)
      if (!pairType || pairType.kind !== 'sigma') return null
      return pairType.snd
    }

    case 'refl': {
      return identityType(term.type, term.term, term.term)
    }

    default:
      return null
  }
}

export function checkType(ctx: Context, term: Term, expectedType: TypeTerm): boolean {
  const inferred = inferType(ctx, term)
  if (!inferred) return false
  return typeEquals(inferred, expectedType)
}

// ============================================================================
// Normalization (beta reduction)
// ============================================================================

export function substitute(term: Term, varName: string, replacement: Term): Term {
  switch (term.kind) {
    case 'var':
      return term.name === varName ? replacement : term

    case 'lam':
      if (term.param === varName) return term
      return lambda(
        term.param,
        term.paramType,
        substitute(term.body, varName, replacement)
      )

    case 'app':
      return application(
        substitute(term.func, varName, replacement),
        substitute(term.arg, varName, replacement)
      )

    case 'pair':
      return pair(
        substitute(term.fst, varName, replacement),
        substitute(term.snd, varName, replacement)
      )

    case 'fst':
      return first(substitute(term.pair, varName, replacement))

    case 'snd':
      return second(substitute(term.pair, varName, replacement))

    case 'succ':
      return succTerm(substitute(term.pred, varName, replacement))

    default:
      return term
  }
}

export function normalize(term: Term): Term {
  switch (term.kind) {
    case 'app': {
      const func = normalize(term.func)
      const arg = normalize(term.arg)
      if (func.kind === 'lam') {
        return normalize(substitute(func.body, func.param, arg))
      }
      return application(func, arg)
    }

    case 'fst': {
      const pair = normalize(term.pair)
      if (pair.kind === 'pair') return pair.fst
      return first(pair)
    }

    case 'snd': {
      const pair = normalize(term.pair)
      if (pair.kind === 'pair') return pair.snd
      return second(pair)
    }

    case 'lam':
      return lambda(term.param, term.paramType, normalize(term.body))

    case 'pair':
      return pair(normalize(term.fst), normalize(term.snd))

    case 'succ':
      return succTerm(normalize(term.pred))

    default:
      return term
  }
}

// ============================================================================
// Church encoding
// ============================================================================

export function churchNat(n: number): Term {
  // Church numerals: lambda f. lambda x. f^n(x)
  const s = lambda('g', natType(), variable('g', natType())) // placeholder
  const z = variable('zero', natType())

  let body = z
  for (let i = 0; i < n; i++) {
    body = application(variable('f', piType(natType(), natType())), body)
  }

  return lambda('f', piType(natType(), natType()), lambda('x', natType(), body))
}

export function churchBool(b: boolean): Term {
  // Church booleans: true = lambda t. lambda f. t, false = lambda t. lambda f. f
  if (b) {
    return lambda('t', type0(), lambda('f', type0(), variable('t', type0())))
  } else {
    return lambda('t', type0(), lambda('f', type0(), variable('f', type0())))
  }
}

// ============================================================================
// Dependent pair operations
// ============================================================================

export function dpair(fst: Term, snd: Term, fstType: TypeTerm, sndType: TypeTerm): Term {
  return { kind: 'pair', fst, snd }
}

// ============================================================================
// Identity type operations (Path induction)
// ============================================================================

export function pathInduction(
  motive: Term,  // (x y : A) -> (p : x = y) -> Type
  base: Term,    // (x : A) -> motive x x (refl x)
  path: Term     // x = y
): Term {
  return J(motive, base, path)
}

export function symmetry(type: TypeTerm, left: Term, right: Term, path: Term): Term {
  // Given p : x = y, produce sym(p) : y = x
  // Using J with motive (y : A) (q : x = y) => y = x
  return J(
    lambda('_', type, lambda('_', identityType(type, right, right), identityType(type, right, left))),
    refl(type, left),
    path
  )
}

// ============================================================================
// Propositions as types
// ============================================================================

export function isProp(type: TypeTerm): boolean {
  // A type is a proposition if any two elements are equal
  // In type theory: isProp A = (x y : A) -> x = y
  switch (type.kind) {
    case 'empty':
    case 'unit':
      return true
    case 'product':
    case 'sum':
    case 'bool':
      return false
    default:
      return false
  }
}

export function isSet(type: TypeTerm): boolean {
  // A type is a set if its identity types are propositions
  // isSet A = (x y : A) -> isProp (x = y)
  switch (type.kind) {
    case 'empty':
    case 'unit':
    case 'bool':
    case 'nat':
      return true
    default:
      return false
  }
}

// ============================================================================
// W-types (well-founded trees)
// ============================================================================

export interface WType {
  A: TypeTerm  // type of constructors
  B: (a: Term) => TypeTerm  // arity of each constructor
}

export function wType(A: TypeTerm, B: (a: Term) => TypeTerm): WType {
  return { A, B }
}

// ============================================================================
// Induction principles
// ============================================================================

export function natInduction(
  P: TypeTerm,
  baseCase: Term,
  stepCase: Term,
  n: Term
): Term {
  return { kind: 'natRec', motive: P, zeroCase: baseCase, succCase: stepCase, target: n }
}

export function boolInduction(
  P: TypeTerm,
  trueCase: Term,
  falseCase: Term,
  b: Term
): Term {
  return { kind: 'boolRec', motive: P, trueCase, falseCase, target: b }
}

// ============================================================================
// Universe cumulativity check
// ============================================================================

export function isSmallerOrEqual(level1: number, level2: number): boolean {
  return level1 <= level2
}

export function universeOf(type: TypeTerm): number {
  switch (type.kind) {
    case 'universe':
      return type.level + 1
    case 'bool':
    case 'nat':
    case 'unit':
    case 'empty':
      return 0
    case 'pi':
    case 'sigma':
    case 'function':
    case 'product':
    case 'sum':
    case 'list':
    case 'vector':
      const domLevel = universeOf((type as any).domain ?? (type as any).fst ?? (type as any).left ?? (type as any).elem)
      const codLevel = universeOf((type as any).codomain ?? (type as any).snd ?? (type as any).right ?? type0())
      return Math.max(domLevel, codLevel)
    default:
      return 0
  }
}

// ============================================================================
// Conversion check (definitional equality)
// ============================================================================

export function definitionalEqual(t1: Term, t2: Term): boolean {
  const n1 = normalize(t1)
  const n2 = normalize(t2)
  return termEquals(n1, n2)
}

export function termEquals(t1: Term, t2: Term): boolean {
  if (t1.kind !== t2.kind) return false

  switch (t1.kind) {
    case 'var':
      return t1.name === (t2 as typeof t1).name
    case 'bool':
      return t1.value === (t2 as typeof t1).value
    case 'nat':
      return t1.value === (t2 as typeof t1).value
    case 'unit':
      return true
    case 'zero':
      return t2.kind === 'zero'
    case 'succ':
      return termEquals(t1.pred, (t2 as typeof t1).pred)
    case 'lam':
      return t1.param === (t2 as typeof t1).param &&
        typeEquals(t1.paramType, (t2 as typeof t1).paramType) &&
        termEquals(t1.body, (t2 as typeof t1).body)
    case 'app':
      return termEquals(t1.func, (t2 as typeof t1).func) &&
        termEquals(t1.arg, (t2 as typeof t1).arg)
    case 'pair':
      return termEquals(t1.fst, (t2 as typeof t1).fst) &&
        termEquals(t1.snd, (t2 as typeof t1).snd)
    case 'refl':
      return typeEquals(t1.type, (t2 as typeof t1).type) &&
        termEquals(t1.term, (t2 as typeof t1).term)
    default:
      return false
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runTypeTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Empty context
  const emptyCtx = new Map<string, TypeTerm>()

  // -- Universe hierarchy --
  results.push({
    name: 'universe_hierarchy',
    result: isSmallerOrEqual(0, 1) && isSmallerOrEqual(1, 2)
  })

  // -- Type formation --
  results.push({
    name: 'type0_universe',
    result: universeOf(type0()) === 1
  })

  results.push({
    name: 'bool_is_type0',
    result: universeOf(boolType()) === 0
  })

  results.push({
    name: 'nat_is_type0',
    result: universeOf(natType()) === 0
  })

  // -- Type checking --
  results.push({
    name: 'infer_bool_true',
    result: typeEquals(inferType(emptyCtx, trueTerm)!, boolType())
  })

  results.push({
    name: 'infer_nat_zero',
    result: typeEquals(inferType(emptyCtx, zeroTerm)!, natType())
  })

  results.push({
    name: 'infer_nat_succ',
    result: typeEquals(inferType(emptyCtx, succTerm(zeroTerm))!, natType())
  })

  // -- Lambda type inference --
  const idNat = lambda('x', natType(), variable('x', natType()))
  results.push({
    name: 'infer_identity_fn',
    result: inferType(emptyCtx, idNat) !== null
  })

  // -- Application --
  const appId = application(idNat, zeroTerm)
  results.push({
    name: 'infer_app_id_zero',
    result: typeEquals(inferType(emptyCtx, appId)!, natType())
  })

  // -- Normalization --
  const normApp = normalize(appId)
  results.push({
    name: 'normalize_id_zero',
    result: termEquals(normApp, zeroTerm)
  })

  // -- Beta reduction --
  const beta = application(lambda('x', natType(), variable('x', natType())), zeroTerm)
  results.push({
    name: 'beta_reduction',
    result: termEquals(normalize(beta), zeroTerm)
  })

  // -- Pair projections --
  const p = pair(zeroTerm, succTerm(zeroTerm))
  results.push({
    name: 'pair_fst',
    result: termEquals(normalize(first(p)), zeroTerm)
  })

  results.push({
    name: 'pair_snd',
    result: definitionalEqual(second(p), succTerm(zeroTerm))
  })

  // -- Identity type --
  const reflZero = refl(natType(), zeroTerm)
  results.push({
    name: 'refl_type',
    result: inferType(emptyCtx, reflZero) !== null
  })

  // -- Propositions as types --
  results.push({
    name: 'bool_is_not_prop',
    result: !isProp(boolType())
  })

  results.push({
    name: 'unit_is_prop',
    result: isProp(unitType())
  })

  results.push({
    name: 'empty_is_prop',
    result: isProp(emptyType())
  })

  // -- Sets (h-level 2) --
  results.push({
    name: 'nat_is_set',
    result: isSet(natType())
  })

  results.push({
    name: 'bool_is_set',
    result: isSet(boolType())
  })

  // -- Type equality --
  results.push({
    name: 'type_equality_refl',
    result: typeEquals(boolType(), boolType())
  })

  results.push({
    name: 'type_equality_nat_bool',
    result: !typeEquals(natType(), boolType())
  })

  // -- Function type --
  const fn = functionType(natType(), boolType())
  results.push({
    name: 'function_type_universe',
    result: universeOf(fn) === 0
  })

  // -- Pi type --
  const pi = piType(natType(), boolType())
  results.push({
    name: 'pi_type_formation',
    result: pi.kind === 'pi' && typeEquals(pi.domain, natType()) && typeEquals(pi.codomain, boolType())
  })

  // -- Sigma type --
  const sig = sigmaType(natType(), boolType())
  results.push({
    name: 'sigma_type_formation',
    result: sig.kind === 'sigma' && typeEquals(sig.fst, natType()) && typeEquals(sig.snd, boolType())
  })

  // -- Church encoding beta reduction --
  const church2 = churchNat(2)
  results.push({
    name: 'church_nat_formation',
    result: church2.kind === 'lam'
  })

  return results
}
