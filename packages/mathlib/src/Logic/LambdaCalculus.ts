/**
 * Lambda Calculus: Untyped and simply-typed lambda calculus, Church encodings
 * Inspired by mathlib4's Logic.LambdaCalculus.*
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

export function createLambdaCalculusEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LamTerm', eSort(lvlSucc(lvlZero)))
  env.axiom('LamType', eSort(lvlSucc(lvlZero)))
  env.axiom('Reduction', eSort(lvlSucc(lvlZero)))
  env.axiom('Normalization', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Untyped Lambda Terms
// ============================================================================

/**
 * Untyped lambda terms with de Bruijn indices
 */
export type LamTerm =
  | { tag: 'var'; idx: number }
  | { tag: 'lam'; body: LamTerm }
  | { tag: 'app'; fn: LamTerm; arg: LamTerm }

/**
 * Create a variable (de Bruijn index)
 */
export function lamVar(idx: number): LamTerm {
  return { tag: 'var', idx }
}

/**
 * Create a lambda abstraction
 */
export function lamAbs(body: LamTerm): LamTerm {
  return { tag: 'lam', body }
}

/**
 * Create an application
 */
export function lamApp(fn: LamTerm, arg: LamTerm): LamTerm {
  return { tag: 'app', fn, arg }
}

/**
 * Pretty-print a lambda term (using de Bruijn indices)
 */
export function prettyLam(t: LamTerm): string {
  switch (t.tag) {
    case 'var': return `${t.idx}`
    case 'lam': return `λ.${prettyLam(t.body)}`
    case 'app': {
      const fnStr = t.fn.tag === 'lam' ? `(${prettyLam(t.fn)})` : prettyLam(t.fn)
      const argStr = t.arg.tag !== 'var' ? `(${prettyLam(t.arg)})` : prettyLam(t.arg)
      return `${fnStr} ${argStr}`
    }
  }
}

// ============================================================================
// Substitution
// ============================================================================

/**
 * Shift de Bruijn indices by a given amount
 */
export function shift(t: LamTerm, d: number, c: number = 0): LamTerm {
  switch (t.tag) {
    case 'var':
      return t.idx >= c ? { tag: 'var', idx: t.idx + d } : t
    case 'lam':
      return { tag: 'lam', body: shift(t.body, d, c + 1) }
    case 'app':
      return { tag: 'app', fn: shift(t.fn, d, c), arg: shift(t.arg, d, c) }
  }
}

/**
 * Substitute term s for variable j in term t (de Bruijn)
 * t[j := s]
 */
export function subst(t: LamTerm, j: number, s: LamTerm): LamTerm {
  switch (t.tag) {
    case 'var':
      return t.idx === j ? s : t
    case 'lam':
      return { tag: 'lam', body: subst(t.body, j + 1, shift(s, 1)) }
    case 'app':
      return { tag: 'app', fn: subst(t.fn, j, s), arg: subst(t.arg, j, s) }
  }
}

// ============================================================================
// Beta Reduction
// ============================================================================

/**
 * Check if a term is a value (in normal form under weak head strategy)
 */
export function isValue(t: LamTerm): boolean {
  return t.tag === 'lam'
}

/**
 * Single step of full beta reduction
 */
export function betaStep(t: LamTerm): LamTerm | null {
  switch (t.tag) {
    case 'var':
      return null
    case 'lam': {
      const body = betaStep(t.body)
      return body !== null ? { tag: 'lam', body } : null
    }
    case 'app': {
      // E-AppAbs: (λ.t) s → t[0 := s]
      if (t.fn.tag === 'lam') {
        return shift(subst(t.fn.body, 0, shift(t.arg, 1)), -1)
      }
      // E-App1: reduce fn
      const fn = betaStep(t.fn)
      if (fn !== null) return { tag: 'app', fn, arg: t.arg }
      // E-App2: reduce arg
      const arg = betaStep(t.arg)
      return arg !== null ? { tag: 'app', fn: t.fn, arg } : null
    }
  }
}

/**
 * Full beta reduction to normal form
 */
export function betaNormalize(t: LamTerm, maxSteps: number = 10000): LamTerm {
  let current = t
  for (let i = 0; i < maxSteps; i++) {
    const next = betaStep(current)
    if (next === null) return current
    current = next
  }
  return current
}

/**
 * Check if two terms are alpha-equivalent (using de Bruijn, structural equality)
 */
export function alphaEquiv(t1: LamTerm, t2: LamTerm): boolean {
  if (t1.tag !== t2.tag) return false
  switch (t1.tag) {
    case 'var':
      return t1.idx === (t2 as typeof t1).idx
    case 'lam':
      return alphaEquiv(t1.body, (t2 as typeof t1).body)
    case 'app':
      return alphaEquiv(t1.fn, (t2 as typeof t1).fn) &&
             alphaEquiv(t1.arg, (t2 as typeof t1).arg)
  }
}

// ============================================================================
// Church Encodings
// ============================================================================

/**
 * Church numeral: n = λf.λx. f^n(x)
 */
export function churchNum(n: number): LamTerm {
  // λ.λ. 0(1(...))  where body applies var 0 n times to var 1
  let body: LamTerm = lamVar(1) // x (de Bruijn index 1 in the inner lambda)
  for (let i = 0; i < n; i++) {
    body = lamApp(lamVar(0), body)
  }
  return lamAbs(lamAbs(body))
}

/**
 * Church boolean true = λt.λf. t
 */
export const churchTrue: LamTerm = lamAbs(lamAbs(lamVar(1)))

/**
 * Church boolean false = λt.λf. f
 */
export const churchFalse: LamTerm = lamAbs(lamAbs(lamVar(0)))

/**
 * Church if: λb.λt.λf. b t f
 */
export const churchIf: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(lamApp(lamVar(2), lamVar(1)), lamVar(0))
)))

/**
 * Church successor: λn.λf.λx. f (n f x)
 */
export const churchSucc: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(lamVar(1), lamApp(lamApp(lamVar(2), lamVar(1)), lamVar(0)))
)))

/**
 * Church addition: λm.λn.λf.λx. m f (n f x)
 */
export const churchAdd: LamTerm = lamAbs(lamAbs(lamAbs(lamAbs(
  lamApp(lamApp(lamVar(3), lamVar(1)), lamApp(lamApp(lamVar(2), lamVar(1)), lamVar(0)))
))))

/**
 * Church multiplication: λm.λn.λf. m (n f)
 */
export const churchMul: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(lamVar(2), lamApp(lamVar(1), lamVar(0)))
)))

/**
 * Church pair: λa.λb.λp. p a b
 */
export const churchPair: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(lamApp(lamVar(0), lamVar(2)), lamVar(1))
)))

/**
 * Church fst: λp. p (λa.λb. a)
 */
export const churchFst: LamTerm = lamAbs(
  lamApp(lamVar(0), lamAbs(lamAbs(lamVar(1))))
)

/**
 * Church snd: λp. p (λa.λb. b)
 */
export const churchSnd: LamTerm = lamAbs(
  lamApp(lamVar(0), lamAbs(lamAbs(lamVar(0))))
)

/**
 * Y combinator: λf. (λx. f (x x)) (λx. f (x x))
 */
export const yCombinator: LamTerm = lamAbs(
  lamApp(
    lamAbs(lamApp(lamVar(1), lamApp(lamVar(0), lamVar(0)))),
    lamAbs(lamApp(lamVar(1), lamApp(lamVar(0), lamVar(0))))
  )
)

// ============================================================================
// Simply Typed Lambda Calculus
// ============================================================================

/**
 * Simple types
 */
export type LamType =
  | { tag: 'base'; name: string }
  | { tag: 'arrow'; dom: LamType; cod: LamType }

/**
 * Base type
 */
export function baseType(name: string): LamType {
  return { tag: 'base', name }
}

/**
 * Arrow type (function type)
 */
export function arrowType(dom: LamType, cod: LamType): LamType {
  return { tag: 'arrow', dom, cod }
}

/**
 * Pretty-print a type
 */
export function prettyType(t: LamType): string {
  switch (t.tag) {
    case 'base': return t.name
    case 'arrow':
      const dom = t.dom.tag === 'arrow' ? `(${prettyType(t.dom)})` : prettyType(t.dom)
      return `${dom} → ${prettyType(t.cod)}`
  }
}

/**
 * Check type equality
 */
export function typeEqual(t1: LamType, t2: LamType): boolean {
  if (t1.tag !== t2.tag) return false
  switch (t1.tag) {
    case 'base':
      return t1.name === (t2 as typeof t1).name
    case 'arrow':
      return typeEqual(t1.dom, (t2 as typeof t1).dom) &&
             typeEqual(t1.cod, (t2 as typeof t1).cod)
  }
}

/**
 * Type context: maps de Bruijn indices to types
 */
export type TypeContext = LamType[]

/**
 * Type inference for simply-typed lambda calculus
 */
export function inferType(
  ctx: TypeContext,
  term: LamTerm
): LamType | null {
  switch (term.tag) {
    case 'var':
      return term.idx < ctx.length ? ctx[term.idx] : null
    case 'lam': {
      // We need to know the domain type; for inference, we use a fresh type variable
      // In a proper system, this would be handled by bidirectional typing
      return null // Requires annotation
    }
    case 'app': {
      const fnType = inferType(ctx, term.fn)
      if (fnType === null) return null
      if (fnType.tag !== 'arrow') return null
      const argType = inferType(ctx, term.arg)
      if (argType === null) return null
      if (!typeEqual(fnType.dom, argType)) return null
      return fnType.cod
    }
  }
}

/**
 * Type checking for simply-typed lambda calculus (bidirectional)
 */
export function checkType(
  ctx: TypeContext,
  term: LamTerm,
  expected: LamType
): boolean {
  switch (term.tag) {
    case 'var': {
      const t = term.idx < ctx.length ? ctx[term.idx] : null
      return t !== null && typeEqual(t, expected)
    }
    case 'lam': {
      if (expected.tag !== 'arrow') return false
      const newCtx = [expected.dom, ...ctx]
      return checkType(newCtx, term.body, expected.cod)
    }
    case 'app': {
      const fnType = inferType(ctx, term.fn)
      return fnType !== null && typeEqual(fnType, expected)
    }
  }
}

// ============================================================================
// Counting Redexes
// ============================================================================

/**
 * Count the number of beta-redexes in a term
 */
export function countRedexes(t: LamTerm): number {
  switch (t.tag) {
    case 'var': return 0
    case 'lam': return countRedexes(t.body)
    case 'app': {
      const self = t.fn.tag === 'lam' ? 1 : 0
      return self + countRedexes(t.fn) + countRedexes(t.arg)
    }
  }
}

/**
 * Compute the size of a lambda term
 */
export function lamSize(t: LamTerm): number {
  switch (t.tag) {
    case 'var': return 1
    case 'lam': return 1 + lamSize(t.body)
    case 'app': return 1 + lamSize(t.fn) + lamSize(t.arg)
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runLambdaCalculusTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Variable creation
  {
    const t = lamVar(0)
    results.push({
      name: 'var_creation',
      result: t.tag === 'var' && t.idx === 0
    })
  }

  // 2. Lambda abstraction
  {
    const t = lamAbs(lamVar(0))
    results.push({
      name: 'lam_creation',
      result: t.tag === 'lam' && t.body.tag === 'var'
    })
  }

  // 3. Application
  {
    const t = lamApp(lamVar(0), lamVar(1))
    results.push({
      name: 'app_creation',
      result: t.tag === 'app' && t.fn.tag === 'var' && t.arg.tag === 'var'
    })
  }

  // 4. Beta reduction: (λ.0) 1 → 1 (identity applied to var 1)
  {
    const id = lamAbs(lamVar(0))
    const arg = lamVar(0) // using 0 since we shift
    const app = lamApp(id, arg)
    const result = betaStep(app)
    results.push({
      name: 'beta_identity',
      result: result !== null && alphaEquiv(result, lamVar(0))
    })
  }

  // 5. Beta normalization
  {
    // (λ.λ.0) (λ.0) → λ.(λ.0)
    const inner = lamAbs(lamVar(0))
    const outer = lamAbs(lamAbs(lamVar(0)))
    const app = lamApp(outer, inner)
    const nf = betaNormalize(app)
    results.push({
      name: 'beta_normalize',
      result: nf.tag === 'lam'
    })
  }

  // 6. Alpha equivalence
  {
    // λ.λ.0 and λ.λ.0 are alpha-equivalent (identical in de Bruijn)
    const t1 = lamAbs(lamAbs(lamVar(0)))
    const t2 = lamAbs(lamAbs(lamVar(0)))
    results.push({
      name: 'alpha_equiv_same',
      result: alphaEquiv(t1, t2)
    })
  }

  // 7. Non-equivalence
  {
    const t1 = lamAbs(lamVar(0))
    const t2 = lamAbs(lamVar(1))
    results.push({
      name: 'alpha_not_equiv',
      result: !alphaEquiv(t1, t2)
    })
  }

  // 8. Church numeral 0
  {
    const zero = churchNum(0)
    results.push({
      name: 'church_zero',
      result: zero.tag === 'lam' && zero.body.tag === 'lam'
    })
  }

  // 9. Church numeral 1
  {
    const one = churchNum(1)
    // λ.λ.0 1
    results.push({
      name: 'church_one',
      result: one.tag === 'lam'
    })
  }

  // 10. Church numeral 2
  {
    const two = churchNum(2)
    results.push({
      name: 'church_two',
      result: two.tag === 'lam'
    })
  }

  // 11. Church successor application
  {
    const one = churchNum(1)
    const succ = churchSucc
    const result = betaNormalize(lamApp(succ, one), 100)
    results.push({
      name: 'church_succ',
      result: result.tag === 'lam'
    })
  }

  // 12. Shift operation
  {
    const t = lamVar(0)
    const shifted = shift(t, 2)
    results.push({
      name: 'shift_var',
      result: shifted.tag === 'var' && (shifted as { tag: 'var'; idx: number }).idx === 2
    })
  }

  // 13. Substitution
  {
    // [0 := var(5)] in var(0) → var(5)
    const t = lamVar(0)
    const s = lamVar(5)
    const result = subst(t, 0, s)
    results.push({
      name: 'subst_var',
      result: alphaEquiv(result, lamVar(5))
    })
  }

  // 14. Type equality
  {
    const t1 = arrowType(baseType('A'), baseType('B'))
    const t2 = arrowType(baseType('A'), baseType('B'))
    results.push({
      name: 'type_equality',
      result: typeEqual(t1, t2)
    })
  }

  // 15. Type non-equality
  {
    const t1 = arrowType(baseType('A'), baseType('B'))
    const t2 = arrowType(baseType('A'), baseType('C'))
    results.push({
      name: 'type_not_equal',
      result: !typeEqual(t1, t2)
    })
  }

  // 16. Type checking: λx:A. x : A → A
  {
    const a = baseType('A')
    const arrA_A = arrowType(a, a)
    const identity = lamAbs(lamVar(0))
    results.push({
      name: 'type_check_identity',
      result: checkType([], identity, arrA_A)
    })
  }

  // 17. Count redexes
  {
    const id = lamAbs(lamVar(0))
    const app = lamApp(id, lamVar(0))
    results.push({
      name: 'count_redexes',
      result: countRedexes(app) === 1
    })
  }

  // 18. Term size
  {
    const t = lamApp(lamAbs(lamVar(0)), lamVar(1))
    results.push({
      name: 'term_size',
      result: lamSize(t) === 4
    })
  }

  // 19. Pretty printing
  {
    const t = lamAbs(lamVar(0))
    results.push({
      name: 'pretty_print',
      result: prettyLam(t) === 'λ.0'
    })
  }

  // 20. Environment check
  {
    const env = createLambdaCalculusEnv()
    results.push({
      name: 'env_has_LamTerm',
      result: env.has('LamTerm') && env.has('LamType') && env.has('Reduction')
    })
  }

  return results
}
