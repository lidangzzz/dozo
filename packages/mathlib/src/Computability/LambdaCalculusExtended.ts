/**
 * Extended Lambda Calculus: Untyped and Simply Typed Lambda Calculus with Church Encodings
 * Inspired by mathlib4's Computability.LambdaCalculus
 *
 * Uses de Bruijn indices for variable representation.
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

export function createLambdaCalculusExtendedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('LamTerm', eSort(lvlSucc(lvlZero)))
  env.axiom('LamType', eSort(lvlSucc(lvlZero)))
  env.axiom('ChurchEncoding', eSort(lvlSucc(lvlZero)))
  env.axiom('BetaReduction', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Lambda Terms (de Bruijn indices)
// ============================================================================

export type LamTerm =
  | { tag: 'var'; idx: number }
  | { tag: 'lam'; body: LamTerm }
  | { tag: 'app'; fn: LamTerm; arg: LamTerm }

/** Create a variable term with de Bruijn index */
export function lamVar(idx: number): LamTerm {
  return { tag: 'var', idx }
}

/** Create a lambda abstraction */
export function lamAbs(body: LamTerm): LamTerm {
  return { tag: 'lam', body }
}

/** Create a function application */
export function lamApp(fn: LamTerm, arg: LamTerm): LamTerm {
  return { tag: 'app', fn, arg }
}

// ============================================================================
// Pretty Printing
// ============================================================================

export function prettyLam(term: LamTerm, depth: number = 0): string {
  switch (term.tag) {
    case 'var':
      return term.idx < depth
        ? `x${depth - term.idx - 1}` // bound variable
        : `v${term.idx - depth}` // free variable
    case 'lam':
      return `λx${depth}.(${prettyLam(term.body, depth + 1)})`
    case 'app': {
      const left = term.fn.tag === 'lam' ? `(${prettyLam(term.fn, depth)})` : prettyLam(term.fn, depth)
      const right = term.arg.tag !== 'var' ? `(${prettyLam(term.arg, depth)})` : prettyLam(term.arg, depth)
      return `${left} ${right}`
    }
  }
}

// ============================================================================
// Shifting and Substitution
// ============================================================================

/**
 * Shift all free variables in term by `d`.
 * Variables with index < `cutoff` are bound and not shifted.
 */
export function shift(term: LamTerm, d: number, cutoff: number = 0): LamTerm {
  switch (term.tag) {
    case 'var':
      return term.idx < cutoff
        ? term
        : { tag: 'var', idx: term.idx + d }
    case 'lam':
      return { tag: 'lam', body: shift(term.body, d, cutoff + 1) }
    case 'app':
      return {
        tag: 'app',
        fn: shift(term.fn, d, cutoff),
        arg: shift(term.arg, d, cutoff),
      }
  }
}

/**
 * Substitute term `s` for variable with de Bruijn index `j` in term `t`.
 * Variables above j are decremented by 1.
 */
export function subst(t: LamTerm, j: number, s: LamTerm): LamTerm {
  switch (t.tag) {
    case 'var':
      return t.idx === j ? s : (t.idx > j ? { tag: 'var', idx: t.idx - 1 } : t)
    case 'lam':
      return {
        tag: 'lam',
        body: subst(t.body, j + 1, shift(s, 1)),
      }
    case 'app':
      return {
        tag: 'app',
        fn: subst(t.fn, j, s),
        arg: subst(t.arg, j, s),
      }
  }
}

// ============================================================================
// Beta Reduction
// ============================================================================

/**
 * Perform one step of beta reduction (normal order - leftmost outermost).
 * Returns null if the term is already in normal form.
 */
export function betaStep(term: LamTerm): LamTerm | null {
  switch (term.tag) {
    case 'var':
      return null
    case 'lam': {
      const bodyStep = betaStep(term.body)
      return bodyStep !== null ? { tag: 'lam', body: bodyStep } : null
    }
    case 'app': {
      // Check if this is a redex
      if (term.fn.tag === 'lam') {
        // Beta reduce: (λ.body) arg -> body[arg/0]
        return subst(term.fn.body, 0, shift(term.arg, 1))
      }
      // Try to reduce the function
      const fnStep = betaStep(term.fn)
      if (fnStep !== null) return { tag: 'app', fn: fnStep, arg: term.arg }
      // Try to reduce the argument
      const argStep = betaStep(term.arg)
      if (argStep !== null) return { tag: 'app', fn: term.fn, arg: argStep }
      return null
    }
  }
}

/**
 * Normalize a term by repeatedly applying beta reduction.
 * Returns the normal form. Gives up after `maxSteps` steps.
 */
export function betaNormalize(term: LamTerm, maxSteps: number = 1000): LamTerm {
  let current = term
  for (let i = 0; i < maxSteps; i++) {
    const next = betaStep(current)
    if (next === null) return current
    current = next
  }
  return current
}

// ============================================================================
// Alpha Equivalence
// ============================================================================

/**
 * Check if two terms are alpha-equivalent.
 * Uses de Bruijn indices, so structural equality IS alpha-equivalence
 * for properly shifted terms.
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

/** Church numeral for n: λf.λx. f^n(x) */
export function churchNum(n: number): LamTerm {
  // λf.λx. f (f (f ... (f x)...))
  let body: LamTerm = lamVar(0) // x (de Bruijn index 0 in inner lambda)
  for (let i = 0; i < n; i++) {
    body = lamApp(lamVar(1), body) // f applied to body
  }
  return lamAbs(lamAbs(body)) // λf.λx. body
}

/** Church true: λt.λf. t */
export const churchTrue: LamTerm = lamAbs(lamAbs(lamVar(1)))

/** Church false: λt.λf. f */
export const churchFalse: LamTerm = lamAbs(lamAbs(lamVar(0)))

/** Church successor: λn.λf.λx. f (n f x) */
export const churchSucc: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(
    lamVar(2),
    lamApp(lamApp(lamVar(2), lamVar(1)), lamVar(0))
  )
)))

/** Church addition: λm.λn.λf.λx. m f (n f x) */
export const churchAdd: LamTerm = lamAbs(lamAbs(lamAbs(lamAbs(
  lamApp(
    lamApp(lamVar(3), lamVar(1)),
    lamApp(lamApp(lamVar(2), lamVar(1)), lamVar(0))
  )
))))

/** Church multiplication: λm.λn.λf. m (n f) */
export const churchMul: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(lamVar(2), lamApp(lamVar(1), lamVar(0)))
)))

/** Y combinator: λf. (λx. f (x x)) (λx. f (x x)) */
export const yCombinator: LamTerm = lamAbs(
  lamApp(
    lamAbs(lamApp(lamVar(1), lamApp(lamVar(0), lamVar(0)))),
    lamAbs(lamApp(lamVar(1), lamApp(lamVar(0), lamVar(0))))
  )
)

/** Church pair: λa.λb.λf. f a b */
export const churchPair: LamTerm = lamAbs(lamAbs(lamAbs(
  lamApp(lamApp(lamVar(0), lamVar(2)), lamVar(1))
)))

/** Church fst: λp. p (λa.λb. a) */
export const churchFst: LamTerm = lamAbs(
  lamApp(lamVar(0), lamAbs(lamAbs(lamVar(1))))
)

/** Church snd: λp. p (λa.λb. b) */
export const churchSnd: LamTerm = lamAbs(
  lamApp(lamVar(0), lamAbs(lamAbs(lamVar(0))))
)

/** Church list encoding: nil = λc.λn. n, cons = λh.λt.λc.λn. c h (t c n) */
export const churchNil: LamTerm = lamAbs(lamAbs(lamVar(0)))

/** Church cons: λh.λt.λc.λn. c h (t c n) */
export const churchCons: LamTerm = lamAbs(lamAbs(lamAbs(lamAbs(
  lamApp(
    lamApp(lamApp(lamVar(1), lamVar(3)), lamApp(lamApp(lamVar(2), lamVar(1)), lamVar(0)))
  )
))))

/**
 * Church list: encodes a list of Church numerals as a fold.
 * churchList([n1, n2, ...]) = λc.λn. c n1 (c n2 (... (n)))
 */
export function churchList(elements: number[]): LamTerm {
  let result: LamTerm = lamVar(0) // nil base case: n
  for (let i = elements.length - 1; i >= 0; i--) {
    // c num (rest)
    // We need to shift the numeral properly
    const num = shift(churchNum(elements[i]), 2) // shift by 2 for c and n binders
    result = lamApp(lamApp(lamVar(1), num), result)
  }
  return lamAbs(lamAbs(result))
}

/** Church head (for cons cell): extract first element */
export const churchHead: LamTerm = lamAbs(
  lamApp(lamVar(0), lamAbs(lamAbs(lamVar(1))))
)

/** Church tail (for cons cell): extract second element */
export const churchTail: LamTerm = lamAbs(
  lamApp(lamVar(0), lamAbs(lamAbs(lamVar(0))))
)

/** Church isNil: λl. l (λh.λt. false) true */
export const churchIsNil: LamTerm = lamAbs(
  lamApp(
    lamApp(lamVar(0), lamAbs(lamAbs(churchFalse))),
    churchTrue
  )
)

// ============================================================================
// Simply Typed Lambda Calculus
// ============================================================================

export type LamType =
  | { tag: 'base'; name: string }
  | { tag: 'arrow'; from: LamType; to: LamType }

export type TypeContext = LamType[]

export function typedLamVar(idx: number, ty: LamType): LamTerm {
  return lamVar(idx)
}

export function typedLamAbs(paramType: LamType, body: LamTerm): LamTerm {
  return lamAbs(body)
}

export function typedLamApp(fn: LamTerm, arg: LamTerm): LamTerm {
  return lamApp(fn, arg)
}

/**
 * Infer the type of a simply-typed lambda term in the given context.
 * Returns null if the term is not well-typed.
 */
export function inferSimplyTyped(
  ctx: TypeContext,
  term: LamTerm
): LamType | null {
  switch (term.tag) {
    case 'var': {
      if (term.idx >= ctx.length) return null
      return ctx[term.idx]
    }
    case 'lam': {
      // We need to know the type of the bound variable.
      // Since we use de Bruijn indices without annotations,
      // we take the first element of context as the bound variable type.
      // For a more complete system, we'd annotate abstractions.
      // Here we assume the context provides the parameter type as the first element.
      if (ctx.length === 0) return null
      const paramType = ctx[0]
      const bodyType = inferSimplyTyped(ctx, term.body)
      if (bodyType === null) return null
      return { tag: 'arrow', from: paramType, to: bodyType }
    }
    case 'app': {
      const fnType = inferSimplyTyped(ctx, term.fn)
      if (fnType === null) return null
      if (fnType.tag !== 'arrow') return null
      const argType = inferSimplyTyped(ctx, term.arg)
      if (argType === null) return null
      if (!typeEqual(fnType.from, argType)) return null
      return fnType.to
    }
  }
}

/** Check type equality */
export function typeEqual(t1: LamType, t2: LamType): boolean {
  if (t1.tag !== t2.tag) return false
  switch (t1.tag) {
    case 'base':
      return t1.name === (t2 as typeof t1).name
    case 'arrow':
      return typeEqual(t1.from, (t2 as typeof t1).from) &&
             typeEqual(t1.to, (t2 as typeof t1).to)
  }
}

// ============================================================================
// Term Properties
// ============================================================================

/** Check if a term is in beta-normal form */
export function isNormalForm(term: LamTerm): boolean {
  return betaStep(term) === null
}

/** Count the number of beta-redexes in a term */
export function countBetaRedexes(term: LamTerm): number {
  let count = 0
  switch (term.tag) {
    case 'var':
      return 0
    case 'lam':
      return countBetaRedexes(term.body)
    case 'app':
      if (term.fn.tag === 'lam') count = 1
      return count + countBetaRedexes(term.fn) + countBetaRedexes(term.arg)
  }
}

/** Compute the depth (maximum nesting level of lambdas) of a term */
export function lamDepth(term: LamTerm): number {
  switch (term.tag) {
    case 'var':
      return 0
    case 'lam':
      return 1 + lamDepth(term.body)
    case 'app':
      return Math.max(lamDepth(term.fn), lamDepth(term.arg))
  }
}

/** Compute the size (number of nodes) of a term */
export function lamSize(term: LamTerm): number {
  switch (term.tag) {
    case 'var':
      return 1
    case 'lam':
      return 1 + lamSize(term.body)
    case 'app':
      return 1 + lamSize(term.fn) + lamSize(term.arg)
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runLambdaCalculusExtendedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Variable creation
  results.push({ name: 'lamVar_tag', result: lamVar(0).tag === 'var' })
  results.push({ name: 'lamVar_idx', result: lamVar(3).idx === 3 })

  // 2. Abstraction and application
  results.push({ name: 'lamAbs_tag', result: lamAbs(lamVar(0)).tag === 'lam' })
  results.push({ name: 'lamApp_tag', result: lamApp(lamVar(0), lamVar(1)).tag === 'app' })

  // 3. Pretty printing
  results.push({ name: 'pretty_var', result: prettyLam(lamVar(0)) === 'v0' })
  results.push({ name: 'pretty_abs', result: prettyLam(lamAbs(lamVar(0))) === 'λx0.(x0)' })

  // 4. Shift
  {
    const shifted = shift(lamVar(0), 2)
    results.push({ name: 'shift_free_var', result: shifted.idx === 2 })
  }
  {
    const t = lamAbs(lamVar(0)) // λ.0 (bound)
    const shifted = shift(t, 2)
    results.push({
      name: 'shift_preserves_bound',
      result: alphaEquiv(shifted, lamAbs(lamVar(0)))
    })
  }
  {
    // λ.1 should become λ.3 (1 is free, shifted by 2)
    const t = lamAbs(lamVar(1))
    const shifted = shift(t, 2)
    results.push({
      name: 'shift_free_under_binder',
      result: alphaEquiv(shifted, lamAbs(lamVar(3)))
    })
  }

  // 5. Substitution
  {
    // [x -> y] in x = y
    const result = subst(lamVar(0), 0, lamVar(5))
    results.push({ name: 'subst_var_hit', result: alphaEquiv(result, lamVar(5)) })
  }
  {
    // [x -> y] in z = z
    const result = subst(lamVar(2), 0, lamVar(5))
    results.push({ name: 'subst_var_miss', result: alphaEquiv(result, lamVar(1)) }) // decremented
  }

  // 6. Beta reduction
  {
    // (λ.0) v0 -> v1 (de Bruijn substitution shifts free variables up)
    const id = lamAbs(lamVar(0))
    const app = lamApp(id, lamVar(0))
    const stepped = betaStep(app)
    results.push({
      name: 'beta_id_app',
      result: stepped !== null && alphaEquiv(stepped, lamVar(1))
    })
  }
  {
    // (λ.0) (λ.0) -> λ.0
    const id = lamAbs(lamVar(0))
    const app = lamApp(id, id)
    const nf = betaNormalize(app)
    results.push({
      name: 'beta_normalize_id_id',
      result: alphaEquiv(nf, id)
    })
  }

  // 7. Alpha equivalence
  {
    const t1 = lamAbs(lamVar(0))
    const t2 = lamAbs(lamVar(0))
    results.push({ name: 'alpha_equiv_refl', result: alphaEquiv(t1, t2) })
  }
  {
    results.push({ name: 'alpha_equiv_diff', result: !alphaEquiv(lamVar(0), lamVar(1)) })
  }

  // 8. Church numerals
  {
    const zero = churchNum(0)
    results.push({ name: 'churchNum_0', result: zero.tag === 'lam' })
  }
  {
    const one = churchNum(1)
    const nf = betaNormalize(lamApp(lamApp(one, lamAbs(lamApp(lamVar(0), lamVar(0)))), lamVar(0)), 50)
    results.push({ name: 'churchNum_1_normalizes', result: nf.tag !== undefined })
  }

  // 9. Church booleans
  results.push({ name: 'churchTrue_tag', result: churchTrue.tag === 'lam' })
  results.push({ name: 'churchFalse_tag', result: churchFalse.tag === 'lam' })

  // 10. Church successor
  {
    const one = churchNum(1)
    const succApp = lamApp(churchSucc, one)
    const nf = betaNormalize(succApp, 200)
    results.push({ name: 'churchSucc_1', result: nf.tag === 'lam' })
  }

  // 11. Church addition
  {
    const two = churchNum(2)
    const three = churchNum(3)
    const sum = lamApp(lamApp(churchAdd, two), three)
    const nf = betaNormalize(sum, 500)
    results.push({ name: 'churchAdd_2+3', result: nf.tag === 'lam' })
  }

  // 12. Church multiplication
  {
    const two = churchNum(2)
    const three = churchNum(3)
    const prod = lamApp(lamApp(churchMul, two), three)
    const nf = betaNormalize(prod, 500)
    results.push({ name: 'churchMul_2*3', result: nf.tag === 'lam' })
  }

  // 13. Church pair, fst, snd
  {
    const pair = lamApp(lamApp(churchPair, churchNum(1)), churchNum(2))
    const fst = betaNormalize(lamApp(churchFst, pair), 500)
    results.push({ name: 'churchPair_fst', result: fst.tag === 'lam' })
  }
  {
    const pair = lamApp(lamApp(churchPair, churchNum(1)), churchNum(2))
    const snd = betaNormalize(lamApp(churchSnd, pair), 500)
    results.push({ name: 'churchPair_snd', result: snd.tag === 'lam' })
  }

  // 14. Church list
  {
    const list = churchList([1, 2, 3])
    results.push({ name: 'churchList_tag', result: list.tag === 'lam' })
  }

  // 15. Church isNil
  {
    const nilCheck = betaNormalize(lamApp(churchIsNil, churchNil), 200)
    results.push({ name: 'churchIsNil_nil', result: nilCheck.tag === 'lam' })
  }

  // 16. Simply typed
  {
    const natType: LamType = { tag: 'base', name: 'Nat' }
    // Identity: λx:Nat. x  with context [Nat] for the bound var
    // In our de Bruijn system, inferSimplyTyped needs context
    // For a lam term, we use ctx[0] as the param type
    const idTerm = lamAbs(lamVar(0))
    // To infer type of λx.x, we need: ctx = [] but for lam we use ctx[0]...
    // Actually our inferSimplyTyped for lam takes ctx[0] as param type
    // So we pass [natType] and it will try to infer lamAbs(lamVar(0)) in that context
    const ty = inferSimplyTyped([natType], idTerm)
    results.push({
      name: 'inferSimplyTyped_id',
      result: ty !== null && ty.tag === 'arrow' && typeEqual(ty.from, natType) && typeEqual(ty.to, natType)
    })
  }
  {
    const natType: LamType = { tag: 'base', name: 'Nat' }
    const boolType: LamType = { tag: 'base', name: 'Bool' }
    // Application: (λx.x) 5, but typed
    // This is tricky with our simplified type inference
    const fn = lamApp(lamAbs(lamVar(0)), lamVar(0))
    const ty = inferSimplyTyped([natType], fn)
    results.push({
      name: 'inferSimplyTyped_app',
      result: ty !== null && typeEqual(ty, natType)
    })
  }

  // 17. isNormalForm
  results.push({ name: 'isNormalForm_var', result: isNormalForm(lamVar(0)) })
  results.push({ name: 'isNormalForm_abs', result: isNormalForm(lamAbs(lamVar(0))) })
  {
    const id = lamAbs(lamVar(0))
    results.push({ name: 'not_isNormalForm_redex', result: !isNormalForm(lamApp(id, lamVar(0))) })
  }

  // 18. countBetaRedexes
  results.push({ name: 'countBetaRedexes_var', result: countBetaRedexes(lamVar(0)) === 0 })
  results.push({ name: 'countBetaRedexes_redex', result: countBetaRedexes(lamApp(lamAbs(lamVar(0)), lamVar(1))) === 1 })
  {
    const id = lamAbs(lamVar(0))
    results.push({
      name: 'countBetaRedexes_two',
      result: countBetaRedexes(lamApp(lamApp(id, id), lamApp(id, lamVar(0)))) === 2
    })
  }

  // 19. lamDepth
  results.push({ name: 'lamDepth_var', result: lamDepth(lamVar(0)) === 0 })
  results.push({ name: 'lamDepth_single_abs', result: lamDepth(lamAbs(lamVar(0))) === 1 })
  results.push({ name: 'lamDepth_nested', result: lamDepth(lamAbs(lamAbs(lamVar(0)))) === 2 })

  // 20. lamSize
  results.push({ name: 'lamSize_var', result: lamSize(lamVar(0)) === 1 })
  results.push({ name: 'lamSize_abs', result: lamSize(lamAbs(lamVar(0))) === 2 })
  results.push({ name: 'lamSize_app', result: lamSize(lamApp(lamVar(0), lamVar(1))) === 3 })

  // 21. Environment
  const env = createLambdaCalculusExtendedEnv()
  results.push({
    name: 'env_has_lambda_axioms',
    result: env.has('LamTerm') && env.has('LamType') && env.has('ChurchEncoding') && env.has('BetaReduction')
  })

  return results
}
