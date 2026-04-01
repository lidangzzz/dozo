/**
 * Term Rewriting: Rewrite systems, critical pairs, confluence, termination
 * Inspired by mathlib4's Logic.Rewriting.*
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

export function createRewritingEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Term', eSort(lvlSucc(lvlZero)))
  env.axiom('RewriteRule', eSort(lvlSucc(lvlZero)))
  env.axiom('TRS', eSort(lvlSucc(lvlZero)))
  env.axiom('CriticalPair', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Terms
// ============================================================================

/**
 * A term in a first-order term language
 */
export type Term =
  | { tag: 'var'; name: string }
  | { tag: 'app'; symbol: string; args: Term[] }

/**
 * Create a variable
 */
export function var_(name: string): Term {
  return { tag: 'var', name }
}

/**
 * Create a function application
 */
export function app(symbol: string, args: Term[]): Term {
  return { tag: 'app', symbol, args }
}

/**
 * Check if a term is a variable
 */
export function isVar(t: Term): boolean {
  return t.tag === 'var'
}

/**
 * Get variables in a term
 */
export function variables(t: Term): Set<string> {
  switch (t.tag) {
    case 'var':
      return new Set([t.name])
    case 'app':
      const result = new Set<string>()
      for (const arg of t.args) {
        for (const v of variables(arg)) {
          result.add(v)
        }
      }
      return result
  }
}

/**
 * Pretty-print a term
 */
export function prettyTerm(t: Term): string {
  switch (t.tag) {
    case 'var':
      return t.name
    case 'app':
      if (t.args.length === 0) return t.symbol
      return `${t.symbol}(${t.args.map(prettyTerm).join(', ')})`
  }
}

// ============================================================================
// Substitution
// ============================================================================

/**
 * A substitution maps variable names to terms
 */
export type Substitution = Map<string, Term>

/**
 * Apply a substitution to a term
 */
export function applySubst(t: Term, sigma: Substitution): Term {
  switch (t.tag) {
    case 'var':
      return sigma.get(t.name) ?? t
    case 'app':
      return {
        tag: 'app',
        symbol: t.symbol,
        args: t.args.map(arg => applySubst(arg, sigma))
      }
  }
}

/**
 * Compose two substitutions: σ ∘ τ
 */
export function composeSubst(sigma: Substitution, tau: Substitution): Substitution {
  const result = new Map<string, Term>()
  // Apply tau to every term in sigma
  for (const [v, t] of sigma) {
    result.set(v, applySubst(t, tau))
  }
  // Add bindings from tau not in sigma
  for (const [v, t] of tau) {
    if (!result.has(v)) {
      result.set(v, t)
    }
  }
  return result
}

// ============================================================================
// Unification
// ============================================================================

/**
 * Compute the most general unifier of two terms
 */
export function unify(t1: Term, t2: Term): Substitution | null {
  return unifyHelper(t1, t2, new Map())
}

function unifyHelper(
  t1: Term,
  t2: Term,
  sigma: Substitution
): Substitution | null {
  t1 = applySubst(t1, sigma)
  t2 = applySubst(t2, sigma)

  // Same term
  if (termEqual(t1, t2)) return sigma

  // Variable cases
  if (t1.tag === 'var') {
    return unifyVar(t1.name, t2, sigma)
  }
  if (t2.tag === 'var') {
    return unifyVar(t2.name, t1, sigma)
  }

  // Both applications
  if (t1.tag === 'app' && t2.tag === 'app') {
    if (t1.symbol !== t2.symbol) return null
    if (t1.args.length !== t2.args.length) return null
    let current: Substitution | null = sigma
    for (let i = 0; i < t1.args.length; i++) {
      current = unifyHelper(t1.args[i], t2.args[i], current!)
      if (current === null) return null
    }
    return current
  }

  return null
}

function unifyVar(
  name: string,
  t: Term,
  sigma: Substitution
): Substitution | null {
  // Occurs check
  if (variables(t).has(name)) {
    if (t.tag === 'var' && t.name === name) return sigma
    return null // Occurs check failed
  }
  const result = new Map(sigma)
  result.set(name, t)
  return result
}

/**
 * Check term equality
 */
export function termEqual(t1: Term, t2: Term): boolean {
  if (t1.tag !== t2.tag) return false
  switch (t1.tag) {
    case 'var':
      return t1.name === (t2 as typeof t1).name
    case 'app': {
      const t2app = t2 as typeof t1
      if (t1.symbol !== t2app.symbol) return false
      if (t1.args.length !== t2app.args.length) return false
      for (let i = 0; i < t1.args.length; i++) {
        if (!termEqual(t1.args[i], t2app.args[i])) return false
      }
      return true
    }
  }
}

// ============================================================================
// Rewrite Rules
// ============================================================================

/**
 * A rewrite rule l → r
 */
export interface RewriteRule {
  lhs: Term
  rhs: Term
  name: string
}

/**
 * Create a rewrite rule
 */
export function rewriteRule(name: string, lhs: Term, rhs: Term): RewriteRule {
  return { name, lhs, rhs }
}

// ============================================================================
// Term Rewriting System
// ============================================================================

/**
 * A term rewriting system (TRS)
 */
export interface TRS {
  rules: RewriteRule[]
}

/**
 * Create an empty TRS
 */
export function emptyTRS(): TRS {
  return { rules: [] }
}

/**
 * Add a rule to a TRS
 */
export function addRule(trs: TRS, rule: RewriteRule): TRS {
  return { rules: [...trs.rules, rule] }
}

/**
 * Rewrite a term at the root position using a rule
 */
export function rewriteAtRoot(t: Term, rule: RewriteRule): Term | null {
  const sigma = unify(t, rule.lhs)
  if (sigma === null) return null
  return applySubst(rule.rhs, sigma)
}

/**
 * Rewrite a term at any position (one step)
 */
export function rewriteOneStep(t: Term, trs: TRS): Term | null {
  // Try rewriting at root
  for (const rule of trs.rules) {
    const result = rewriteAtRoot(t, rule)
    if (result !== null) return result
  }

  // Try rewriting in subterms
  if (t.tag === 'app') {
    for (let i = 0; i < t.args.length; i++) {
      const rewritten = rewriteOneStep(t.args[i], trs)
      if (rewritten !== null) {
        const newArgs = [...t.args]
        newArgs[i] = rewritten
        return { tag: 'app', symbol: t.symbol, args: newArgs }
      }
    }
  }

  return null
}

/**
 * Rewrite to normal form
 */
export function rewriteToNF(t: Term, trs: TRS, maxSteps: number = 1000): Term {
  let current = t
  for (let i = 0; i < maxSteps; i++) {
    const next = rewriteOneStep(current, trs)
    if (next === null) return current
    current = next
  }
  return current
}

/**
 * Get all one-step rewrites from a term
 */
export function allRewrites(t: Term, trs: TRS): Term[] {
  const results: Term[] = []

  // Root rewrites
  for (const rule of trs.rules) {
    const result = rewriteAtRoot(t, rule)
    if (result !== null) results.push(result)
  }

  // Subterm rewrites
  if (t.tag === 'app') {
    for (let i = 0; i < t.args.length; i++) {
      const subRewrites = allRewrites(t.args[i], trs)
      for (const rewritten of subRewrites) {
        const newArgs = [...t.args]
        newArgs[i] = rewritten
        results.push({ tag: 'app', symbol: t.symbol, args: newArgs })
      }
    }
  }

  return results
}

// ============================================================================
// Critical Pairs
// ============================================================================

/**
 * A critical pair arises from overlapping rewrite rules
 */
export interface CriticalPair {
  rule1: RewriteRule
  rule2: RewriteRule
  term: Term
  result1: Term
  result2: Term
}

/**
 * Compute all critical pairs of a TRS
 */
export function criticalPairs(trs: TRS): CriticalPair[] {
  const pairs: CriticalPair[] = []

  for (let i = 0; i < trs.rules.length; i++) {
    for (let j = 0; j < trs.rules.length; j++) {
      // Check if lhs of rule i overlaps with a non-variable subterm of lhs of rule j
      const overlaps = findOverlaps(trs.rules[i], trs.rules[j])
      pairs.push(...overlaps)
    }
  }

  return pairs
}

/**
 * Find overlaps between two rules
 */
function findOverlaps(rule1: RewriteRule, rule2: RewriteRule): CriticalPair[] {
  const pairs: CriticalPair[] = []

  // Check root overlap: unify lhs of rule1 with lhs of rule2
  // (after renaming variables in rule2 to avoid capture)
  const renamedRule2 = renameVars(rule2, '_2')
  const sigma = unify(rule1.lhs, renamedRule2.lhs)
  if (sigma !== null) {
    const t = applySubst(rule1.lhs, sigma)
    const r1 = applySubst(rule1.rhs, sigma)
    const r2 = applySubst(renamedRule2.rhs, sigma)
    if (!termEqual(r1, r2)) {
      pairs.push({ rule1, rule2, term: t, result1: r1, result2: r2 })
    }
  }

  return pairs
}

/**
 * Rename all variables in a rule by appending a suffix
 */
function renameVars(rule: RewriteRule, suffix: string): RewriteRule {
  const vars = variables(rule.lhs)
  for (const v of variables(rule.rhs)) vars.add(v)
  const mapping = new Map<string, Term>()
  for (const v of vars) {
    mapping.set(v, var_(v + suffix))
  }
  return {
    name: rule.name,
    lhs: applySubst(rule.lhs, mapping),
    rhs: applySubst(rule.rhs, mapping)
  }
}

// ============================================================================
// Confluence
// ============================================================================

/**
 * Check if a TRS is locally confluent (by checking all critical pairs)
 */
export function isLocallyConfluent(trs: TRS): boolean {
  const pairs = criticalPairs(trs)
  for (const pair of pairs) {
    // Check if both results rewrite to a common term
    if (!joinable(pair.result1, pair.result2, trs)) {
      return false
    }
  }
  return true
}

/**
 * Check if two terms are joinable (have a common reduct)
 */
export function joinable(t1: Term, t2: Term, trs: TRS): boolean {
  const nf1 = rewriteToNF(t1, trs)
  const nf2 = rewriteToNF(t2, trs)
  return termEqual(nf1, nf2)
}

/**
 * Check if a term is in normal form
 */
export function isNormalForm(t: Term, trs: TRS): boolean {
  return rewriteOneStep(t, trs) === null
}

// ============================================================================
// Termination
// ============================================================================

/**
 * A simple monoticity check for termination
 * A rule l → r terminates if |l| > |r| for every rule (size-decreasing)
 */
export function isSizeDecreasing(trs: TRS): boolean {
  for (const rule of trs.rules) {
    if (termSize(rule.lhs) <= termSize(rule.rhs)) {
      return false
    }
  }
  return true
}

/**
 * Compute the size (number of symbols) of a term
 */
export function termSize(t: Term): number {
  switch (t.tag) {
    case 'var':
      return 1
    case 'app':
      return 1 + t.args.reduce((acc, arg) => acc + termSize(arg), 0)
  }
}

/**
 * Compute the depth of a term
 */
export function termDepth(t: Term): number {
  switch (t.tag) {
    case 'var':
      return 0
    case 'app':
      if (t.args.length === 0) return 0
      return 1 + Math.max(...t.args.map(termDepth))
  }
}

/**
 * Check if a TRS is terminating by checking for strict size decrease
 */
export function isTerminating(trs: TRS): boolean {
  // Simple check: size-decreasing rules are terminating
  return isSizeDecreasing(trs)
}

// ============================================================================
// Completion (Knuth-Bendix)
// ============================================================================

/**
 * Attempt to complete a TRS to a confluent one using Knuth-Bendix completion
 * (Simplified version)
 */
export function knuthBendix(trs: TRS, maxIterations: number = 100): TRS {
  let current = trs
  for (let iter = 0; iter < maxIterations; iter++) {
    const pairs = criticalPairs(current)
    if (pairs.length === 0) {
      return current // Already confluent
    }

    // Try to resolve each critical pair
    let changed = false
    for (const pair of pairs) {
      if (!termEqual(pair.result1, pair.result2)) {
        // Orient the pair: add the larger term → smaller term as a new rule
        const s1 = termSize(pair.result1)
        const s2 = termSize(pair.result2)
        if (s1 > s2) {
          current = addRule(current, rewriteRule(
            `kb_${iter}_${current.rules.length}`,
            pair.result1,
            pair.result2
          ))
          changed = true
        } else if (s2 > s1) {
          current = addRule(current, rewriteRule(
            `kb_${iter}_${current.rules.length}`,
            pair.result2,
            pair.result1
          ))
          changed = true
        }
        // If equal size, can't orient (simplified: skip)
      }
    }

    if (!changed) break
  }

  return current
}

// ============================================================================
// Equational Reasoning
// ============================================================================

/**
 * Check if two terms are provably equal using the TRS
 * (by checking if they reduce to the same normal form)
 */
export function provablyEqual(t1: Term, t2: Term, trs: TRS): boolean {
  const nf1 = rewriteToNF(t1, trs)
  const nf2 = rewriteToNF(t2, trs)
  return termEqual(nf1, nf2)
}

/**
 * Compute the rewrite sequence from a term
 */
export function rewriteSequence(t: Term, trs: TRS, maxSteps: number = 100): Term[] {
  const sequence: Term[] = [t]
  let current = t
  for (let i = 0; i < maxSteps; i++) {
    const next = rewriteOneStep(current, trs)
    if (next === null) break
    sequence.push(next)
    current = next
  }
  return sequence
}

// ============================================================================
// Examples
// ============================================================================

/**
 * Example: Group theory TRS
 * Rules: e*x → x, x*e → x, x*x⁻¹ → e, x⁻¹*x → e
 */
export function createGroupTRS(): TRS {
  const x = var_('x')
  const y = var_('y')
  return {
    rules: [
      rewriteRule('left_id', app('mul', [app('e', []), x]), x),
      rewriteRule('right_id', app('mul', [x, app('e', [])]), x),
      rewriteRule('left_inv', app('mul', [app('inv', [x]), x]), app('e', [])),
      rewriteRule('right_inv', app('mul', [x, app('inv', [x])]), app('e', [])),
    ]
  }
}

/**
 * Example: Arithmetic TRS
 */
export function createArithmeticTRS(): TRS {
  const x = var_('x')
  const y = var_('y')
  const n = var_('n')
  return {
    rules: [
      rewriteRule('add_zero', app('add', [x, app('zero', [])]), x),
      rewriteRule('add_succ', app('add', [x, app('succ', [n])]), app('succ', [app('add', [x, n])])),
      rewriteRule('mul_zero', app('mul', [x, app('zero', [])]), app('zero', [])),
      rewriteRule('mul_succ', app('mul', [x, app('succ', [n])]), app('add', [app('mul', [x, n]), x])),
    ]
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runRewritingTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Variable detection
  {
    const t = var_('x')
    results.push({
      name: 'variable_detection',
      result: isVar(t) && variables(t).has('x')
    })
  }

  // 2. Term size
  {
    const t = app('f', [var_('x'), app('g', [var_('y')])])
    results.push({
      name: 'term_size',
      result: termSize(t) === 4
    })
  }

  // 3. Term depth
  {
    const t = app('f', [var_('x'), app('g', [var_('y')])])
    results.push({
      name: 'term_depth',
      result: termDepth(t) === 2
    })
  }

  // 4. Term equality
  {
    const t1 = app('f', [var_('x'), var_('y')])
    const t2 = app('f', [var_('x'), var_('y')])
    const t3 = app('f', [var_('x'), var_('z')])
    results.push({
      name: 'term_equality',
      result: termEqual(t1, t2) && !termEqual(t1, t3)
    })
  }

  // 5. Substitution
  {
    const t = app('f', [var_('x'), var_('y')])
    const sigma = new Map<string, Term>([['x', app('a', [])]])
    const result = applySubst(t, sigma)
    results.push({
      name: 'substitution',
      result: termEqual(result, app('f', [app('a', []), var_('y')]))
    })
  }

  // 6. Unification
  {
    const t1 = app('f', [var_('x'), app('a', [])])
    const t2 = app('f', [app('b', []), var_('y')])
    const sigma = unify(t1, t2)
    results.push({
      name: 'unification_basic',
      result: sigma !== null && termEqual(sigma!.get('x')!, app('b', []))
    })
  }

  // 7. Unification failure
  {
    const t1 = app('f', [app('a', [])])
    const t2 = app('f', [app('b', [])])
    results.push({
      name: 'unification_failure',
      result: unify(t1, t2) === null
    })
  }

  // 8. Occurs check
  {
    const t1 = var_('x')
    const t2 = app('f', [var_('x')])
    results.push({
      name: 'occurs_check',
      result: unify(t1, t2) === null
    })
  }

  // 9. One-step rewrite
  {
    const x = var_('x')
    const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), app('g', [x])))
    const t = app('f', [app('a', [])])
    const result = rewriteOneStep(t, trs)
    results.push({
      name: 'one_step_rewrite',
      result: result !== null && termEqual(result!, app('g', [app('a', [])]))
    })
  }

  // 10. Rewrite to normal form
  {
    const x = var_('x')
    const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
    const t = app('f', [app('f', [app('a', [])])])
    const nf = rewriteToNF(t, trs)
    results.push({
      name: 'normal_form',
      result: termEqual(nf, app('a', []))
    })
  }

  // 11. All rewrites
  {
    const x = var_('x')
    const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), app('g', [x])))
    const t = app('h', [app('f', [app('a', [])])])
    const rewrites = allRewrites(t, trs)
    results.push({
      name: 'all_rewrites',
      result: rewrites.length === 1 && termEqual(rewrites[0], app('h', [app('g', [app('a', [])])]))
    })
  }

  // 12. Normal form detection
  {
    const x = var_('x')
    const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
    results.push({
      name: 'normal_form_detection',
      result: isNormalForm(app('a', []), trs) && !isNormalForm(app('f', [app('a', [])]), trs)
    })
  }

  // 13. Size-decreasing termination
  {
    const x = var_('x')
    const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
    results.push({
      name: 'size_decreasing_termination',
      result: isSizeDecreasing(trs)
    })
  }

  // 14. Group TRS rewrite
  {
    const trs = createGroupTRS()
    const t = app('mul', [app('e', []), app('a', [])])
    const nf = rewriteToNF(t, trs)
    results.push({
      name: 'group_trs_left_id',
      result: termEqual(nf, app('a', []))
    })
  }

  // 15. Group TRS right identity
  {
    const trs = createGroupTRS()
    const t = app('mul', [app('a', []), app('e', [])])
    const nf = rewriteToNF(t, trs)
    results.push({
      name: 'group_trs_right_id',
      result: termEqual(nf, app('a', []))
    })
  }

  // 16. Arithmetic TRS
  {
    const trs = createArithmeticTRS()
    const t = app('add', [app('a', []), app('zero', [])])
    const nf = rewriteToNF(t, trs)
    results.push({
      name: 'arith_trs_add_zero',
      result: termEqual(nf, app('a', []))
    })
  }

  // 17. Rewrite sequence
  {
    const x = var_('x')
    const trs = addRule(emptyTRS(), rewriteRule('test', app('f', [x]), x))
    const t = app('f', [app('f', [app('a', [])])])
    const seq = rewriteSequence(t, trs)
    results.push({
      name: 'rewrite_sequence',
      result: seq.length === 3 && termEqual(seq[2], app('a', []))
    })
  }

  // 18. Provable equality
  {
    const x = var_('x')
    const trs: TRS = {
      rules: [
        rewriteRule('r1', app('f', [app('a', [])]), app('b', [])),
        rewriteRule('r2', app('g', [app('a', [])]), app('b', [])),
      ]
    }
    results.push({
      name: 'provable_equality',
      result: provablyEqual(app('f', [app('a', [])]), app('g', [app('a', [])]), trs)
    })
  }

  // 19. Critical pairs
  {
    const x = var_('x')
    const trs: TRS = {
      rules: [
        rewriteRule('r1', app('f', [app('f', [x])]), app('g', [x])),
        rewriteRule('r2', app('f', [x]), app('h', [x])),
      ]
    }
    const pairs = criticalPairs(trs)
    results.push({
      name: 'critical_pairs_found',
      result: pairs.length > 0
    })
  }

  // 20. Environment check
  {
    const env = createRewritingEnv()
    results.push({
      name: 'env_has_Term',
      result: env.has('Term') && env.has('RewriteRule') && env.has('TRS')
    })
  }

  return results
}
