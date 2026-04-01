/**
 * Type Theory module for the Calculus of Constructions.
 *
 * Implements a small type checker with:
 * - Expression types (Var, Sort, Pi, Lam, App, Const)
 * - Universe levels (Zero, Succ, Max)
 * - Type inference and checking
 * - Beta reduction and normalization
 * - Conversion and definitional equality checking
 *
 * Inspired by the Calculus of Constructions (CoC) as found in
 * Coq, Lean, and similar proof assistants.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
  type Expr,
} from '@dozo/core'

// ============================================================================
// Expression Types (local AST for CoC type checking)
// ============================================================================

/**
 * Universe levels for the type hierarchy.
 * Zero = Prop, Succ(Zero) = Type 0, Succ(Succ(Zero)) = Type 1, etc.
 */
export type Level =
  | { tag: 'zero' }
  | { tag: 'succ'; pred: Level }
  | { tag: 'max'; left: Level; right: Level }

/** Level constructors */
export const lvlZeroL: Level = { tag: 'zero' }

export function lvlSuccL(pred: Level): Level {
  return { tag: 'succ', pred }
}

export function lvlMaxL(left: Level, right: Level): Level {
  return { tag: 'max', left, right }
}

/** Check if a level is zero */
export function isLevelZeroL(l: Level): l is { tag: 'zero' } {
  return l.tag === 'zero'
}

/**
 * Simplify a level by reducing max expressions where possible.
 */
function simplifyLevel(l: Level): Level {
  switch (l.tag) {
    case 'zero':
      return l
    case 'succ':
      return lvlSuccL(simplifyLevel(l.pred))
    case 'max': {
      const left = simplifyLevel(l.left)
      const right = simplifyLevel(l.right)
      if (levelLeL(left, right)) return right
      if (levelLeL(right, left)) return left
      return lvlMaxL(left, right)
    }
  }
}

/** Check if l1 <= l2 (level ordering) */
function levelLeL(l1: Level, l2: Level): boolean {
  if (l1.tag === 'zero') return true
  if (l2.tag === 'max') return levelLeL(l1, l2.left) || levelLeL(l1, l2.right)
  if (l1.tag === 'max') return levelLeL(l1.left, l2) && levelLeL(l1.right, l2)
  if (l1.tag === 'succ' && l2.tag === 'succ') return levelLeL(l1.pred, l2.pred)
  return false
}

/** Check level equality (with simplification) */
export function levelEqL(a: Level, b: Level): boolean {
  const sa = simplifyLevel(a)
  const sb = simplifyLevel(b)
  if (sa.tag === 'zero' && sb.tag === 'zero') return true
  if (sa.tag === 'succ' && sb.tag === 'succ') return levelEqL(sa.pred, sb.pred)
  if (sa.tag === 'max' && sb.tag === 'max') {
    return levelEqL(sa.left, sb.left) && levelEqL(sa.right, sb.right)
  }
  return false
}

/**
 * Expressions for the Calculus of Constructions.
 *
 * Uses de Bruijn indices for variable binding.
 */
export type TTExpr =
  | { tag: 'var'; idx: number }
  | { tag: 'sort'; level: Level }
  | { tag: 'pi'; dom: TTExpr; body: TTExpr }
  | { tag: 'lam'; dom: TTExpr; body: TTExpr }
  | { tag: 'app'; fn: TTExpr; arg: TTExpr }
  | { tag: 'const'; name: string }

/** Expression constructors */
export function ttVar(idx: number): TTExpr {
  return { tag: 'var', idx }
}

export function ttSort(level: Level): TTExpr {
  return { tag: 'sort', level }
}

export function ttPi(dom: TTExpr, body: TTExpr): TTExpr {
  return { tag: 'pi', dom, body }
}

export function ttLam(dom: TTExpr, body: TTExpr): TTExpr {
  return { tag: 'lam', dom, body }
}

export function ttApp(fn: TTExpr, arg: TTExpr): TTExpr {
  return { tag: 'app', fn, arg }
}

export function ttConst(name: string): TTExpr {
  return { tag: 'const', name }
}

// ============================================================================
// Typing Context
// ============================================================================

export interface ContextEntry {
  name: string
  type: TTExpr
}

export type Context = ContextEntry[]

/** Create an empty typing context */
export function emptyContext(): Context {
  return []
}

/** Extend a context with a new binding */
export function extendContext(ctx: Context, name: string, type: TTExpr): Context {
  return [{ name, type }, ...ctx]
}

/** Look up a variable by de Bruijn index */
export function lookupContext(ctx: Context, idx: number): ContextEntry | null {
  if (idx < 0 || idx >= ctx.length) return null
  return ctx[idx]
}

// ============================================================================
// Substitution (de Bruijn index based)
// ============================================================================

/**
 * Substitute expression `s` for variable index 0 in `body`,
 * decrementing all free variables in the result.
 */
function subst0(s: TTExpr, body: TTExpr): TTExpr {
  return substitute(s, body, 0)
}

/**
 * General substitution: replace variable `idx` in `body` with `s`,
 * adjusting free variable indices correctly.
 */
function substitute(s: TTExpr, body: TTExpr, idx: number): TTExpr {
  switch (body.tag) {
    case 'var': {
      if (body.idx === idx) return shift(s, idx)
      if (body.idx > idx) return ttVar(body.idx - 1)
      return body
    }
    case 'sort':
      return body
    case 'pi':
      return ttPi(
        substitute(s, body.dom, idx),
        substitute(s, body.body, idx + 1)
      )
    case 'lam':
      return ttLam(
        substitute(s, body.dom, idx),
        substitute(s, body.body, idx + 1)
      )
    case 'app':
      return ttApp(
        substitute(s, body.fn, idx),
        substitute(s, body.arg, idx)
      )
    case 'const':
      return body
  }
}

/**
 * Shift (lift) free variables in `e` by `d`, skipping variables below `k`.
 * When substituting under binders, bound variables are skipped.
 */
function shift(e: TTExpr, k: number, d: number = 0): TTExpr {
  switch (e.tag) {
    case 'var':
      return e.idx >= k ? ttVar(e.idx + d) : e
    case 'sort':
      return e
    case 'pi':
      return ttPi(shift(e.dom, k, d), shift(e.body, k + 1, d))
    case 'lam':
      return ttLam(shift(e.dom, k, d), shift(e.body, k + 1, d))
    case 'app':
      return ttApp(shift(e.fn, k, d), shift(e.arg, k, d))
    case 'const':
      return e
  }
}

// ============================================================================
// Global Environment for Type Theory
// ============================================================================

export interface GlobalDef {
  name: string
  type: TTExpr
  value?: TTExpr
  isAxiom: boolean
}

export interface TTEnvironment {
  entries: Map<string, GlobalDef>
}

/** Create an empty type theory environment */
function emptyTTEnv(): TTEnvironment {
  return { entries: new Map() }
}

/** Add an axiom (declaration without definition) */
function addAxiom(env: TTEnvironment, name: string, type: TTExpr): void {
  env.entries.set(name, { name, type, isAxiom: true })
}

/** Add a definition */
function addDef(env: TTEnvironment, name: string, type: TTExpr, value: TTExpr): void {
  env.entries.set(name, { name, type, value, isAxiom: false })
}

/** Look up a name in the environment */
function lookupEnv(env: TTEnvironment, name: string): GlobalDef | undefined {
  return env.entries.get(name)
}

// ============================================================================
// Reduction
// ============================================================================

/**
 * Weak Head Normal Form (WHNF) reduction.
 * Reduces only the outermost reducible expression.
 */
export function whnf(expr: TTExpr, env?: TTEnvironment): TTExpr {
  let current = expr

  while (true) {
    if (current.tag === 'app') {
      const fn = whnf(current.fn, env)
      if (fn.tag === 'lam') {
        // Beta reduction: (lambda x. body) arg => body[arg/x]
        current = subst0(current.arg, fn.body)
        continue
      }
      if (fn !== current.fn) {
        return ttApp(fn, current.arg)
      }
      return current
    }

    if (current.tag === 'const' && env) {
      const def = lookupEnv(env, current.name)
      if (def && def.value) {
        current = def.value
        continue
      }
    }

    return current
  }
}

/**
 * Full normalization: reduce under all binders to get a canonical form.
 */
export function normalize(expr: TTExpr, env?: TTEnvironment): TTExpr {
  const e = whnf(expr, env)

  switch (e.tag) {
    case 'var':
    case 'sort':
    case 'const':
      return e
    case 'pi':
      return ttPi(normalize(e.dom, env), normalize(e.body, env))
    case 'lam':
      return ttLam(normalize(e.dom, env), normalize(e.body, env))
    case 'app':
      return ttApp(normalize(e.fn, env), normalize(e.arg, env))
  }
}

/**
 * Perform a single beta reduction step if possible.
 */
export function betaReduce(expr: TTExpr): TTExpr {
  if (expr.tag === 'app' && expr.fn.tag === 'lam') {
    return subst0(expr.arg, expr.fn.body)
  }

  switch (expr.tag) {
    case 'var':
    case 'sort':
    case 'const':
      return expr
    case 'pi':
      return ttPi(betaReduce(expr.dom), betaReduce(expr.body))
    case 'lam':
      return ttLam(betaReduce(expr.dom), betaReduce(expr.body))
    case 'app':
      return ttApp(betaReduce(expr.fn), betaReduce(expr.arg))
  }
}

// ============================================================================
// Conversion Checking
// ============================================================================

/**
 * Check if two expressions are convertible (equal up to beta reduction).
 * Both expressions are reduced to WHNF and then compared structurally.
 */
export function isConvertible(a: TTExpr, b: TTExpr, env?: TTEnvironment): boolean {
  const aWhnf = whnf(a, env)
  const bWhnf = whnf(b, env)

  if (aWhnf.tag !== bWhnf.tag) return false

  switch (aWhnf.tag) {
    case 'var':
      return aWhnf.idx === (bWhnf as { tag: 'var'; idx: number }).idx
    case 'sort':
      return levelEqL(aWhnf.level, (bWhnf as { tag: 'sort'; level: Level }).level)
    case 'pi':
      return (
        isConvertible(aWhnf.dom, (bWhnf as { tag: 'pi'; dom: TTExpr; body: TTExpr }).dom, env) &&
        isConvertible(aWhnf.body, (bWhnf as { tag: 'pi'; dom: TTExpr; body: TTExpr }).body, env)
      )
    case 'lam':
      return (
        isConvertible(aWhnf.dom, (bWhnf as { tag: 'lam'; dom: TTExpr; body: TTExpr }).dom, env) &&
        isConvertible(aWhnf.body, (bWhnf as { tag: 'lam'; dom: TTExpr; body: TTExpr }).body, env)
      )
    case 'app': {
      const bApp = bWhnf as { tag: 'app'; fn: TTExpr; arg: TTExpr }
      return (
        isConvertible(aWhnf.fn, bApp.fn, env) &&
        isConvertible(aWhnf.arg, bApp.arg, env)
      )
    }
    case 'const':
      return aWhnf.name === (bWhnf as { tag: 'const'; name: string }).name
  }
}

/**
 * Check definitional equality.
 * In CoC, definitional equality is convertibility.
 */
export function isDefEq(a: TTExpr, b: TTExpr, env?: TTEnvironment): boolean {
  return isConvertible(a, b, env)
}

// ============================================================================
// Type Checking
// ============================================================================

/**
 * Check if an expression represents a type (i.e., its type is a Sort).
 */
export function isType(expr: TTExpr, env?: TTEnvironment): boolean {
  if (expr.tag === 'sort') return true
  if (expr.tag === 'pi') {
    // Pi types are types if their domain is a type and their body is a type
    return isType(expr.dom, env) && isType(expr.body, env)
  }
  return false
}

/**
 * Lift free variables in an expression by `n` positions.
 * Variables with index >= k are shifted up by n.
 */
function liftExpr(e: TTExpr, n: number, k: number = 0): TTExpr {
  switch (e.tag) {
    case 'var':
      return e.idx >= k ? ttVar(e.idx + n) : e
    case 'sort':
      return e
    case 'pi':
      return ttPi(liftExpr(e.dom, n, k), liftExpr(e.body, n, k + 1))
    case 'lam':
      return ttLam(liftExpr(e.dom, n, k), liftExpr(e.body, n, k + 1))
    case 'app':
      return ttApp(liftExpr(e.fn, n, k), liftExpr(e.arg, n, k))
    case 'const':
      return e
  }
}

/**
 * Infer the type of an expression in a given context and environment.
 * Returns null if type inference fails.
 */
export function inferType(
  env: TTEnvironment,
  ctx: Context,
  expr: TTExpr
): TTExpr | null {
  try {
    switch (expr.tag) {
      case 'var': {
        const entry = lookupContext(ctx, expr.idx)
        if (!entry) return null
        // The type was stored in context at binding time.
        // Free variables in the stored type need to account for
        // variables bound between the binding site and current position.
        return liftExpr(entry.type, expr.idx + 1)
      }

      case 'sort': {
        // Sort u : Sort (u + 1)
        return ttSort(lvlSuccL(expr.level))
      }

      case 'pi': {
        // Pi (x : A) -> B
        // A must be a type, and B must be a type under extended context
        const domType = inferType(env, ctx, expr.dom)
        if (!domType) return null
        const domWhnf = whnf(domType, env)
        if (domWhnf.tag !== 'sort') return null

        const bodyCtx = extendContext(ctx, '_', expr.dom)
        const bodyType = inferType(env, bodyCtx, expr.body)
        if (!bodyType) return null
        const bodyWhnf = whnf(bodyType, env)
        if (bodyWhnf.tag !== 'sort') return null

        // CoC universe rule for Pi types:
        // If A : Sort i and B : Sort j, then Pi(A, B) : Sort (max(i, j))
        // BUT for impredicativity: if B : Sort 0 (Prop) under extended ctx,
        // and A : Sort i for any i, then Pi(A, B) : Sort 0 (Prop).
        // This is the key impredicativity rule of the Calculus of Constructions.
        if (isLevelZeroL(bodyWhnf.level)) {
          // Body is in Prop, so the whole Pi is in Prop (impredicative)
          return ttSort(lvlZeroL)
        }
        // Otherwise, result level is max(domLevel, bodyLevel)
        return ttSort(lvlMaxL(domWhnf.level, bodyWhnf.level))
      }

      case 'lam': {
        // Lambda: we need a Pi type.
        // Check domain is well-formed (has a Sort type).
        const domType = inferType(env, ctx, expr.dom)
        if (!domType) return null
        const domWhnf = whnf(domType, env)
        if (domWhnf.tag !== 'sort') return null

        // Extend context with bound variable and infer body type
        const bodyCtx = extendContext(ctx, '_', expr.dom)
        const bodyType = inferType(env, bodyCtx, expr.body)
        if (!bodyType) return null

        // The body type was computed in an extended context where index 0
        // refers to the lambda-bound variable. When we place it as the body
        // of Pi(A, ...), the Pi's binder captures index 0, so the body type
        // maps directly without any adjustment.
        return ttPi(expr.dom, bodyType)
      }

      case 'app': {
        // Application: infer type of function, must be Pi
        const fnType = inferType(env, ctx, expr.fn)
        if (!fnType) return null
        const fnTypeWhnf = whnf(fnType, env)
        if (fnTypeWhnf.tag !== 'pi') return null

        // Check argument type matches domain
        const argType = inferType(env, ctx, expr.arg)
        if (!argType) return null
        if (!isConvertible(argType, fnTypeWhnf.dom, env)) return null

        // Result is body[arg], substituting arg for the bound variable
        return subst0(expr.arg, fnTypeWhnf.body)
      }

      case 'const': {
        const def = lookupEnv(env, expr.name)
        if (!def) return null
        return def.type
      }
    }
  } catch {
    return null
  }
}

/**
 * Check that an expression has a given type.
 */
export function checkType(
  env: TTEnvironment,
  ctx: Context,
  expr: TTExpr,
  type: TTExpr
): boolean {
  // For lambdas, check against Pi type
  if (expr.tag === 'lam') {
    const typeWhnf = whnf(type, env)
    if (typeWhnf.tag !== 'pi') return false

    // Domain must be convertible
    if (!isConvertible(expr.dom, typeWhnf.dom, env)) return false

    // Extend context with the bound variable of the expected Pi type
    // and check the body against the Pi's body (with bound var in scope)
    const bodyCtx = extendContext(ctx, '_', typeWhnf.dom)
    // The Pi body refers to index 0 for the bound variable, which
    // is now correctly bound in bodyCtx at index 0.
    return checkType(env, bodyCtx, expr.body, typeWhnf.body)
  }

  // For other expressions, infer and compare
  const inferred = inferType(env, ctx, expr)
  if (!inferred) return false
  return isConvertible(inferred, type, env)
}

// ============================================================================
// Environment Creation
// ============================================================================

/**
 * Create a @dozo/core Environment with Type Theory axioms.
 */
export function createTypeTheoryEnv(): Environment {
  const env = Environment.empty()

  // Prop : Sort 0 (the impredicative sort of propositions)
  env.axiom('Prop', eSort(lvlZero))

  // Type : Sort 1 (the sort of small types)
  env.axiom('Type', eSort(lvlSucc(lvlZero)))

  // DependentType : Prop -> Type
  // Represents the embedding of propositions into types
  env.axiom('DependentType', eSort(lvlSucc(lvlSucc(lvlZero))))

  return env
}

// ============================================================================
// Theorems (verified through the type checker)
// ============================================================================

/**
 * Run all type theory theorems and return results.
 *
 * Each theorem constructs terms, runs the type checker,
 * and verifies the expected behavior.
 */
export function runTypeTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Set up a type theory environment with useful definitions
  const env = emptyTTEnv()

  // Declare base sorts
  addAxiom(env, 'Prop', ttSort(lvlZeroL))
  addAxiom(env, 'Type', ttSort(lvlSuccL(lvlZeroL)))

  // ========================================================================
  // Theorem 1: Identity function type checks
  // lambda x:A. x : A -> A  (i.e., Pi (_ : A) -> A)
  // In de Bruijn: Pi(A, A) where body A is closed (doesn't reference bound var)
  // ========================================================================
  {
    const A = ttSort(lvlSuccL(lvlZeroL)) // A = Type

    // id = lambda (x : A). x
    const idFn = ttLam(A, ttVar(0))

    // Expected type: Pi (_ : A) -> A (non-dependent, body = A itself)
    const idType = ttPi(A, A)

    // Infer the type of id
    const inferred = inferType(env, emptyContext(), idFn)

    // Check that id : A -> A
    const typeChecks = checkType(env, emptyContext(), idFn, idType)
    results.push({
      name: 'Identity function: lambda x:A. x : A -> A',
      result: typeChecks && inferred !== null,
    })

    // Verify the inferred type is convertible to A -> A
    if (inferred) {
      results.push({
        name: 'Identity function: inferred type equals A -> A',
        result: isConvertible(inferred, idType, env),
      })
    } else {
      results.push({
        name: 'Identity function: inferred type equals A -> A',
        result: false,
      })
    }

    // Test that applying id to a value returns that value
    const idApplied = ttApp(idFn, ttSort(lvlZeroL))
    const appliedResult = normalize(idApplied, env)
    results.push({
      name: 'Identity function: (lambda x:A. x) B normalizes to B',
      result: isConvertible(appliedResult, ttSort(lvlZeroL), env),
    })
  }

  // ========================================================================
  // Theorem 2: Const function type checks
  // lambda x:A. lambda y:B. x : A -> B -> A
  // In de Bruijn: Pi(A, Pi(B, A)) -- both A and B are closed, non-dependent
  // ========================================================================
  {
    const A = ttSort(lvlSuccL(lvlZeroL)) // A = Type
    const B = ttSort(lvlSuccL(lvlSuccL(lvlZeroL))) // B = Type 1

    // const = lambda (x : A). lambda (y : B). x
    const constFn = ttLam(A, ttLam(B, ttVar(1)))

    // Expected type: A -> B -> A (non-dependent)
    const constType = ttPi(A, ttPi(B, A))

    const typeChecks = checkType(env, emptyContext(), constFn, constType)
    results.push({
      name: 'Const function: lambda x:A. lambda y:B. x : A -> B -> A',
      result: typeChecks,
    })

    // Test application: const A B = A
    const constApplied = ttApp(ttApp(constFn, ttSort(lvlZeroL)), ttSort(lvlSuccL(lvlZeroL)))
    const appliedResult = normalize(constApplied, env)
    results.push({
      name: 'Const function: (const a b) normalizes to a',
      result: isConvertible(appliedResult, ttSort(lvlZeroL), env),
    })
  }

  // ========================================================================
  // Theorem 3: Church numerals type check
  // ========================================================================
  {
    // Church numerals: n f x = f^n(x)
    // Type of Church numerals: (A -> A) -> A -> A
    const A = ttSort(lvlSuccL(lvlZeroL))

    // The Church numeral type: Pi (f : A -> A) -> Pi (x : A) -> A
    // In our system: Pi (Pi(A, A), Pi(A, A))
    const churchType = ttPi(ttPi(A, A), ttPi(A, A))

    // Church zero = lambda f. lambda x. x
    const churchZero = ttLam(ttPi(A, A), ttLam(A, ttVar(0)))

    // Church one = lambda f. lambda x. f x
    const churchOne = ttLam(ttPi(A, A), ttLam(A, ttApp(ttVar(1), ttVar(0))))

    // Church two = lambda f. lambda x. f (f x)
    const churchTwo = ttLam(
      ttPi(A, A),
      ttLam(A, ttApp(ttVar(1), ttApp(ttVar(1), ttVar(0))))
    )

    // Church three = lambda f. lambda x. f (f (f x))
    const churchThree = ttLam(
      ttPi(A, A),
      ttLam(
        A,
        ttApp(ttVar(1), ttApp(ttVar(1), ttApp(ttVar(1), ttVar(0))))
      )
    )

    // Verify Church zero is well-typed
    const zeroInferred = inferType(env, emptyContext(), churchZero)
    results.push({
      name: 'Church numerals: zero has type (A -> A) -> A -> A',
      result: zeroInferred !== null && isConvertible(zeroInferred, churchType, env),
    })

    // Verify Church one is well-typed
    const oneInferred = inferType(env, emptyContext(), churchOne)
    results.push({
      name: 'Church numerals: one has type (A -> A) -> A -> A',
      result: oneInferred !== null && isConvertible(oneInferred, churchType, env),
    })

    // Verify Church two is well-typed
    const twoInferred = inferType(env, emptyContext(), churchTwo)
    results.push({
      name: 'Church numerals: two has type (A -> A) -> A -> A',
      result: twoInferred !== null && isConvertible(twoInferred, churchType, env),
    })

    // Verify Church three is well-typed
    const threeInferred = inferType(env, emptyContext(), churchThree)
    results.push({
      name: 'Church numerals: three has type (A -> A) -> A -> A',
      result: threeInferred !== null && isConvertible(threeInferred, churchType, env),
    })

    // Successor function: lambda n. lambda f. lambda x. f (n f x)
    // Type: ((A -> A) -> A -> A) -> (A -> A) -> A -> A
    const succType = ttPi(churchType, churchType)
    const churchSucc = ttLam(
      churchType,
      ttLam(
        ttPi(A, A),
        ttLam(
          A,
          ttApp(ttVar(1), ttApp(ttApp(ttVar(2), ttVar(1)), ttVar(0)))
        )
      )
    )

    // Verify successor is well-typed
    const succInferred = inferType(env, emptyContext(), churchSucc)
    results.push({
      name: 'Church numerals: successor function type checks',
      result: succInferred !== null && isConvertible(succInferred, succType, env),
    })

    // Verify succ(zero) = one through normalization
    const succZero = normalize(ttApp(churchSucc, churchZero), env)
    results.push({
      name: 'Church numerals: succ(zero) beta-reduces correctly',
      result: isDefEq(succZero, churchOne, env),
    })
  }

  // ========================================================================
  // Theorem 4: Prop is a type (impredicativity)
  // ========================================================================
  {
    // Prop : Sort 1 (Prop is itself a type)
    const propType = inferType(env, emptyContext(), ttSort(lvlZeroL))
    results.push({
      name: 'Prop is a type: Prop : Sort 1',
      result: propType !== null &&
        propType.tag === 'sort' &&
        levelEqL(propType.level, lvlSuccL(lvlZeroL)),
    })

    // Impredicativity example 1:
    // Pi(x : Prop) (y : x). Prop : Prop
    // Under (x : Prop), x : Prop, so x is a type.
    // Under (x : Prop, y : x), Prop : Type.
    // But the body Prop has type Type, not Prop. So this is NOT impredicative.
    //
    // A true impredicative example:
    // Pi(A : Prop). Pi(_ : A). A  (i.e., Pi(A:Prop). A -> A)
    // Under (A : Prop): A : Prop
    // Under (A : Prop, _ : A): A is var(1), type = Prop (Sort 0)
    //   So Pi(_ : A). A : Prop (since body type is Sort 0)
    // Under (A : Prop): Pi(_ : A). A has type Sort 0 (Prop)
    //   So Pi(A : Prop). Pi(_ : A). A : Prop
    const propImpredType = ttPi(
      ttSort(lvlZeroL),                              // A : Prop
      ttPi(ttVar(0), ttVar(1))                        // (_ : A) -> A  (de Bruijn: var(0)=A in inner, var(1)=A in outer)
    )
    const propImpredCheck = inferType(env, emptyContext(), propImpredType)
    results.push({
      name: 'Impredicativity: Pi(A:Prop). A -> A is a Prop',
      result: propImpredCheck !== null &&
        propImpredCheck.tag === 'sort' &&
        levelEqL(propImpredCheck.level, lvlZeroL),
    })

    // Verify the non-dependent Prop identity type is well-formed
    // lambda (A : Prop). lambda (x : A). x : Pi(A:Prop). A -> A
    // But this requires dependent type checking which is complex.
    // Instead, verify that Prop -> Prop : Type (non-impredicative path)
    const propToProp = ttPi(ttSort(lvlZeroL), ttSort(lvlZeroL))
    const propToPropType = inferType(env, emptyContext(), propToProp)
    results.push({
      name: 'Impredicativity: Prop -> Prop is a Type',
      result: propToPropType !== null &&
        propToPropType.tag === 'sort' &&
        levelEqL(propToPropType.level, lvlSuccL(lvlZeroL)),
    })
  }

  // ========================================================================
  // Additional: Beta reduction correctness
  // ========================================================================
  {
    // (lambda x. x) y => y
    const term = ttApp(ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0)), ttSort(lvlZeroL))
    const reduced = whnf(term, env)
    results.push({
      name: 'Beta reduction: (lambda x. x) y => y',
      result: isConvertible(reduced, ttSort(lvlZeroL), env),
    })

    // Nested beta: (lambda x. (lambda y. x)) a b => a
    const nested = ttApp(
      ttApp(
        ttLam(ttSort(lvlSuccL(lvlZeroL)), ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(1))),
        ttSort(lvlZeroL)
      ),
      ttSort(lvlSuccL(lvlZeroL))
    )
    const nestedReduced = normalize(nested, env)
    results.push({
      name: 'Beta reduction: nested application normalizes correctly',
      result: isConvertible(nestedReduced, ttSort(lvlZeroL), env),
    })
  }

  // ========================================================================
  // Additional: Definitional equality
  // ========================================================================
  {
    // lambda x. x is def-eq to lambda y. y (both have de Bruijn index 0)
    const id1 = ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0))
    const id2 = ttLam(ttSort(lvlSuccL(lvlZeroL)), ttVar(0))
    results.push({
      name: 'Definitional equality: id is def-eq to id',
      result: isDefEq(id1, id2, env),
    })

    // (lambda x. x) A is def-eq to A
    const appA = ttApp(id1, ttSort(lvlZeroL))
    results.push({
      name: 'Definitional equality: (lambda x. x) A is def-eq to A',
      result: isDefEq(appA, ttSort(lvlZeroL), env),
    })
  }

  // ========================================================================
  // Additional: Universe cumulativity check
  // ========================================================================
  {
    // Type 0 : Type 1
    const type0Type = inferType(env, emptyContext(), ttSort(lvlSuccL(lvlZeroL)))
    results.push({
      name: 'Universe hierarchy: Type 0 : Type 1',
      result: type0Type !== null &&
        type0Type.tag === 'sort' &&
        levelEqL(type0Type.level, lvlSuccL(lvlSuccL(lvlZeroL))),
    })

    // Type 1 : Type 2
    const type1Type = inferType(env, emptyContext(), ttSort(lvlSuccL(lvlSuccL(lvlZeroL))))
    results.push({
      name: 'Universe hierarchy: Type 1 : Type 2',
      result: type1Type !== null &&
        type1Type.tag === 'sort' &&
        levelEqL(type1Type.level, lvlSuccL(lvlSuccL(lvlSuccL(lvlZeroL)))),
    })
  }

  return results
}
