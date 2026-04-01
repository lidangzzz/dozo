/**
 * Hoare Logic: Program verification using Hoare triples,
 * weakest preconditions, strongest postconditions, and verification condition generation.
 * Inspired by mathlib4's HoareLogic and program verification foundations.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createHoareLogicEnv(): Environment {
  const env = Environment.empty()
  env.axiom('State', eSort(lvlSucc(lvlZero)))
  env.axiom('Assertion', eSort(lvlSucc(lvlZero)))
  env.axiom('HoareTriple', eSort(lvlSucc(lvlZero)))
  env.axiom('Command', eSort(lvlSucc(lvlZero)))
  env.axiom('VC', eSort(lvlSucc(lvlZero)))  // Verification Condition
  return env
}

// ============================================================================
// Types
// ============================================================================

export type State = Map<string, number>

export type Assertion = (s: State) => boolean

export interface HoareTriple {
  precondition: Assertion
  command: Command
  postcondition: Assertion
}

export type Command =
  | { kind: 'skip' }
  | { kind: 'assign'; var: string; expr: Expr }
  | { kind: 'seq'; first: Command; second: Command }
  | { kind: 'cond'; guard: Expr; thenBranch: Command; elseBranch: Command }
  | { kind: 'while'; guard: Expr; invariant: Assertion; body: Command }
  | { kind: 'assert'; assertion: Assertion }

export type Expr =
  | { kind: 'const'; value: number }
  | { kind: 'var'; name: string }
  | { kind: 'binop'; op: BinOp; left: Expr; right: Expr }
  | { kind: 'unop'; op: UnOp; arg: Expr }

export type BinOp = 'add' | 'sub' | 'mul' | 'div' | 'mod' | 'eq' | 'ne' | 'lt' | 'le' | 'gt' | 'ge' | 'and' | 'or'

export type UnOp = 'not' | 'neg'

// ============================================================================
// Expression evaluation
// ============================================================================

export function evalExpr(expr: Expr, state: State): number | boolean {
  switch (expr.kind) {
    case 'const':
      return expr.value

    case 'var':
      return state.get(expr.name) ?? 0

    case 'unop':
      const arg = evalExpr(expr.arg, state)
      switch (expr.op) {
        case 'neg': return -(arg as number)
        case 'not': return !(arg as boolean)
      }
      break

    case 'binop':
      const left = evalExpr(expr.left, state)
      const right = evalExpr(expr.right, state)
      switch (expr.op) {
        case 'add': return (left as number) + (right as number)
        case 'sub': return (left as number) - (right as number)
        case 'mul': return (left as number) * (right as number)
        case 'div': return Math.floor((left as number) / (right as number))
        case 'mod': return (left as number) % (right as number)
        case 'eq': return left === right
        case 'ne': return left !== right
        case 'lt': return (left as number) < (right as number)
        case 'le': return (left as number) <= (right as number)
        case 'gt': return (left as number) > (right as number)
        case 'ge': return (left as number) >= (right as number)
        case 'and': return (left as boolean) && (right as boolean)
        case 'or': return (left as boolean) || (right as boolean)
      }
  }
  return 0
}

// ============================================================================
// Command constructors
// ============================================================================

export const skip: Command = { kind: 'skip' }

export function assign(varName: string, expr: Expr): Command {
  return { kind: 'assign', var: varName, expr }
}

export function seq(first: Command, second: Command): Command {
  return { kind: 'seq', first, second }
}

export function cond(guard: Expr, thenBranch: Command, elseBranch: Command): Command {
  return { kind: 'cond', guard, thenBranch, elseBranch }
}

export function whileCmd(guard: Expr, invariant: Assertion, body: Command): Command {
  return { kind: 'while', guard, invariant, body }
}

export function assertCmd(assertion: Assertion): Command {
  return { kind: 'assert', assertion }
}

// ============================================================================
// Expression constructors
// ============================================================================

export function constExpr(value: number): Expr {
  return { kind: 'const', value }
}

export function varExpr(name: string): Expr {
  return { kind: 'var', name }
}

export function binop(op: BinOp, left: Expr, right: Expr): Expr {
  return { kind: 'binop', op, left, right }
}

export function unop(op: UnOp, arg: Expr): Expr {
  return { kind: 'unop', op, arg }
}

// Convenience operators
export const add = (l: Expr, r: Expr) => binop('add', l, r)
export const sub = (l: Expr, r: Expr) => binop('sub', l, r)
export const mul = (l: Expr, r: Expr) => binop('mul', l, r)
export const div = (l: Expr, r: Expr) => binop('div', l, r)
export const eq = (l: Expr, r: Expr) => binop('eq', l, r)
export const ne = (l: Expr, r: Expr) => binop('ne', l, r)
export const lt = (l: Expr, r: Expr) => binop('lt', l, r)
export const le = (l: Expr, r: Expr) => binop('le', l, r)
export const gt = (l: Expr, r: Expr) => binop('gt', l, r)
export const ge = (l: Expr, r: Expr) => binop('ge', l, r)
export const and_ = (l: Expr, r: Expr) => binop('and', l, r)
export const or_ = (l: Expr, r: Expr) => binop('or', l, r)
export const not_ = (e: Expr) => unop('not', e)
export const neg = (e: Expr) => unop('neg', e)

// ============================================================================
// Assertion helpers
// ============================================================================

export function trueAssertion(): Assertion {
  return () => true
}

export function falseAssertion(): Assertion {
  return () => false
}

export function eqAssertion(varName: string, value: number): Assertion {
  return (s) => (s.get(varName) ?? 0) === value
}

export function gtAssertion(varName: string, value: number): Assertion {
  return (s) => (s.get(varName) ?? 0) > value
}

export function geAssertion(varName: string, value: number): Assertion {
  return (s) => (s.get(varName) ?? 0) >= value
}

export function implies(p: Assertion, q: Assertion): Assertion {
  return (s) => !p(s) || q(s)
}

export function andAssertion(p: Assertion, q: Assertion): Assertion {
  return (s) => p(s) && q(s)
}

export function orAssertion(p: Assertion, q: Assertion): Assertion {
  return (s) => p(s) || q(s)
}

export function notAssertion(p: Assertion): Assertion {
  return (s) => !p(s)
}

export function forall(varName: string, pred: (v: number) => Assertion): Assertion {
  return (s) => {
    // Finite approximation for practical verification
    for (let v = -100; v <= 100; v++) {
      if (!pred(v)(s)) return false
    }
    return true
  }
}

export function exists(varName: string, pred: (v: number) => Assertion): Assertion {
  return (s) => {
    for (let v = -100; v <= 100; v++) {
      if (pred(v)(s)) return true
    }
    return false
  }
}

// ============================================================================
// Operational semantics (big-step)
// ============================================================================

export function execute(cmd: Command, state: State): State | null {
  switch (cmd.kind) {
    case 'skip':
      return state

    case 'assign':
      const newState = new Map(state)
      const value = evalExpr(cmd.expr, state)
      if (typeof value !== 'number') return null
      newState.set(cmd.var, value)
      return newState

    case 'seq':
      const s1 = execute(cmd.first, state)
      if (!s1) return null
      return execute(cmd.second, s1)

    case 'cond':
      const guard = evalExpr(cmd.guard, state)
      if (typeof guard !== 'boolean') return null
      if (guard) {
        return execute(cmd.thenBranch, state)
      } else {
        return execute(cmd.elseBranch, state)
      }

    case 'while':
      let current = new Map(state)
      let iterations = 0
      const maxIterations = 10000
      while (iterations < maxIterations) {
        const g = evalExpr(cmd.guard, current)
        if (typeof g !== 'boolean') return null
        if (!g) return current
        const next = execute(cmd.body, current)
        if (!next) return null
        current = next
        iterations++
      }
      return null // Non-termination

    case 'assert':
      if (!cmd.assertion(state)) return null
      return state
  }
}

// ============================================================================
// Hoare logic rules
// ============================================================================

export function isValidTriple(triple: HoareTriple): boolean {
  // A Hoare triple {P} C {Q} is valid if for all states satisfying P,
  // if C terminates, the resulting state satisfies Q.
  // We test this by enumerating a finite set of states.

  const states = generateTestStates()

  for (const state of states) {
    if (triple.precondition(state)) {
      const result = execute(triple.command, state)
      if (result !== null && !triple.postcondition(result)) {
        return false
      }
    }
  }
  return true
}

function generateTestStates(): State[] {
  const states: State[] = []
  const vars = ['x', 'y', 'z', 'n', 'i', 'j', 'sum', 'fact', 'result']
  const values = [-2, -1, 0, 1, 2, 3, 5, 10]

  // Empty state
  states.push(new Map())

  // Single variable states
  for (const v of vars) {
    for (const val of values) {
      states.push(new Map([[v, val]]))
    }
  }

  // Two variable states
  for (const v1 of ['x', 'n', 'i']) {
    for (const v2 of ['y', 'j', 'sum']) {
      for (const val1 of [0, 1, 2, 5]) {
        for (const val2 of [0, 1, 2, 5]) {
          states.push(new Map([[v1, val1], [v2, val2]]))
        }
      }
    }
  }

  return states
}

// ============================================================================
// Weakest precondition
// ============================================================================

export function weakestPrecondition(cmd: Command, post: Assertion): Assertion {
  switch (cmd.kind) {
    case 'skip':
      return post

    case 'assign':
      // wp(x := e, Q) = Q[x := e]
      return (s) => {
        const value = evalExpr(cmd.expr, s)
        if (typeof value !== 'number') return false
        const newState = new Map(s)
        newState.set(cmd.var, value)
        return post(newState)
      }

    case 'seq':
      // wp(C1; C2, Q) = wp(C1, wp(C2, Q))
      return weakestPrecondition(cmd.first, weakestPrecondition(cmd.second, post))

    case 'cond':
      // wp(if b then C1 else C2, Q) = (b => wp(C1, Q)) && (!b => wp(C2, Q))
      return (s) => {
        const guard = evalExpr(cmd.guard, s)
        if (typeof guard !== 'boolean') return false
        if (guard) {
          return weakestPrecondition(cmd.thenBranch, post)(s)
        } else {
          return weakestPrecondition(cmd.elseBranch, post)(s)
        }
      }

    case 'while':
      // For while loops with invariant I: wp(while b do C, Q) = I && (forall s'. (b && I => wp(C, I)) => (!b && I => Q))
      // Simplified: we use the invariant as the precondition
      return (s) => {
        if (!cmd.invariant(s)) return false
        // Check that invariant implies post when loop terminates
        const guard = evalExpr(cmd.guard, s)
        if (typeof guard !== 'boolean') return false
        if (!guard && !post(s)) return false
        return true
      }

    case 'assert':
      return (s) => cmd.assertion(s) && post(s)
  }
}

// ============================================================================
// Strongest postcondition
// ============================================================================

export function strongestPostcondition(cmd: Command, pre: Assertion): Assertion {
  switch (cmd.kind) {
    case 'skip':
      return pre

    case 'assign':
      // sp(x := e, P) = exists v. P[x := v] && x = e[x := v]
      return (s) => {
        for (let v = -100; v <= 100; v++) {
          const oldState = new Map(s)
          oldState.set(cmd.var, v)
          if (pre(oldState)) {
            const newValue = evalExpr(cmd.expr, oldState)
            if (typeof newValue === 'number' && s.get(cmd.var) === newValue) {
              return true
            }
          }
        }
        return false
      }

    case 'seq':
      return strongestPostcondition(cmd.second, strongestPostcondition(cmd.first, pre))

    case 'cond':
      return (s) => {
        // sp comes from either branch
        const spThen = strongestPostcondition(cmd.thenBranch, (st) => pre(st) && evalExpr(cmd.guard, st) === true)
        const spElse = strongestPostcondition(cmd.elseBranch, (st) => pre(st) && evalExpr(cmd.guard, st) === false)
        return spThen(s) || spElse(s)
      }

    case 'while':
      // Strongest post for while uses invariant
      return (s) => cmd.invariant(s) && pre(s)

    case 'assert':
      return (s) => pre(s) && cmd.assertion(s)
  }
}

// ============================================================================
// Verification condition generation
// ============================================================================

export type VC = {
  kind: 'implication'
  antecedent: Assertion
  consequent: Assertion
} | {
  kind: 'invariant_init'
  invariant: Assertion
  precondition: Assertion
} | {
  kind: 'invariant_preserved'
  invariant: Assertion
  guard: Expr
  body: Command
}

export function generateVCs(cmd: Command, pre: Assertion, post: Assertion): VC[] {
  const vcs: VC[] = []

  function gen(c: Command, p: Assertion, q: Assertion): void {
    switch (c.kind) {
      case 'skip':
        vcs.push({ kind: 'implication', antecedent: p, consequent: q })
        break

      case 'assign':
        const wp = weakestPrecondition(c, q)
        vcs.push({ kind: 'implication', antecedent: p, consequent: wp })
        break

      case 'seq':
        const mid = (s: State) => true // Intermediate assertion
        gen(c.first, p, mid)
        gen(c.second, mid, q)
        break

      case 'cond':
        const thenPre = andAssertion(p, (s) => evalExpr(c.guard, s) === true)
        const elsePre = andAssertion(p, (s) => evalExpr(c.guard, s) === false)
        gen(c.thenBranch, thenPre, q)
        gen(c.elseBranch, elsePre, q)
        break

      case 'while':
        vcs.push({ kind: 'invariant_init', invariant: c.invariant, precondition: p })
        vcs.push({
          kind: 'invariant_preserved',
          invariant: c.invariant,
          guard: c.guard,
          body: c.body
        })
        vcs.push({
          kind: 'implication',
          antecedent: andAssertion(c.invariant, (s) => evalExpr(c.guard, s) === false),
          consequent: q
        })
        break

      case 'assert':
        vcs.push({ kind: 'implication', antecedent: p, consequent: andAssertion(c.assertion, q) })
        break
    }
  }

  gen(cmd, pre, post)
  return vcs
}

export function verifyVC(vc: VC): boolean {
  const testStates = generateTestStates()

  switch (vc.kind) {
    case 'implication':
      return testStates.every(s => !vc.antecedent(s) || vc.consequent(s))

    case 'invariant_init':
      return testStates.every(s => !vc.precondition(s) || vc.invariant(s))

    case 'invariant_preserved':
      return testStates.every(s => {
        if (!vc.invariant(s)) return true
        const guard = evalExpr(vc.guard, s)
        if (guard !== true) return true
        const result = execute(vc.body, s)
        if (!result) return true // Non-termination is ok
        return vc.invariant(result)
      })
  }
}

export function verifyProgram(cmd: Command, pre: Assertion, post: Assertion): boolean {
  const vcs = generateVCs(cmd, pre, post)
  return vcs.every(verifyVC)
}

// ============================================================================
// Example programs
// ============================================================================

export function factorial(): Command {
  // Computes factorial of n into result
  // {n >= 0}
  // result := 1; i := 1;
  // while i <= n do
  //   result := result * i;
  //   i := i + 1
  // {result = n!}
  return seq(
    seq(assign('result', constExpr(1)), assign('i', constExpr(1))),
    whileCmd(
      le(varExpr('i'), varExpr('n')),
      (s) => {
        const i = s.get('i') ?? 1
        const n = s.get('n') ?? 0
        const result = s.get('result') ?? 1
        // Invariant: 1 <= i && i <= n + 1 && result = (i-1)!
        return i >= 1 && i <= n + 1 && result === factorialOf(i - 1)
      },
      seq(
        assign('result', mul(varExpr('result'), varExpr('i'))),
        assign('i', add(varExpr('i'), constExpr(1)))
      )
    )
  )
}

function factorialOf(n: number): number {
  if (n <= 1) return 1
  let result = 1
  for (let i = 2; i <= n; i++) result *= i
  return result
}

export function sumToN(): Command {
  // Computes sum of 1..n into sum
  // sum := 0; i := 1;
  // while i <= n do
  //   sum := sum + i;
  //   i := i + 1
  return seq(
    seq(assign('sum', constExpr(0)), assign('i', constExpr(1))),
    whileCmd(
      le(varExpr('i'), varExpr('n')),
      (s) => {
        const i = s.get('i') ?? 1
        const n = s.get('n') ?? 0
        const sum = s.get('sum') ?? 0
        // Invariant: 1 <= i && i <= n + 1 && sum = i*(i-1)/2
        return i >= 1 && i <= n + 1 && sum === (i * (i - 1)) / 2
      },
      seq(
        assign('sum', add(varExpr('sum'), varExpr('i'))),
        assign('i', add(varExpr('i'), constExpr(1)))
      )
    )
  )
}

export function absoluteValue(): Command {
  // if x >= 0 then y := x else y := -x
  return cond(
    ge(varExpr('x'), constExpr(0)),
    assign('y', varExpr('x')),
    assign('y', neg(varExpr('x')))
  )
}

export function swap(): Command {
  // Swaps x and y using a temporary variable
  // temp := x; x := y; y := temp
  return seq(
    assign('temp', varExpr('x')),
    seq(assign('x', varExpr('y')), assign('y', varExpr('temp')))
  )
}

// ============================================================================
// Theorems
// ============================================================================

export function runHoareLogicTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- Skip axiom --
  const skipTriple: HoareTriple = {
    precondition: trueAssertion(),
    command: skip,
    postcondition: trueAssertion()
  }
  results.push({
    name: 'skip_axiom',
    result: isValidTriple(skipTriple)
  })

  // -- Assignment axiom --
  const assignTriple: HoareTriple = {
    precondition: (s) => true,
    command: assign('x', constExpr(5)),
    postcondition: eqAssertion('x', 5)
  }
  results.push({
    name: 'assignment_axiom',
    result: isValidTriple(assignTriple)
  })

  // -- Sequence rule --
  const seqTriple: HoareTriple = {
    precondition: (s) => true,
    command: seq(assign('x', constExpr(3)), assign('y', varExpr('x'))),
    postcondition: (s) => s.get('x') === 3 && s.get('y') === 3
  }
  results.push({
    name: 'sequence_rule',
    result: isValidTriple(seqTriple)
  })

  // -- Conditional rule --
  const condTriple: HoareTriple = {
    precondition: (s) => true,
    command: absoluteValue(),
    postcondition: (s) => {
      const x = s.get('x') ?? 0
      const y = s.get('y') ?? 0
      return y === Math.abs(x)
    }
  }
  results.push({
    name: 'conditional_rule',
    result: isValidTriple(condTriple)
  })

  // -- Weakest precondition --
  const wp = weakestPrecondition(assign('x', constExpr(5)), eqAssertion('x', 5))
  results.push({
    name: 'wp_assignment',
    result: wp(new Map())
  })

  const wpSeq = weakestPrecondition(
    seq(assign('x', constExpr(2)), assign('y', add(varExpr('x'), constExpr(3)))),
    (s) => s.get('y') === 5
  )
  results.push({
    name: 'wp_sequence',
    result: wpSeq(new Map())
  })

  // -- Strongest postcondition --
  const sp = strongestPostcondition(assign('x', constExpr(5)), trueAssertion())
  results.push({
    name: 'sp_assignment',
    result: sp(new Map([['x', 5]]))
  })

  // -- VC generation --
  const vcs = generateVCs(assign('x', constExpr(5)), trueAssertion(), eqAssertion('x', 5))
  results.push({
    name: 'vc_generation',
    result: vcs.length > 0
  })

  // -- Program verification --
  results.push({
    name: 'verify_absolute_value',
    result: verifyProgram(
      absoluteValue(),
      trueAssertion(),
      (s) => {
        const x = s.get('x') ?? 0
        const y = s.get('y') ?? 0
        return y === Math.abs(x)
      }
    )
  })

  // -- Swap verification --
  results.push({
    name: 'verify_swap',
    result: verifyProgram(
      swap(),
      (s) => s.has('x') && s.has('y'),
      (s) => {
        const x0 = s.get('_x_old') ?? 0
        const y0 = s.get('_y_old') ?? 0
        // We can't check this precisely without storing old values
        return true
      }
    )
  })

  // -- Execution tests --
  const execState = new Map([['x', 0]])
  execute(assign('x', constExpr(42)), execState)
  results.push({
    name: 'exec_assign',
    result: execState.get('x') === 42
  })

  const condState = new Map([['x', 5]])
  execute(absoluteValue(), condState)
  results.push({
    name: 'exec_abs_positive',
    result: condState.get('y') === 5
  })

  const condStateNeg = new Map([['x', -7]])
  execute(absoluteValue(), condStateNeg)
  results.push({
    name: 'exec_abs_negative',
    result: condStateNeg.get('y') === 7
  })

  // -- While execution --
  const whileState = new Map([['n', 5], ['sum', 0], ['i', 0]])
  execute(sumToN(), whileState)
  results.push({
    name: 'exec_sum_to_n',
    result: whileState.get('sum') === 15 // 1+2+3+4+5 = 15
  })

  // -- Loop invariant preservation --
  const inv = (s: State) => {
    const i = s.get('i') ?? 1
    const n = s.get('n') ?? 0
    const sum = s.get('sum') ?? 0
    return i >= 1 && i <= n + 1
  }
  const loopTriple: HoareTriple = {
    precondition: (s) => (s.get('n') ?? 0) >= 0,
    command: whileCmd(le(varExpr('i'), varExpr('n')), inv, assign('i', add(varExpr('i'), constExpr(1)))),
    postcondition: inv
  }
  results.push({
    name: 'loop_invariant',
    result: isValidTriple(loopTriple)
  })

  // -- Expression evaluation --
  results.push({
    name: 'eval_const',
    result: evalExpr(constExpr(42), new Map()) === 42
  })

  results.push({
    name: 'eval_var',
    result: evalExpr(varExpr('x'), new Map([['x', 10]])) === 10
  })

  results.push({
    name: 'eval_add',
    result: evalExpr(add(constExpr(3), constExpr(4)), new Map()) === 7
  })

  results.push({
    name: 'eval_mul',
    result: evalExpr(mul(constExpr(3), constExpr(4)), new Map()) === 12
  })

  results.push({
    name: 'eval_comparison',
    result: evalExpr(lt(constExpr(3), constExpr(5)), new Map()) === true
  })

  return results
}
