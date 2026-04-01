/**
 * Recursion Theory: primitive recursive, partial recursive, and mu-recursive functions
 * Inspired by mathlib4's Computability.Primrec, Computability.Partrec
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

export function createRecursionTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Primrec', eSort(lvlSucc(lvlZero)))
  env.axiom('Partrec', eSort(lvlSucc(lvlZero)))
  env.axiom('TuringMachine', eSort(lvlSucc(lvlZero)))
  env.axiom('HaltingProblem', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Primitive Recursive Functions
// ============================================================================

export type PrimrecFn = (args: number[]) => number

// Zero function: Z() = 0
export const zero: PrimrecFn = () => 0

// Successor function: S(n) = n + 1
export const succ: PrimrecFn = (args) => (args[0] ?? 0) + 1

// Projection function: P_k^n(x_1, ..., x_n) = x_k
export function proj(k: number, n: number): PrimrecFn {
  return (args) => {
    if (args.length !== n) throw new Error(`Projection P_${k}^${n} expects ${n} args, got ${args.length}`)
    return args[k - 1] ?? 0
  }
}

// Composition: Cn(f, g_1, ..., g_m)(x) = f(g_1(x), ..., g_m(x))
export function compose(f: PrimrecFn, ...gs: PrimrecFn[]): PrimrecFn {
  return (args) => {
    const innerArgs = gs.map(g => g(args))
    return f(innerArgs)
  }
}

// Primitive recursion: Prec(f, g)(0, y) = f(y), Prec(f, g)(x+1, y) = g(x, Prec(f, g)(x, y), y)
export function primRec(base: PrimrecFn, step: PrimrecFn): PrimrecFn {
  const memo = new Map<string, number>()
  const rec: PrimrecFn = (args) => {
    const x = args[0]
    const rest = args.slice(1)
    const key = JSON.stringify(args)
    if (memo.has(key)) return memo.get(key)!

    let result: number
    if (x === 0) {
      result = base(rest)
    } else {
      const prevValue = rec([x - 1, ...rest])
      result = step([x - 1, prevValue, ...rest])
    }
    memo.set(key, result)
    return result
  }
  return rec
}

// ============================================================================
// Common Primitive Recursive Functions
// ============================================================================

// Addition: add(x, y) = x + y
export const add: PrimrecFn = primRec(proj(1, 1), compose(succ, proj(2, 3)))

// Multiplication: mul(x, y) = x * y
export const mul: PrimrecFn = primRec(zero, compose(add, proj(2, 3), proj(3, 3)))

// Exponentiation: pow(base, exp) = base^exp
export const power: PrimrecFn = primRec(
  compose(succ, zero),
  compose(mul, proj(3, 3), proj(2, 3))
)

// Predecessor: pred(x) = x - 1 (with 0 -> 0)
export const pred: PrimrecFn = primRec(zero, proj(1, 2))

// Monus (bounded subtraction): sub(x, y) = max(0, x - y)
export const monus: PrimrecFn = primRec(proj(1, 1), compose(pred, proj(2, 3)))

// Sign function: sign(x) = 1 if x > 0 else 0
export const sign: PrimrecFn = primRec(zero, compose(succ, zero))

// IsZero: isZero(x) = 1 if x = 0 else 0
export const isZero: PrimrecFn = compose(pred, compose(succ, sign))

// Factorial: fact(n) = n!
export const factorial: PrimrecFn = primRec(
  compose(succ, zero),
  compose(mul, compose(succ, proj(1, 2)), proj(2, 2))
)

// Maximum: max(x, y)
export const maxfn: PrimrecFn = compose(
  compose(add, proj(1, 2), monus),
  add
)

// Minimum: min(x, y)
export const minfn: PrimrecFn = compose(
  monus,
  compose(add, proj(1, 2), proj(2, 2))
)

// ============================================================================
// Ackermann Function (not primitive recursive)
// ============================================================================

export function ackermann(m: number, n: number): number {
  if (m === 0) return n + 1
  if (n === 0) return ackermann(m - 1, 1)
  return ackermann(m - 1, ackermann(m, n - 1))
}

// ============================================================================
// Partial Recursive Functions
// ============================================================================

export type PartrecResult = { hasValue: boolean; value: number }

export type PartrecFn = (args: number[]) => PartrecResult

// Partial recursive minus: x - y (undefined if y > x)
export const partialSub: PartrecFn = (args) => {
  const [x, y] = args
  if (y > x) return { hasValue: false, value: 0 }
  return { hasValue: true, value: x - y }
}

// Partial division: x / y (undefined if y = 0)
export const partialDiv: PartrecFn = (args) => {
  const [x, y] = args
  if (y === 0) return { hasValue: false, value: 0 }
  return { hasValue: true, value: Math.floor(x / y) }
}

// Mu-operator: find least y such that f(y, x) = 0
export function muOperator(f: (y: number, args: number[]) => number, args: number[], maxSearch: number = 1000): PartrecResult {
  for (let y = 0; y <= maxSearch; y++) {
    if (f(y, args) === 0) {
      return { hasValue: true, value: y }
    }
  }
  return { hasValue: false, value: 0 }
}

// ============================================================================
// Encoding / Decodability
// ============================================================================

export type Encodable<T> = {
  encode: (value: T) => number
  decode: (code: number) => T
}

export const natEncodable: Encodable<number> = {
  encode: (n: number) => n + 1,
  decode: (code: number) => code - 1,
}

export const boolEncodable: Encodable<boolean> = {
  encode: (b: boolean) => b ? 1 : 0,
  decode: (code: number) => code === 1,
}

// Pair encoding using Cantor pairing function: pi(a, b) = (a + b)(a + b + 1)/2 + b
export const pairEncodable: Encodable<[number, number]> = {
  encode: (pair: [number, number]) => {
    const [a, b] = pair
    const sum = a + b
    return (sum * (sum + 1)) / 2 + b
  },
  decode: (code: number): [number, number] => {
    // Inverse Cantor pairing
    const w = Math.floor((Math.sqrt(8 * code + 1) - 1) / 2)
    const t = (w * (w + 1)) / 2
    const b = code - t
    const a = w - b
    return [a, b]
  },
}

// List encoding using prime factorization
export const listEncodable: Encodable<number[]> = {
  encode: (ns: number[]) => {
    // Encode list using Gödel numbering: product of p_i^(a_i + 1)
    const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    let result = 1
    for (let i = 0; i < ns.length; i++) {
      const prime = primes[i % primes.length]
      result *= Math.pow(prime, ns[i] + 1)
    }
    return result
  },
  decode: (code: number): number[] => {
    if (code === 1) return []
    const primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    const result: number[] = []
    let remaining = code
    for (const prime of primes) {
      if (remaining === 1) break
      let exponent = 0
      while (remaining % prime === 0) {
        remaining /= prime
        exponent++
      }
      if (exponent > 0) {
        result.push(exponent - 1)
      }
    }
    return result
  },
}

// ============================================================================
// Turing Machine (simplified)
// ============================================================================

export interface TuringMachine {
  states: Set<number>
  tape: Map<number, number>
  head: number
  state: number
  transitions: Map<string, { write: number; move: number; nextState: number }>
  acceptState: number
  rejectState: number
  blankSymbol: number
}

export function createTM(
  transitions: Array<{ state: number; read: number; write: number; move: number; nextState: number }>,
  acceptState: number = 1,
  rejectState: number = -1,
  blankSymbol: number = 0
): TuringMachine {
  const states = new Set<number>()
  const transMap = new Map<string, { write: number; move: number; nextState: number }>()

  for (const t of transitions) {
    states.add(t.state)
    states.add(t.nextState)
    transMap.set(`${t.state},${t.read}`, { write: t.write, move: t.move, nextState: t.nextState })
  }

  return {
    states,
    tape: new Map(),
    head: 0,
    state: 0,
    transitions: transMap,
    acceptState,
    rejectState,
    blankSymbol,
  }
}

export function stepTM(tm: TuringMachine): boolean {
  if (tm.state === tm.acceptState || tm.state === tm.rejectState) return false

  const symbol = tm.tape.get(tm.head) ?? tm.blankSymbol
  const trans = tm.transitions.get(`${tm.state},${symbol}`)

  if (!trans) {
    tm.state = tm.rejectState
    return false
  }

  tm.tape.set(tm.head, trans.write)
  tm.head += trans.move
  tm.state = trans.nextState
  return true
}

export function runTM(tm: TuringMachine, input: number[], maxSteps: number = 10000): { accepted: boolean; steps: number } {
  // Initialize tape with input
  for (let i = 0; i < input.length; i++) {
    tm.tape.set(i, input[i])
  }

  let steps = 0
  while (steps < maxSteps && stepTM(tm)) {
    steps++
  }

  return { accepted: tm.state === tm.acceptState, steps }
}

// ============================================================================
// Regular Expressions
// ============================================================================

export type RegexExpr =
  | { tag: 'empty' }
  | { tag: 'epsilon' }
  | { tag: 'literal'; char: string }
  | { tag: 'concat'; left: RegexExpr; right: RegexExpr }
  | { tag: 'alt'; left: RegexExpr; right: RegexExpr }
  | { tag: 'star'; expr: RegexExpr }

export const regexEmpty: RegexExpr = { tag: 'empty' }
export const regexEpsilon: RegexExpr = { tag: 'epsilon' }
export function regexLiteral(c: string): RegexExpr { return { tag: 'literal', char: c } }
export function regexConcat(l: RegexExpr, r: RegexExpr): RegexExpr { return { tag: 'concat', left: l, right: r } }
export function regexAlt(l: RegexExpr, r: RegexExpr): RegexExpr { return { tag: 'alt', left: l, right: r } }
export function regexStar(e: RegexExpr): RegexExpr { return { tag: 'star', expr: e } }

export function matchRegex(expr: RegexExpr, word: string): boolean {
  switch (expr.tag) {
    case 'empty': return word.length === 0
    case 'epsilon': return word.length === 0
    case 'literal': return word === expr.char
    case 'concat':
      for (let i = 0; i <= word.length; i++) {
        if (matchRegex(expr.left, word.slice(0, i)) && matchRegex(expr.right, word.slice(i))) {
          return true
        }
      }
      return false
    case 'alt':
      return matchRegex(expr.left, word) || matchRegex(expr.right, word)
    case 'star':
      if (word.length === 0) return true
      for (let i = 1; i <= word.length; i++) {
        if (matchRegex(expr.expr, word.slice(0, i)) && matchRegex(expr, word.slice(i))) {
          return true
        }
      }
      return false
  }
}

// ============================================================================
// DFA (Deterministic Finite Automaton)
// ============================================================================

export interface DFA {
  states: Set<number>
  alphabet: Set<string>
  transitions: Map<number, Map<string, number>>
  startState: number
  acceptStates: Set<number>
}

export function createDFA(
  states: number[],
  alphabet: string[],
  transitions: Array<{ from: number; symbol: string; to: number }>,
  startState: number,
  acceptStates: number[]
): DFA {
  const transMap = new Map<number, Map<string, number>>()
  for (const t of transitions) {
    if (!transMap.has(t.from)) transMap.set(t.from, new Map())
    transMap.get(t.from)!.set(t.symbol, t.to)
  }

  return {
    states: new Set(states),
    alphabet: new Set(alphabet),
    transitions: transMap,
    startState,
    acceptStates: new Set(acceptStates),
  }
}

export function runDFA(dfa: DFA, word: string): boolean {
  let state = dfa.startState
  for (const symbol of word) {
    const trans = dfa.transitions.get(state)?.get(symbol)
    if (trans === undefined) return false
    state = trans
  }
  return dfa.acceptStates.has(state)
}

// ============================================================================
// Theorems
// ============================================================================

export function runRecursionTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Zero function
  results.push({ name: 'zero_is_zero', result: zero([]) === 0 })

  // 2. Successor function
  results.push({ name: 'succ_0', result: succ([0]) === 1 })
  results.push({ name: 'succ_5', result: succ([5]) === 6 })

  // 3. Projection
  results.push({ name: 'proj_1_3', result: proj(1, 3)([5, 6, 7]) === 5 })
  results.push({ name: 'proj_2_3', result: proj(2, 3)([5, 6, 7]) === 6 })
  results.push({ name: 'proj_3_3', result: proj(3, 3)([5, 6, 7]) === 7 })

  // 4. Composition
  results.push({
    name: 'compose_succ_succ',
    result: compose(succ, succ)([5]) === 7
  })

  // 5. Addition
  results.push({ name: 'add_0_0', result: add([0, 0]) === 0 })
  results.push({ name: 'add_3_4', result: add([3, 4]) === 7 })
  results.push({ name: 'add_0_5', result: add([0, 5]) === 5 })
  results.push({ name: 'add_5_0', result: add([5, 0]) === 5 })

  // 6. Multiplication
  results.push({ name: 'mul_0_0', result: mul([0, 0]) === 0 })
  results.push({ name: 'mul_3_4', result: mul([3, 4]) === 12 })
  results.push({ name: 'mul_0_5', result: mul([0, 5]) === 0 })
  results.push({ name: 'mul_5_0', result: mul([5, 0]) === 0 })
  results.push({ name: 'mul_1_5', result: mul([1, 5]) === 5 })

  // 7. Exponentiation
  results.push({ name: 'power_2_0', result: power([2, 0]) === 1 })
  results.push({ name: 'power_2_3', result: power([2, 3]) === 8 })
  results.push({ name: 'power_3_2', result: power([3, 2]) === 9 })

  // 8. Factorial
  results.push({ name: 'factorial_0', result: factorial([0]) === 1 })
  results.push({ name: 'factorial_1', result: factorial([1]) === 1 })
  results.push({ name: 'factorial_5', result: factorial([5]) === 120 })

  // 9. Predecessor
  results.push({ name: 'pred_0', result: pred([0]) === 0 })
  results.push({ name: 'pred_5', result: pred([5]) === 4 })
  results.push({ name: 'pred_1', result: pred([1]) === 0 })

  // 10. Monus
  results.push({ name: 'monus_5_3', result: monus([5, 3]) === 2 })
  results.push({ name: 'monus_3_5', result: monus([3, 5]) === 0 })
  results.push({ name: 'monus_5_0', result: monus([5, 0]) === 5 })

  // 11. Ackermann
  results.push({ name: 'ackermann_0_0', result: ackermann(0, 0) === 1 })
  results.push({ name: 'ackermann_0_1', result: ackermann(0, 1) === 2 })
  results.push({ name: 'ackermann_1_0', result: ackermann(1, 0) === 2 })
  results.push({ name: 'ackermann_1_1', result: ackermann(1, 1) === 3 })
  results.push({ name: 'ackermann_2_1', result: ackermann(2, 1) === 5 })
  results.push({ name: 'ackermann_2_2', result: ackermann(2, 2) === 7 })
  results.push({ name: 'ackermann_3_0', result: ackermann(3, 0) === 5 })

  // 12. Partial recursive functions
  results.push({ name: 'partial_sub_5_3', result: partialSub([5, 3]).hasValue && partialSub([5, 3]).value === 2 })
  results.push({ name: 'partial_sub_3_5', result: !partialSub([3, 5]).hasValue })
  results.push({ name: 'partial_div_10_2', result: partialDiv([10, 2]).hasValue && partialDiv([10, 2]).value === 5 })
  results.push({ name: 'partial_div_10_0', result: !partialDiv([10, 0]).hasValue })

  // 13. Encoding
  results.push({ name: 'encode_decode_nat', result: natEncodable.decode(natEncodable.encode(42)) === 42 })
  results.push({ name: 'encode_decode_bool_true', result: boolEncodable.decode(boolEncodable.encode(true)) === true })
  results.push({ name: 'encode_decode_bool_false', result: boolEncodable.decode(boolEncodable.encode(false)) === false })
  {
    const [a, b] = pairEncodable.decode(pairEncodable.encode([3, 5]))
    results.push({ name: 'encode_decode_pair', result: a === 3 && b === 5 })
  }

  // 14. Regular expressions
  results.push({ name: 'regex_epsilon_empty', result: matchRegex(regexEpsilon, '') })
  results.push({ name: 'regex_epsilon_nonempty', result: !matchRegex(regexEpsilon, 'a') })
  results.push({ name: 'regex_literal_a', result: matchRegex(regexLiteral('a'), 'a') })
  results.push({ name: 'regex_literal_b', result: !matchRegex(regexLiteral('a'), 'b') })
  results.push({ name: 'regex_alt', result: matchRegex(regexAlt(regexLiteral('a'), regexLiteral('b')), 'a') })
  results.push({ name: 'regex_concat', result: matchRegex(regexConcat(regexLiteral('a'), regexLiteral('b')), 'ab') })
  results.push({ name: 'regex_star_empty', result: matchRegex(regexStar(regexLiteral('a')), '') })
  results.push({ name: 'regex_star_aaa', result: matchRegex(regexStar(regexLiteral('a')), 'aaa') })

  // 15. DFA
  const dfa = createDFA(
    [0, 1],
    ['a', 'b'],
    [
      { from: 0, symbol: 'a', to: 1 },
      { from: 0, symbol: 'b', to: 0 },
      { from: 1, symbol: 'a', to: 1 },
      { from: 1, symbol: 'b', to: 0 },
    ],
    0,
    [1]
  )
  results.push({ name: 'dfa_accepts_a', result: runDFA(dfa, 'a') })
  results.push({ name: 'dfa_accepts_aa', result: runDFA(dfa, 'aa') })
  results.push({ name: 'dfa_rejects_empty', result: !runDFA(dfa, '') })
  results.push({ name: 'dfa_rejects_b', result: !runDFA(dfa, 'b') })

  // 16. Turing Machine
  const tm = createTM([
    { state: 0, read: 0, write: 1, move: 1, nextState: 1 },
    { state: 0, read: 1, write: 0, move: -1, nextState: 0 },
    { state: 1, read: 0, write: 0, move: 1, nextState: 1 },
    { state: 1, read: 1, write: 1, move: 1, nextState: 1 },
  ], 1)
  const tmResult = runTM(tm, [0])
  results.push({ name: 'tm_accepts', result: tmResult.accepted })

  // 17. Environment check
  const env = createRecursionTheoryEnv()
  results.push({
    name: 'env_has_recursion_axioms',
    result: env.has('Primrec') && env.has('Partrec') && env.has('TuringMachine') && env.has('HaltingProblem')
  })

  return results
}
