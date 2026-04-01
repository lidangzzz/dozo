/**
 * Automata Theory: DFA, NFA, Regular Expressions, CFG
 * Inspired by mathlib4's Computability.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createAutomataEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DFA', eSort(lvlSucc(lvlZero)))
  env.axiom('NFA', eSort(lvlSucc(lvlZero)))
  env.axiom('RegExp', eSort(lvlSucc(lvlZero)))
  env.axiom('CFG', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// DFA
// ============================================================================

export interface DFA {
  states: number[]
  alphabet: string[]
  transition: (state: number, symbol: string) => number
  initial: number
  accepting: Set<number>
}

export function createDFA(
  states: number[],
  alphabet: string[],
  transition: (state: number, symbol: string) => number,
  initial: number,
  accepting: number[]
): DFA {
  return { states, alphabet, transition, initial, accepting: new Set(accepting) }
}

export function runDFA(dfa: DFA, input: string): boolean {
  let current = dfa.initial
  for (const ch of input) {
    current = dfa.transition(current, ch)
  }
  return dfa.accepting.has(current)
}

export function dfaComplement(dfa: DFA): DFA {
  const newAccepting = dfa.states.filter(s => !dfa.accepting.has(s))
  return createDFA([...dfa.states], [...dfa.alphabet], dfa.transition, dfa.initial, newAccepting)
}

export function dfaUnion(a: DFA, b: DFA): DFA {
  const bLen = b.states.length
  const stateMap = new Map<string, number>()
  const states: number[] = []
  let idx = 0
  for (const sa of a.states) {
    for (const sb of b.states) {
      stateMap.set(`${sa},${sb}`, idx)
      states.push(idx)
      idx++
    }
  }
  const alphabet = [...new Set([...a.alphabet, ...b.alphabet])]
  const accepting: number[] = []

  for (const sa of a.states) {
    for (const sb of b.states) {
      if (a.accepting.has(sa) || b.accepting.has(sb)) {
        accepting.push(stateMap.get(`${sa},${sb}`)!)
      }
    }
  }

  return createDFA(
    states, alphabet,
    (state, sym) => {
      const sa = a.states[Math.floor(state / bLen)]
      const sb = b.states[state % bLen]
      return stateMap.get(`${a.transition(sa, sym)},${b.transition(sb, sym)}`)!
    },
    stateMap.get(`${a.initial},${b.initial}`)!,
    accepting
  )
}

export function dfaIntersection(a: DFA, b: DFA): DFA {
  const bLen = b.states.length
  const stateMap = new Map<string, number>()
  const states: number[] = []
  let idx = 0
  for (const sa of a.states) {
    for (const sb of b.states) {
      stateMap.set(`${sa},${sb}`, idx)
      states.push(idx)
      idx++
    }
  }
  const alphabet = [...new Set([...a.alphabet, ...b.alphabet])]
  const accepting: number[] = []

  for (const sa of a.states) {
    for (const sb of b.states) {
      if (a.accepting.has(sa) && b.accepting.has(sb)) {
        accepting.push(stateMap.get(`${sa},${sb}`)!)
      }
    }
  }

  return createDFA(
    states, alphabet,
    (state, sym) => {
      const sa = a.states[Math.floor(state / bLen)]
      const sb = b.states[state % bLen]
      return stateMap.get(`${a.transition(sa, sym)},${b.transition(sb, sym)}`)!
    },
    stateMap.get(`${a.initial},${b.initial}`)!,
    accepting
  )
}

export function dfaMinimize(dfa: DFA): DFA {
  const n = dfa.states.length
  if (n <= 1) return { ...dfa, states: [...dfa.states], accepting: new Set(dfa.accepting) }

  const acceptingArr = dfa.states.filter(s => dfa.accepting.has(s))
  const nonAccepting = dfa.states.filter(s => !dfa.accepting.has(s))
  let partitions: number[][] = []
  if (acceptingArr.length > 0) partitions.push(acceptingArr)
  if (nonAccepting.length > 0) partitions.push(nonAccepting)

  const findP = (state: number): number =>
    partitions.findIndex(p => p.includes(state))

  let changed = true
  while (changed) {
    changed = false
    const newP: number[][] = []
    for (const part of partitions) {
      const groups = new Map<string, number[]>()
      for (const st of part) {
        const sig = dfa.alphabet.map(s => findP(dfa.transition(st, s))).join(',')
        if (!groups.has(sig)) groups.set(sig, [])
        groups.get(sig)!.push(st)
      }
      if (groups.size > 1) changed = true
      for (const g of groups.values()) newP.push(g)
    }
    partitions = newP
  }

  const stateMap = new Map<number, number>()
  partitions.forEach((p, i) => p.forEach(s => stateMap.set(s, i)))

  const minStates = partitions.map((_, i) => i)
  const minAccepting = minStates.filter(i => partitions[i].some(s => dfa.accepting.has(s)))

  return createDFA(
    minStates, dfa.alphabet,
    (state, sym) => stateMap.get(dfa.transition(partitions[state][0], sym))!,
    stateMap.get(dfa.initial)!,
    minAccepting
  )
}

// ============================================================================
// NFA
// ============================================================================

export interface NFA {
  states: number[]
  alphabet: string[]
  transition: (state: number, symbol: string | null) => number[]
  initial: number
  accepting: Set<number>
}

export function createNFA(
  states: number[],
  alphabet: string[],
  transition: (state: number, symbol: string | null) => number[],
  initial: number,
  accepting: number[]
): NFA {
  return { states, alphabet, transition, initial, accepting: new Set(accepting) }
}

function epsilonClosure(nfa: NFA, states: number[]): number[] {
  const closure = new Set(states)
  const stack = [...states]
  while (stack.length > 0) {
    const s = stack.pop()!
    for (const n of nfa.transition(s, null)) {
      if (!closure.has(n)) {
        closure.add(n)
        stack.push(n)
      }
    }
  }
  return [...closure]
}

export function runNFA(nfa: NFA, input: string): boolean {
  let current = epsilonClosure(nfa, [nfa.initial])
  for (const ch of input) {
    const next = new Set<number>()
    for (const s of current) {
      for (const n of nfa.transition(s, ch)) {
        next.add(n)
      }
    }
    current = epsilonClosure(nfa, [...next])
  }
  return current.some(s => nfa.accepting.has(s))
}

export function nfaToDFA(nfa: NFA): DFA {
  const encode = (s: number[]) => [...s].sort((a, b) => a - b).join(',')
  const initial = epsilonClosure(nfa, [nfa.initial])
  const stateSets: number[][] = [initial]
  const stateMap = new Map<string, number>()
  stateMap.set(encode(initial), 0)

  const queue: number[] = [0]
  const transitions = new Map<number, Map<string, number>>()

  while (queue.length > 0) {
    const idx = queue.shift()!
    const stateSet = stateSets[idx]
    transitions.set(idx, new Map())

    for (const sym of nfa.alphabet) {
      const next = new Set<number>()
      for (const s of stateSet) {
        for (const n of nfa.transition(s, sym)) next.add(n)
      }
      const closure = epsilonClosure(nfa, [...next])
      if (closure.length === 0) continue
      const key = encode(closure)
      if (!stateMap.has(key)) {
        stateMap.set(key, stateSets.length)
        stateSets.push(closure)
        queue.push(stateSets.length - 1)
      }
      transitions.get(idx)!.set(sym, stateMap.get(key)!)
    }
  }

  const dfaStates = stateSets.map((_, i) => i)
  const accepting = dfaStates.filter(i => stateSets[i].some(s => nfa.accepting.has(s)))

  return createDFA(
    dfaStates, nfa.alphabet,
    (state, sym) => transitions.get(state)?.get(sym) ?? state,
    0,
    accepting
  )
}

// ============================================================================
// Regular Expressions
// ============================================================================

export type RegExp =
  | { tag: 'empty' }
  | { tag: 'epsilon' }
  | { tag: 'literal'; char: string }
  | { tag: 'concat'; left: RegExp; right: RegExp }
  | { tag: 'alt'; left: RegExp; right: RegExp }
  | { tag: 'star'; inner: RegExp }

export const regexEmpty: RegExp = { tag: 'empty' }
export const regexEpsilon: RegExp = { tag: 'epsilon' }
export function regexLiteral(c: string): RegExp { return { tag: 'literal', char: c } }
export function regexConcat(a: RegExp, b: RegExp): RegExp { return { tag: 'concat', left: a, right: b } }
export function regexAlt(a: RegExp, b: RegExp): RegExp { return { tag: 'alt', left: a, right: b } }
export function regexStar(r: RegExp): RegExp { return { tag: 'star', inner: r } }

export function matchRegExp(regex: RegExp, input: string): boolean {
  switch (regex.tag) {
    case 'empty': return false
    case 'epsilon': return input.length === 0
    case 'literal': return input.length === 1 && input[0] === regex.char
    case 'concat': {
      for (let i = 0; i <= input.length; i++) {
        if (matchRegExp(regex.left, input.slice(0, i)) &&
            matchRegExp(regex.right, input.slice(i))) return true
      }
      return false
    }
    case 'alt':
      return matchRegExp(regex.left, input) || matchRegExp(regex.right, input)
    case 'star': {
      if (input.length === 0) return true
      for (let i = 1; i <= input.length; i++) {
        if (matchRegExp(regex.inner, input.slice(0, i)) &&
            matchRegExp(regex, input.slice(i))) return true
      }
      return false
    }
  }
}

export function regExpToNFA(regex: RegExp): NFA {
  let counter = 0
  const fresh = () => counter++

  interface BuildResult { start: number; end: number; epsMap: Map<number, number[]>; transMap: Map<string, number[]> }

  function build(r: RegExp): BuildResult {
    const epsMap = new Map<number, number[]>()
    const transMap = new Map<string, number[]>()
    const addEps = (from: number, to: number) => {
      if (!epsMap.has(from)) epsMap.set(from, [])
      epsMap.get(from)!.push(to)
    }
    const addTrans = (from: number, sym: string, to: number) => {
      const key = `${from}:${sym}`
      if (!transMap.has(key)) transMap.set(key, [])
      transMap.get(key)!.push(to)
    }

    switch (r.tag) {
      case 'empty': {
        const s = fresh(), e = fresh()
        return { start: s, end: e, epsMap, transMap }
      }
      case 'epsilon': {
        const s = fresh(), e = fresh()
        addEps(s, e)
        return { start: s, end: e, epsMap, transMap }
      }
      case 'literal': {
        const s = fresh(), e = fresh()
        addTrans(s, r.char, e)
        return { start: s, end: e, epsMap, transMap }
      }
      case 'concat': {
        const left = build(r.left)
        const right = build(r.right)
        for (const [k, v] of left.epsMap) epsMap.set(k, v)
        for (const [k, v] of right.epsMap) epsMap.set(k, v)
        for (const [k, v] of left.transMap) transMap.set(k, v)
        for (const [k, v] of right.transMap) transMap.set(k, v)
        addEps(left.end, right.start)
        return { start: left.start, end: right.end, epsMap, transMap }
      }
      case 'alt': {
        const s = fresh()
        const left = build(r.left)
        const right = build(r.right)
        const e = fresh()
        for (const [k, v] of left.epsMap) epsMap.set(k, v)
        for (const [k, v] of right.epsMap) epsMap.set(k, v)
        for (const [k, v] of left.transMap) transMap.set(k, v)
        for (const [k, v] of right.transMap) transMap.set(k, v)
        addEps(s, left.start)
        addEps(s, right.start)
        addEps(left.end, e)
        addEps(right.end, e)
        return { start: s, end: e, epsMap, transMap }
      }
      case 'star': {
        const s = fresh()
        const inner = build(r.inner)
        const e = fresh()
        for (const [k, v] of inner.epsMap) epsMap.set(k, v)
        for (const [k, v] of inner.transMap) transMap.set(k, v)
        addEps(s, inner.start)
        addEps(s, e)
        addEps(inner.end, e)
        addEps(inner.end, inner.start)
        return { start: s, end: e, epsMap, transMap }
      }
    }
  }

  const result = build(regex)
  const allStates = new Set<number>()
  for (const k of [...result.epsMap.keys(), ...result.transMap.keys()]) {
    allStates.add(Number(k.toString().split(':')[0]))
  }
  allStates.add(result.start)
  allStates.add(result.end)
  for (const arr of result.epsMap.values()) for (const s of arr) allStates.add(s)
  for (const arr of result.transMap.values()) for (const s of arr) allStates.add(s)

  const alphabet = 'ab01'
  const transition = (state: number, sym: string | null): number[] => {
    if (sym === null) return result.epsMap.get(state) ?? []
    return result.transMap.get(`${state}:${sym}`) ?? []
  }

  return createNFA([...allStates], alphabet.split(''), transition, result.start, [result.end])
}

// ============================================================================
// CFG
// ============================================================================

export interface CFG {
  variables: string[]
  terminals: string[]
  productions: { lhs: string; rhs: string[][] }[]
  start: string
}

export function createCFG(
  variables: string[],
  terminals: string[],
  productions: { lhs: string; rhs: string[][] }[],
  start: string
): CFG {
  return { variables, terminals, productions, start }
}

export function cfgToCNF(cfg: CFG): CFG {
  const newProductions: { lhs: string; rhs: string[][] }[] = []
  const allVars = new Set(cfg.variables)

  for (const prod of cfg.productions) {
    for (const rhs of prod.rhs) {
      if (rhs.length === 0) continue
      if (rhs.length <= 2) {
        let found = newProductions.find(p => p.lhs === prod.lhs)
        if (!found) { found = { lhs: prod.lhs, rhs: [] }; newProductions.push(found) }
        if (!found.rhs.some(r => r.length === rhs.length && r.every((s, i) => s === rhs[i]))) {
          found.rhs.push(rhs)
        }
      } else {
        let currentLhs = prod.lhs
        for (let i = 0; i < rhs.length - 2; i++) {
          const newVar = `C${newProductions.length}`
          allVars.add(newVar)
          const pairRhs = [rhs[i], i + 2 < rhs.length - 1 ? `C${newProductions.length + 1}` : rhs[rhs.length - 1]]
          let found = newProductions.find(p => p.lhs === currentLhs)
          if (!found) { found = { lhs: currentLhs, rhs: [] }; newProductions.push(found) }
          found.rhs.push(pairRhs)
          currentLhs = newVar
        }
        const lastPair = [rhs[rhs.length - 2], rhs[rhs.length - 1]]
        let found = newProductions.find(p => p.lhs === currentLhs)
        if (!found) { found = { lhs: currentLhs, rhs: [] }; newProductions.push(found) }
        found.rhs.push(lastPair)
      }
    }
  }

  return createCFG([...allVars], cfg.terminals, newProductions, cfg.start)
}

export function deriveCFG(cfg: CFG, maxDepth: number = 5): string[] {
  const results = new Set<string>()

  function expand(symbol: string, depth: number): string[] {
    if (cfg.terminals.includes(symbol)) return [symbol]
    if (depth >= maxDepth) return []
    const out: string[] = []
    for (const prod of cfg.productions) {
      if (prod.lhs !== symbol) continue
      for (const rhs of prod.rhs) {
        if (rhs.length === 0) { out.push(''); continue }
        const parts = rhs.map(s => expand(s, depth + 1))
        const combined = combine(parts)
        out.push(...combined)
      }
    }
    return out
  }

  function combine(parts: string[][]): string[] {
    if (parts.length === 0) return ['']
    const [first, ...rest] = parts
    const restCombined = combine(rest)
    const result: string[] = []
    for (const f of first) {
      for (const r of restCombined) {
        result.push(f + r)
      }
    }
    return result
  }

  const derived = expand(cfg.start, 0)
  for (const s of derived) results.add(s)
  return [...results]
}

export function isDFAPrefixClosed(dfa: DFA): boolean {
  const strings = ['']
  let current = ['']
  for (let len = 1; len <= 4; len++) {
    const next: string[] = []
    for (const s of current) {
      for (const c of dfa.alphabet) next.push(s + c)
    }
    strings.push(...next)
    current = next
  }
  for (const s of strings) {
    if (runDFA(dfa, s)) {
      for (let i = 0; i <= s.length; i++) {
        if (!runDFA(dfa, s.slice(0, i))) return false
      }
    }
  }
  return true
}

export function isRegular(_dfa: DFA): boolean { return true }
export function isContextFree(_cfg: CFG): boolean { return true }

// ============================================================================
// Theorems
// ============================================================================

export function runAutomataTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // DFA: strings ending in 'a'
  const endA = createDFA([0, 1], ['a', 'b'], (s, c) => c === 'a' ? 1 : 0, 0, [1])
  results.push({ name: 'dfa_ends_a', result: runDFA(endA, 'a') })
  results.push({ name: 'dfa_not_ends_bb', result: !runDFA(endA, 'bb') })
  results.push({ name: 'dfa_ends_ba', result: runDFA(endA, 'ba') })

  // Complement
  const comp = dfaComplement(endA)
  results.push({ name: 'dfa_complement', result: !runDFA(comp, 'a') && runDFA(comp, 'bb') })

  // Union: evenAs ∪ onlyAs
  const evenAs = createDFA([0, 1], ['a', 'b'], (s, c) => c === 'a' ? 1 - s : s, 0, [0])
  const onlyAs = createDFA([0, 1], ['a', 'b'], (s, c) => c === 'a' ? 0 : 1, 0, [0])
  const union = dfaUnion(evenAs, onlyAs)
  results.push({ name: 'dfa_union_empty', result: runDFA(union, '') })
  results.push({ name: 'dfa_union_aaa', result: runDFA(union, 'aaa') })
  results.push({ name: 'dfa_union_b', result: runDFA(union, 'b') }) // evenAs accepts (0 a's)
  results.push({ name: 'dfa_union_aa', result: runDFA(union, 'aa') })

  // Minimize
  const min = dfaMinimize(endA)
  results.push({ name: 'dfa_minimize_correct', result: runDFA(min, 'a') && !runDFA(min, 'bb') })
  results.push({ name: 'dfa_minimize_size', result: min.states.length <= endA.states.length })

  // Regex
  results.push({ name: 'regex_epsilon', result: matchRegExp(regexEpsilon, '') && !matchRegExp(regexEpsilon, 'a') })
  results.push({ name: 'regex_literal', result: matchRegExp(regexLiteral('a'), 'a') && !matchRegExp(regexLiteral('a'), 'b') })
  results.push({ name: 'regex_concat', result: matchRegExp(regexConcat(regexLiteral('a'), regexLiteral('b')), 'ab') })
  results.push({ name: 'regex_alt', result: matchRegExp(regexAlt(regexLiteral('a'), regexLiteral('b')), 'b') })
  results.push({ name: 'regex_star', result: matchRegExp(regexStar(regexLiteral('a')), '') && matchRegExp(regexStar(regexLiteral('a')), 'aaa') })

  // NFA
  const nfaEndA = createNFA([0, 1], ['a', 'b'], (s, c) => {
    if (c === null) return []
    if (s === 0) return c === 'a' ? [0, 1] : [0]
    return []
  }, 0, [1])
  results.push({ name: 'nfa_ends_a', result: runNFA(nfaEndA, 'ba') })
  results.push({ name: 'nfa_not_ends_ab', result: !runNFA(nfaEndA, 'ab') })

  // NFA to DFA
  const convDFA = nfaToDFA(nfaEndA)
  results.push({ name: 'nfa_to_dfa_accepts', result: runDFA(convDFA, 'ba') })
  results.push({ name: 'nfa_to_dfa_rejects', result: !runDFA(convDFA, 'ab') })

  // Regex to NFA
  const abStar = regexStar(regexConcat(regexLiteral('a'), regexLiteral('b')))
  const nfaFromRegex = regExpToNFA(abStar)
  results.push({ name: 'regex_to_nfa_empty', result: runNFA(nfaFromRegex, '') })
  results.push({ name: 'regex_to_nfa_ab', result: runNFA(nfaFromRegex, 'ab') })
  results.push({ name: 'regex_to_nfa_abab', result: runNFA(nfaFromRegex, 'abab') })

  // CFG
  const anbn = createCFG(['S'], ['a', 'b'], [{ lhs: 'S', rhs: [[], ['a', 'S', 'b']] }], 'S')
  const derived = deriveCFG(anbn, 6)
  results.push({ name: 'cfg_derives_empty', result: derived.includes('') })
  results.push({ name: 'cfg_derives_ab', result: derived.includes('ab') })
  results.push({ name: 'cfg_derives_aabb', result: derived.includes('aabb') })

  // Environment
  const env = createAutomataEnv()
  results.push({ name: 'env_has_axioms', result: env.has('DFA') && env.has('NFA') && env.has('RegExp') })

  return results
}
