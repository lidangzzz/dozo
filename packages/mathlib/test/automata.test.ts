/**
 * Tests for Automata Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createAutomataEnv,
  createDFA,
  runDFA,
  dfaComplement,
  dfaUnion,
  dfaIntersection,
  dfaMinimize,
  createNFA,
  runNFA,
  nfaToDFA,
  regexEmpty,
  regexEpsilon,
  regexLiteral,
  regexConcat,
  regexAlt,
  regexStar,
  matchRegExp,
  regExpToNFA,
  createCFG,
  cfgToCNF,
  deriveCFG,
  isDFAPrefixClosed,
  isRegular,
  isContextFree,
  runAutomataTheorems,
} from '../src/Computability/Automata.js'

describe('Automata Theory', () => {
  // --- Environment ---
  it('should create environment', () => {
    const env = createAutomataEnv()
    expect(env.has('DFA')).toBe(true)
    expect(env.has('NFA')).toBe(true)
    expect(env.has('RegExp')).toBe(true)
    expect(env.has('CFG')).toBe(true)
  })

  // --- DFA ---
  describe('DFA', () => {
    // DFA accepting strings with even number of a's
    const evenAs = createDFA(
      [0, 1], ['a', 'b'],
      (s, c) => c === 'a' ? 1 - s : s,
      0, [0]
    )

    it('accepts empty string (even a count)', () => {
      expect(runDFA(evenAs, '')).toBe(true)
    })

    it('accepts strings with even number of a\'s', () => {
      expect(runDFA(evenAs, 'aa')).toBe(true)
      expect(runDFA(evenAs, 'aabb')).toBe(true)
      expect(runDFA(evenAs, 'bbaa')).toBe(true)
    })

    it('rejects strings with odd number of a\'s', () => {
      expect(runDFA(evenAs, 'a')).toBe(false)
      expect(runDFA(evenAs, 'ab')).toBe(false)
      expect(runDFA(evenAs, 'ba')).toBe(false)
    })

    it('complement DFA works', () => {
      const comp = dfaComplement(evenAs)
      expect(runDFA(comp, '')).toBe(false)
      expect(runDFA(comp, 'a')).toBe(true)
      expect(runDFA(comp, 'aa')).toBe(false)
      expect(runDFA(comp, 'b')).toBe(false)
    })

    it('union DFA works', () => {
      // only-as: accepts strings with no b's
      const onlyAs = createDFA([0, 1], ['a', 'b'], (s, c) => c === 'b' ? 1 : s, 0, [0])
      const union = dfaUnion(evenAs, onlyAs)
      expect(runDFA(union, '')).toBe(true)      // even (0 a's) OR only-a's
      expect(runDFA(union, 'aaa')).toBe(true)   // only-a's
      expect(runDFA(union, 'b')).toBe(true)     // even (0 a's) ∈ evenAs
      expect(runDFA(union, 'aa')).toBe(true)    // both
    })

    it('intersection DFA works', () => {
      const onlyAs = createDFA([0, 1], ['a', 'b'], (s, c) => c === 'b' ? 1 : s, 0, [0])
      const inter = dfaIntersection(evenAs, onlyAs)
      expect(runDFA(inter, '')).toBe(true)      // 0 a's (even) and no b's
      expect(runDFA(inter, 'aa')).toBe(true)    // even a's and no b's
      expect(runDFA(inter, 'a')).toBe(false)    // odd a's
      expect(runDFA(inter, 'b')).toBe(false)    // has b's
    })

    it('minimize DFA preserves behavior', () => {
      const min = dfaMinimize(evenAs)
      expect(runDFA(min, '')).toBe(true)
      expect(runDFA(min, 'a')).toBe(false)
      expect(runDFA(min, 'aa')).toBe(true)
      expect(runDFA(min, 'ab')).toBe(false)
    })
  })

  // --- NFA ---
  describe('NFA', () => {
    // Simple NFA: accepts strings ending in 'a' (no epsilon transitions)
    const endA = createNFA(
      [0, 1], ['a', 'b'],
      (s, c) => {
        if (c === null) return [] // no epsilon transitions
        if (s === 0) return c === 'a' ? [0, 1] : [0]
        return []
      },
      0, [1]
    )

    it('accepts strings ending in a', () => {
      expect(runNFA(endA, 'a')).toBe(true)
      expect(runNFA(endA, 'ba')).toBe(true)
      expect(runNFA(endA, 'aba')).toBe(true)
    })

    it('rejects strings not ending in a', () => {
      expect(runNFA(endA, '')).toBe(false)
      expect(runNFA(endA, 'b')).toBe(false)
      expect(runNFA(endA, 'ab')).toBe(false)
    })

    it('converts NFA to DFA correctly', () => {
      const dfa = nfaToDFA(endA)
      expect(runDFA(dfa, 'a')).toBe(true)
      expect(runDFA(dfa, 'ba')).toBe(true)
      expect(runDFA(dfa, '')).toBe(false)
      expect(runDFA(dfa, 'b')).toBe(false)
      expect(runDFA(dfa, 'ab')).toBe(false)
    })

    // NFA with epsilon transitions
    it('handles epsilon transitions', () => {
      const epsNFA = createNFA(
        [0, 1], ['a'],
        (s, c) => {
          if (c === null) return s === 0 ? [1] : []
          if (s === 1) return c === 'a' ? [1] : []
          return []
        },
        0, [1]
      )
      // From state 0, epsilon to 1, then accept 'a' in state 1
      expect(runNFA(epsNFA, 'a')).toBe(true)
      expect(runNFA(epsNFA, 'aa')).toBe(true)
      expect(runNFA(epsNFA, '')).toBe(true) // epsilon to accepting state
    })
  })

  // --- Regular Expressions ---
  describe('Regular Expressions', () => {
    it('matches epsilon', () => {
      expect(matchRegExp(regexEpsilon, '')).toBe(true)
      expect(matchRegExp(regexEpsilon, 'a')).toBe(false)
    })

    it('does not match empty set', () => {
      expect(matchRegExp(regexEmpty, '')).toBe(false)
      expect(matchRegExp(regexEmpty, 'a')).toBe(false)
    })

    it('matches literal', () => {
      expect(matchRegExp(regexLiteral('a'), 'a')).toBe(true)
      expect(matchRegExp(regexLiteral('a'), 'b')).toBe(false)
      expect(matchRegExp(regexLiteral('a'), '')).toBe(false)
    })

    it('matches concatenation', () => {
      const ab = regexConcat(regexLiteral('a'), regexLiteral('b'))
      expect(matchRegExp(ab, 'ab')).toBe(true)
      expect(matchRegExp(ab, 'a')).toBe(false)
      expect(matchRegExp(ab, 'ba')).toBe(false)
    })

    it('matches alternation', () => {
      const aOrB = regexAlt(regexLiteral('a'), regexLiteral('b'))
      expect(matchRegExp(aOrB, 'a')).toBe(true)
      expect(matchRegExp(aOrB, 'b')).toBe(true)
      expect(matchRegExp(aOrB, 'c')).toBe(false)
    })

    it('matches star', () => {
      const aStar = regexStar(regexLiteral('a'))
      expect(matchRegExp(aStar, '')).toBe(true)
      expect(matchRegExp(aStar, 'a')).toBe(true)
      expect(matchRegExp(aStar, 'aaa')).toBe(true)
      expect(matchRegExp(aStar, 'ab')).toBe(false)
    })

    it('converts regex to NFA', () => {
      const ab = regexConcat(regexLiteral('a'), regexLiteral('b'))
      const nfa = regExpToNFA(ab)
      expect(runNFA(nfa, 'ab')).toBe(true)
      expect(runNFA(nfa, 'a')).toBe(false)
      expect(runNFA(nfa, 'ba')).toBe(false)
    })

    it('converts star regex to NFA', () => {
      const aStar = regexStar(regexLiteral('a'))
      const nfa = regExpToNFA(aStar)
      expect(runNFA(nfa, '')).toBe(true)
      expect(runNFA(nfa, 'a')).toBe(true)
      expect(runNFA(nfa, 'aaa')).toBe(true)
    })
  })

  // --- CFG ---
  describe('CFG', () => {
    it('derives strings from S -> a | aSa', () => {
      const cfg = createCFG(
        ['S'], ['a'],
        [{ lhs: 'S', rhs: [['a'], ['a', 'S', 'a']] }],
        'S'
      )
      const derived = deriveCFG(cfg, 4)
      expect(derived).toContain('a')
      expect(derived).toContain('aaa')
    })

    it('converts CFG to CNF', () => {
      const cfg = createCFG(
        ['S'], ['a', 'b'],
        [{ lhs: 'S', rhs: [['a', 'S', 'b'], ['a', 'b']] }],
        'S'
      )
      const cnf = cfgToCNF(cfg)
      expect(cnf.productions.length).toBeGreaterThan(0)
    })
  })

  // --- Utility ---
  describe('utility functions', () => {
    it('isRegular always returns true for DFA', () => {
      const dfa = createDFA([0], ['a'], (s, _c) => s, 0, [0])
      expect(isRegular(dfa)).toBe(true)
    })

    it('isContextFree always returns true for CFG', () => {
      const cfg = createCFG(['S'], ['a'], [{ lhs: 'S', rhs: [['a']] }], 'S')
      expect(isContextFree(cfg)).toBe(true)
    })

    it('detects prefix-closed DFA', () => {
      const allStrings = createDFA([0], ['a'], (s, _c) => s, 0, [0])
      expect(isDFAPrefixClosed(allStrings)).toBe(true)
    })

    it('detects non-prefix-closed DFA', () => {
      const endA = createDFA([0, 1], ['a'], (_s, c) => c === 'a' ? 1 : 0, 0, [1])
      expect(isDFAPrefixClosed(endA)).toBe(false)
    })
  })

  // --- Theorems ---
  it('should pass all automata theorem tests', () => {
    const results = runAutomataTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const { name, result } of results) {
      expect(result, `Theorem ${name} should hold`).toBe(true)
    }
  })
})
