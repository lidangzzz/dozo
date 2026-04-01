/**
 * Tests for Algorithmic Information Theory module
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgorithmicInformationTheoryEnv,
  kolmogorovComplexity,
  isRandom,
  solomonoffPrediction,
  compressionDistance,
  shannonFano,
  runAlgorithmicInformationTheoryTheorems,
} from '../src/Information/AlgorithmicInformationTheory'

describe('AlgorithmicInformationTheory: Environment', () => {
  it('should create environment with correct axioms', () => {
    const env = createAlgorithmicInformationTheoryEnv()
    expect(env.has('KolmogorovComplexity')).toBe(true)
    expect(env.has('AlgorithmicRandomness')).toBe(true)
    expect(env.has('SolomonoffInduction')).toBe(true)
    expect(env.has('CompressionDistance')).toBe(true)
  })

  it('should have all axioms marked as axioms', () => {
    const env = createAlgorithmicInformationTheoryEnv()
    for (const name of ['KolmogorovComplexity', 'AlgorithmicRandomness', 'SolomonoffInduction', 'CompressionDistance']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('AlgorithmicInformationTheory: kolmogorovComplexity', () => {
  it('should estimate low complexity for repeating strings', () => {
    const k = kolmogorovComplexity('aaaa', new Map())
    expect(k).toBeLessThan(4)
  })

  it('should estimate low complexity for constant strings', () => {
    const k = kolmogorovComplexity('0000000000', new Map())
    expect(k).toBeLessThan(10)
  })

  it('should have K(s) <= |s| + c', () => {
    const s = 'abcdefghij'
    const k = kolmogorovComplexity(s, new Map())
    expect(k).toBeLessThanOrEqual(s.length + 10)
  })

  it('should use model when pattern matches', () => {
    const models = new Map<string, number>([['repeat:abc', 15]])
    const k = kolmogorovComplexity('abcabcabcabc', models)
    expect(k).toBeLessThanOrEqual(15)
  })

  it('should return 1 for empty string', () => {
    expect(kolmogorovComplexity('', new Map())).toBe(1)
  })

  it('should estimate higher complexity for mixed strings', () => {
    const kRepeating = kolmogorovComplexity('aaaa', new Map())
    const kMixed = kolmogorovComplexity('a7b3', new Map())
    expect(kMixed).toBeGreaterThanOrEqual(kRepeating)
  })
})

describe('AlgorithmicInformationTheory: isRandom', () => {
  it('should find repeating strings not random', () => {
    expect(isRandom('aaaa', 0)).toBe(false)
  })

  it('should find empty string not random', () => {
    expect(isRandom('', 0)).toBe(false)
  })

  it('should find constant strings not random', () => {
    expect(isRandom('00000', 0)).toBe(false)
  })

  it('should find random-looking strings random with generous threshold', () => {
    // With threshold = length, anything goes
    expect(isRandom('x7k2m9p4q1', 10)).toBe(true)
  })
})

describe('AlgorithmicInformationTheory: solomonoffPrediction', () => {
  it('should predict based on past observations', () => {
    const programs = new Map<string, number>([
      ['a', 5],
      ['b', 10],
    ])
    const pred = solomonoffPrediction(['a', 'a', 'a'], programs)
    expect(pred).toBe('a')
  })

  it('should return a prediction even with no observations', () => {
    const programs = new Map<string, number>([
      ['x', 3],
      ['y', 5],
    ])
    const pred = solomonoffPrediction([], programs)
    expect(pred).toBe('x')
  })

  it('should prefer simpler hypotheses', () => {
    const programs = new Map<string, number>([
      ['a', 1],
      ['b', 20],
    ])
    const pred = solomonoffPrediction(['a'], programs)
    expect(pred).toBe('a')
  })
})

describe('AlgorithmicInformationTheory: compressionDistance', () => {
  it('should return low NCD for identical strings', () => {
    const ncd = compressionDistance('hello', 'hello', new Map())
    expect(ncd).toBeLessThan(0.5)
  })

  it('should return value in [0, 1]', () => {
    const ncd = compressionDistance('abc', 'xyz', new Map())
    expect(ncd).toBeGreaterThanOrEqual(0)
    expect(ncd).toBeLessThanOrEqual(1)
  })

  it('should be symmetric (approximately)', () => {
    const ncd1 = compressionDistance('abc', 'def', new Map())
    const ncd2 = compressionDistance('def', 'abc', new Map())
    // Should be approximately symmetric
    expect(Math.abs(ncd1 - ncd2)).toBeLessThan(0.5)
  })
})

describe('AlgorithmicInformationTheory: shannonFano', () => {
  it('should produce code lengths for given codes', () => {
    const code = new Map<string, string>([
      ['a', '0'],
      ['b', '10'],
      ['c', '110'],
      ['d', '111'],
    ])
    const lengths = shannonFano(code)
    expect(lengths.get('a')).toBe(1)
    expect(lengths.get('b')).toBe(2)
    expect(lengths.get('c')).toBe(3)
    expect(lengths.get('d')).toBe(3)
  })

  it('should satisfy Kraft inequality', () => {
    const code = new Map<string, string>([
      ['a', '0'],
      ['b', '10'],
      ['c', '110'],
      ['d', '111'],
    ])
    const lengths = shannonFano(code)
    let kraftSum = 0
    for (const [, len] of lengths) {
      kraftSum += Math.pow(2, -len)
    }
    expect(kraftSum).toBeLessThanOrEqual(1 + 1e-10)
  })

  it('should return positive lengths', () => {
    const code = new Map<string, string>([
      ['x', '00'],
      ['y', '01'],
      ['z', '10'],
      ['w', '11'],
    ])
    const lengths = shannonFano(code)
    for (const [, len] of lengths) {
      expect(len).toBeGreaterThan(0)
    }
  })

  it('should handle single symbol', () => {
    const code = new Map<string, string>([['a', '0']])
    const lengths = shannonFano(code)
    expect(lengths.get('a')).toBe(1)
  })

  it('should handle empty map', () => {
    const lengths = shannonFano(new Map())
    expect(lengths.size).toBe(0)
  })
})

describe('AlgorithmicInformationTheory: runAlgorithmicInformationTheoryTheorems', () => {
  it('should return non-empty results', () => {
    const results = runAlgorithmicInformationTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 10 theorems', () => {
    const results = runAlgorithmicInformationTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
  })

  it('should have all theorems pass', () => {
    const results = runAlgorithmicInformationTheoryTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })
})
