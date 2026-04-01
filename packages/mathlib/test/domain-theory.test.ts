/**
 * Tests for Domain Theory module
 */

import { describe, it, expect } from 'vitest'
import {
  createDomainTheoryEnv,
  isDomain,
  scottContinuous,
  directedComplete,
  knasterTarski,
  isScottDomain,
  runDomainTheoryTheorems,
} from '../src/Order/DomainTheory'

describe('DomainTheory: Environment', () => {
  it('should create environment with correct axioms', () => {
    const env = createDomainTheoryEnv()
    expect(env.has('Poset')).toBe(true)
    expect(env.has('ScottDomain')).toBe(true)
    expect(env.has('DirectedComplete')).toBe(true)
    expect(env.has('ScottContinuous')).toBe(true)
  })

  it('should have all axioms marked as axioms', () => {
    const env = createDomainTheoryEnv()
    for (const name of ['Poset', 'ScottDomain', 'DirectedComplete', 'ScottContinuous']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('DomainTheory: isDomain', () => {
  it('should find chain is a domain', () => {
    const elements = ['a', 'b', 'c']
    const order: [string, string][] = [
      ['a', 'a'], ['a', 'b'], ['a', 'c'],
      ['b', 'b'], ['b', 'c'],
      ['c', 'c'],
    ]
    expect(isDomain(elements, order)).toBe(true)
  })

  it('should find discrete 2-element order is a domain (bounded completeness is vacuous)', () => {
    // {a, b} with no relation between them: every bounded pair has a sup (vacuously)
    const elements = ['a', 'b']
    const order: [string, string][] = [['a', 'a'], ['b', 'b']]
    expect(isDomain(elements, order)).toBe(true)
  })

  it('should find single element is a domain', () => {
    expect(isDomain(['a'], [['a', 'a']])).toBe(true)
  })

  it('should reject non-transitive relation', () => {
    const elements = ['a', 'b', 'c']
    const order: [string, string][] = [
      ['a', 'a'], ['a', 'b'], ['b', 'b'], ['b', 'c'], ['c', 'c'],
      // Missing ['a', 'c'] for transitivity
    ]
    expect(isDomain(elements, order)).toBe(false)
  })

  it('should reject non-antisymmetric relation', () => {
    const elements = ['a', 'b']
    const order: [string, string][] = [
      ['a', 'a'], ['a', 'b'], ['b', 'a'], ['b', 'b'],
    ]
    expect(isDomain(elements, order)).toBe(false)
  })
})

describe('DomainTheory: scottContinuous', () => {
  it('should find identity function Scott continuous', () => {
    expect(scottContinuous((x: number) => x, [0, 1, 2, 3])).toBe(true)
  })

  it('should find constant function Scott continuous', () => {
    expect(scottContinuous(() => 5, [0, 1, 2, 3])).toBe(true)
  })

  it('should find 2x Scott continuous', () => {
    expect(scottContinuous((x: number) => 2 * x, [0, 1, 2, 3])).toBe(true)
  })

  it('should find sqrt Scott continuous', () => {
    expect(scottContinuous(Math.sqrt, [0, 1, 4, 9])).toBe(true)
  })

  it('should find -x NOT Scott continuous', () => {
    expect(scottContinuous((x: number) => -x, [0, 1, 2, 3])).toBe(false)
  })

  it('should find x^2 Scott continuous on non-negative', () => {
    expect(scottContinuous((x: number) => x * x, [0, 1, 2, 3])).toBe(true)
  })
})

describe('DomainTheory: directedComplete', () => {
  it('should find chain directed complete', () => {
    const order: [number, number][] = [
      [0, 0], [0, 1], [0, 2],
      [1, 1], [1, 2],
      [2, 2],
    ]
    expect(directedComplete(order)).toBe(true)
  })

  it('should find single element directed complete', () => {
    expect(directedComplete([[0, 0]])).toBe(true)
  })

  it('should find flat order directed complete', () => {
    const order: [number, number][] = [
      [0, 0], [0, 1], [0, 2], [0, 3],
      [1, 1], [2, 2], [3, 3],
    ]
    expect(directedComplete(order)).toBe(true)
  })
})

describe('DomainTheory: knasterTarski', () => {
  it('should verify fixed points {0, 1} in chain order', () => {
    const fps = [0, 1]
    const order: [number, number][] = [[0, 0], [0, 1], [1, 1]]
    expect(knasterTarski(fps, order)).toBe(true)
  })

  it('should verify single fixed point', () => {
    expect(knasterTarski([5], [[5, 5]])).toBe(true)
  })

  it('should verify fixed points in longer chain', () => {
    const fps = [0, 2]
    const order: [number, number][] = [
      [0, 0], [0, 1], [0, 2],
      [1, 1], [1, 2],
      [2, 2],
    ]
    expect(knasterTarski(fps, order)).toBe(true)
  })
})

describe('DomainTheory: isScottDomain', () => {
  it('should find flat domain is Scott domain', () => {
    const elements = [0, 1, 2, 3]
    const order: [number, number][] = [
      [0, 0], [0, 1], [0, 2], [0, 3],
      [1, 1], [2, 2], [3, 3],
    ]
    expect(isScottDomain(elements, order)).toBe(true)
  })

  it('should find chain with bottom is Scott domain', () => {
    const elements = [0, 1, 2]
    const order: [number, number][] = [
      [0, 0], [0, 1], [0, 2],
      [1, 1], [1, 2],
      [2, 2],
    ]
    expect(isScottDomain(elements, order)).toBe(true)
  })

  it('should reject poset without bottom', () => {
    // Two incomparable elements with no common lower bound
    const elements = [1, 2]
    const order: [number, number][] = [[1, 1], [2, 2]]
    expect(isScottDomain(elements, order)).toBe(false)
  })
})

describe('DomainTheory: runDomainTheoryTheorems', () => {
  it('should return non-empty results', () => {
    const results = runDomainTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 10 theorems', () => {
    const results = runDomainTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
  })

  it('should have all theorems pass', () => {
    const results = runDomainTheoryTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })
})
