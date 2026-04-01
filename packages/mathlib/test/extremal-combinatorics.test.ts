/**
 * Tests for Extremal Combinatorics
 */

import { describe, it, expect } from 'vitest'
import {
  createExtremalCombinatoricsEnv,
  ramseyNumber,
  ramseyUpperBound,
  ramseyLowerBound,
  hasMonochromaticComplete,
  turanNumber,
  countEdges,
  turanGraph,
  containsCompleteSubgraph,
  binomialCoefficient,
  mantelTheorem,
  erdosStone,
  longestIncreasing,
  longestDecreasing,
  chromaticNumber,
  vanDerWaerdenNumber,
  runExtremalCombinatoricsTheorems,
} from '../src/Combinatorics/ExtremalCombinatorics.js'

describe('Extremal Combinatorics', () => {
  it('should create environment', () => {
    const env = createExtremalCombinatoricsEnv()
    expect(env.has('ExtremalCombinatorics')).toBe(true)
    expect(env.has('RamseyTheory')).toBe(true)
    expect(env.has('TuranTheorem')).toBe(true)
  })

  it('should compute Ramsey numbers', () => {
    expect(ramseyNumber(3, 3)).toBe(6)
    expect(ramseyNumber(3, 4)).toBe(9)
    expect(ramseyNumber(4, 4)).toBe(18)
    expect(ramseyNumber(1, 5)).toBe(1)
    expect(ramseyNumber(2, 5)).toBe(5)
  })

  it('should compute Ramsey upper bounds', () => {
    expect(ramseyUpperBound(3, 3)).toBeGreaterThanOrEqual(6)
    expect(ramseyUpperBound(4, 4)).toBeGreaterThanOrEqual(18)
  })

  it('should compute Ramsey lower bounds', () => {
    expect(ramseyLowerBound(3)).toBeLessThanOrEqual(ramseyNumber(3, 3))
  })

  it('should compute binomial coefficients', () => {
    expect(binomialCoefficient(5, 2)).toBe(10)
    expect(binomialCoefficient(10, 3)).toBe(120)
    expect(binomialCoefficient(10, 5)).toBe(252)
  })

  it('should compute Turan numbers', () => {
    expect(turanNumber(6, 2)).toBe(9)
    expect(turanNumber(5, 2)).toBe(6)
    expect(turanNumber(4, 2)).toBe(4)
  })

  it('should build Turan graph', () => {
    const graph = turanGraph(6, 2)
    const edges = countEdges(graph)
    expect(edges).toBe(9)
  })

  it('should verify Turan graph is K_{r+1}-free', () => {
    const graph = turanGraph(6, 2)
    expect(containsCompleteSubgraph(graph, 3)).toBe(false)
  })
  it('should verify Mantel theorem', () => {
    expect(mantelTheorem(4)).toBe(4)
    expect(mantelTheorem(5)).toBe(6)
    expect(mantelTheorem(6)).toBe(9)
  })
  it('should compute Erdos-Stone bound', () => {
    expect(erdosStone(10, 3)).toBe(25)
  })
  it('should compute LIS', () => {
    expect(longestIncreasing([1, 2, 3, 4, 5])).toBe(5)
    expect(longestIncreasing([5, 4, 3, 2, 1])).toBe(1)
    expect(longestIncreasing([3, 1, 4, 2])).toBe(2)
  })

  it('should compute LDS', () => {
    expect(longestDecreasing([5, 4, 3, 2, 1])).toBe(5)
    expect(longestDecreasing([1, 2, 3, 4, 5])).toBe(1)
  })
  it('should compute chromatic number', () => {
    const k3 = [[1, 2], [0, 2], [0, 1]]
    expect(chromaticNumber(k3)).toBe(3)
    const bipartite = [[3], [2], [1], [0]]
    expect(chromaticNumber(bipartite)).toBe(2)
  })
  it('should compute van der Waerden numbers', () => {
    expect(vanDerWaerdenNumber(2, 2)).toBe(3)
    expect(vanDerWaerdenNumber(3, 2)).toBe(9)
  })
  it('should check monochromatic complete subgraph', () => {
    const allRed = (_i: number, _j: number) => 0
    expect(hasMonochromaticComplete(5, 3, allRed)).toBe(true)
    const alternating = (i: number, j: number) => (i + j) % 2
    expect(hasMonochromaticComplete(4, 3, alternating)).toBe(false)
  })
  it('should pass all theorem tests', () => {
    const results = runExtremalCombinatoricsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
