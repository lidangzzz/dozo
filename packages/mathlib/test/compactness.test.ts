/**
 * Tests for Compactness / Connectedness topology module
 */

import { describe, it, expect } from 'vitest'
import {
  createCompactnessEnv,
  isCompact,
  isSequentiallyCompact,
  isConnected,
  isTotallyBounded,
  isComplete,
  heineBorel,
  bolzanoWeierstrass,
  finiteSubcover,
  isPathConnected,
  runCompactnessTheorems,
} from '../src/Topology/Compactness'

const EPS = 1e-8

const eucDist = (a: number[], b: number[]): number => {
  let sum = 0
  for (let i = 0; i < Math.max(a.length, b.length); i++) {
    const d = (a[i] || 0) - (b[i] || 0)
    sum += d * d
  }
  return Math.sqrt(sum)
}

describe('Compactness & Connectedness', () => {
  // --- Environment ---
  it('should create environment with Compact, Connected, Separable', () => {
    const env = createCompactnessEnv()
    expect(env.has('Compact')).toBe(true)
    expect(env.has('Connected')).toBe(true)
    expect(env.has('Separable')).toBe(true)
  })

  // --- isCompact ---
  it('should recognise a compact finite set (single cover element)', () => {
    const pts = [[0, 0], [1, 0], [0, 1], [1, 1]]
    expect(isCompact(pts, eucDist, [pts])).toBe(true)
  })

  it('should recognise compactness with multi-element cover', () => {
    const pts = [[0, 0], [1, 0], [0, 1], [1, 1]]
    const cover = [
      [[0, 0], [1, 0]],
      [[0, 1], [1, 1]],
      [[0, 0], [1, 1]],
    ]
    expect(isCompact(pts, eucDist, cover)).toBe(true)
  })

  it('should return false when cover does not cover all points', () => {
    const pts = [[0, 0], [1, 1], [2, 2]]
    const cover = [
      [[0, 0]],
      [[1, 1]],
      // no cover element for [2, 2]
    ]
    expect(isCompact(pts, eucDist, cover)).toBe(false)
  })

  // --- finiteSubcover ---
  it('should extract a finite subcover', () => {
    const pts = [[0, 0], [1, 0], [2, 0], [3, 0]]
    const cover = [
      [[0, 0], [1, 0]],
      [[1, 0], [2, 0]],
      [[2, 0], [3, 0]],
      [[0, 0], [3, 0]],
    ]
    const sub = finiteSubcover(cover, pts)
    expect(sub).not.toBeNull()
    expect(sub!.length).toBeLessThanOrEqual(cover.length)
    // The subcover must actually cover all points
    const covered = new Set<string>()
    for (const s of sub!) for (const p of s) covered.add(JSON.stringify(p))
    for (const p of pts) expect(covered.has(JSON.stringify(p))).toBe(true)
  })

  it('should return null when no subcover exists', () => {
    const pts = [[0, 0], [5, 5]]
    const cover = [[[0, 0]]] // does not cover [5, 5]
    expect(finiteSubcover(cover, pts)).toBeNull()
  })

  it('should handle empty point set', () => {
    expect(finiteSubcover([], [])).toEqual([])
  })

  // --- isConnected ---
  it('should recognise a connected line graph', () => {
    const pts = [0, 1, 2, 3, 4]
    expect(isConnected(pts, (a, b) => Math.abs(a - b) === 1)).toBe(true)
  })

  it('should recognise a disconnected graph', () => {
    const pts = [0, 1, 10, 11]
    expect(isConnected(pts, (a, b) => Math.abs(a - b) === 1)).toBe(false)
  })

  it('should treat a single point as connected', () => {
    expect(isConnected([42], () => false)).toBe(true)
  })

  it('should treat empty set as connected', () => {
    expect(isConnected([], () => false)).toBe(true)
  })

  // --- isPathConnected ---
  it('should recognise a path-connected graph', () => {
    const pts = [0, 1, 2, 3]
    expect(isPathConnected(pts, (a, b) => Math.abs(a - b) === 1)).toBe(true)
  })

  it('should match connectivity result for finite discrete graphs', () => {
    const pts = ['A', 'B', 'C']
    const adj = (a: string, b: string) =>
      (a === 'A' && b === 'B') || (b === 'A' && a === 'B') ||
      (a === 'B' && b === 'C') || (b === 'B' && a === 'C')
    expect(isPathConnected(pts, adj)).toBe(isConnected(pts, adj))
  })

  // --- isTotallyBounded ---
  it('should confirm total boundedness for a bounded 2D grid', () => {
    const pts: number[][] = []
    for (let x = 0; x <= 5; x++)
      for (let y = 0; y <= 5; y++)
        pts.push([x, y])
    expect(isTotallyBounded(pts, eucDist, 2)).toBe(true)
  })

  it('should handle empty set as totally bounded', () => {
    expect(isTotallyBounded([], eucDist, 1)).toBe(true)
  })

  it('should return false for non-positive epsilon', () => {
    expect(isTotallyBounded([[0, 0]], eucDist, 0)).toBe(false)
    expect(isTotallyBounded([[0, 0]], eucDist, -1)).toBe(false)
  })

  // --- isComplete ---
  it('should confirm completeness for convergent Cauchy sequences', () => {
    const seqs: number[][][] = [
      [[0, 0], [0.5, 0.5], [0.75, 0.75], [0.9, 0.9], [1, 1]],
    ]
    expect(isComplete(seqs, eucDist)).toBe(true)
  })

  // --- isSequentiallyCompact ---
  it('should confirm sequential compactness for a clusterable sequence', () => {
    const seq = [[0, 0], [0.1, 0.1], [0.05, 0.05], [0.2, 0.2], [0.15, 0.15]]
    expect(isSequentiallyCompact(seq, eucDist)).toBe(true)
  })

  it('should confirm sequential compactness for short sequences', () => {
    expect(isSequentiallyCompact([[0, 0]], eucDist)).toBe(true)
    expect(isSequentiallyCompact([[0, 0], [1, 1]], eucDist)).toBe(true)
  })

  // --- heineBorel ---
  it('should pass Heine-Borel for a closed bounded subset of R^2', () => {
    const pts = [[0, 0], [1, 0], [0, 1], [1, 1]]
    expect(heineBorel(pts, 2)).toBe(true)
  })

  it('should fail Heine-Borel when a point exceeds maxDim', () => {
    const pts = [[0, 0, 0], [1, 1, 1]]
    expect(heineBorel(pts, 2)).toBe(false)
  })

  // --- bolzanoWeierstrass ---
  it('should find convergent subsequence for a bounded sequence', () => {
    const seq = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8]
    expect(bolzanoWeierstrass(seq)).toBe(true)
  })

  it('should handle monotone sequences', () => {
    expect(bolzanoWeierstrass([1, 2, 3, 4, 5])).toBe(true)
  })

  it('should handle single-element sequences', () => {
    expect(bolzanoWeierstrass([42])).toBe(true)
  })

  // --- runCompactnessTheorems ---
  it('should pass all compactness theorem tests', () => {
    const results = runCompactnessTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `theorem "${r.name}" should hold`).toBe(true)
    }
  })
})
