/**
 * Tests for Topology (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createTopologyEnv,
  discreteTopology,
  trivialTopology,
  openBall,
  unionOpenSetsOpen,
  intersectionOpenSetsOpen,
  isContinuous,
  isCompact,
  isConnected,
  empty_is_open,
  full_is_open,
  closure_contains_set,
  interior_subset,
  boundary_subset_closure,
  closure_is_closed,
  continuous_identity,
  runTopologyTheorems
} from '../src/Topology/Basic'

describe('Topology', () => {
  it('should create environment', () => {
    const env = createTopologyEnv()
    expect(env.has('TopologicalSpace')).toBe(true)
    expect(env.has('Continuous')).toBe(true)
    expect(env.has('Open')).toBe(true)
  })

  it('should have discrete topology where every set is open', () => {
    const top = discreteTopology<number>()
    expect(top.isOpen(new Set())).toBe(true)
    expect(top.isOpen(new Set([1, 2, 3]))).toBe(true)
    expect(top.isClosed(new Set([1, 2, 3]))).toBe(true)
  })

  it('should have trivial topology', () => {
    const universe = new Set([1, 2, 3])
    const top = trivialTopology(universe)
    expect(top.isOpen(new Set())).toBe(true)
    expect(top.isOpen(universe)).toBe(true)
    expect(top.isOpen(new Set([1]))).toBe(false)
  })

  it('should compute closure', () => {
    const top = discreteTopology<number>()
    const s = new Set([1, 2, 3])
    const cl = top.closure(s)
    expect(cl.has(1)).toBe(true)
    expect(cl.has(2)).toBe(true)
    expect(cl.has(3)).toBe(true)
  })

  it('should compute interior', () => {
    const top = discreteTopology<number>()
    const s = new Set([1, 2, 3])
    const interior = top.interior(s)
    expect(interior.has(1)).toBe(true)
    expect(interior.has(2)).toBe(true)
  })

  it('should compute boundary', () => {
    const top = discreteTopology<number>()
    const s = new Set([1, 2])
    const boundary = top.boundary(s)
    // In discrete topology, boundary is empty
    expect(boundary.size).toBe(0)
  })

  it('should create open balls', () => {
    const ball = openBall(0, 1)
    expect(ball.size).toBeGreaterThan(0)
    // Ball should contain points near center
    let hasNearCenter = false
    for (const x of ball) {
      if (Math.abs(x) < 0.1) hasNearCenter = true
    }
    expect(hasNearCenter).toBe(true)
  })

  it('should verify union of open sets is open', () => {
    const top = discreteTopology<number>()
    const sets = [new Set([1, 2]), new Set([3, 4]), new Set([5])]
    expect(unionOpenSetsOpen(top, sets)).toBe(true)
  })

  it('should verify intersection of open sets is open', () => {
    const top = discreteTopology<number>()
    expect(intersectionOpenSetsOpen(top, new Set([1, 2, 3]), new Set([2, 3, 4]))).toBe(true)
  })

  it('should check continuity', () => {
    const top = discreteTopology<number>()
    const domain = new Set([1, 2, 3])
    const f = (x: number) => x * 2
    expect(isContinuous(top, top, f, domain, [new Set([2, 4, 6])])).toBe(true)
  })

  it('should check compactness', () => {
    const top = discreteTopology<number>()
    const s = new Set([1, 2, 3])
    expect(isCompact(top, s, [s])).toBe(true)
  })

  it('should check connectedness', () => {
    const s = new Set([1, 2, 3])
    expect(isConnected(s, (a, b) => Math.abs(a - b) > 2)).toBe(true)
  })

  it('should satisfy empty set is open', () => {
    const top = discreteTopology<number>()
    expect(empty_is_open(top)).toBe(true)
  })

  it('should satisfy full set is open', () => {
    const top = discreteTopology<number>()
    const universe = new Set([1, 2, 3])
    expect(full_is_open(top, universe)).toBe(true)
  })

  it('should satisfy closure contains set', () => {
    const top = discreteTopology<number>()
    expect(closure_contains_set(top, new Set([1, 2]))).toBe(true)
  })

  it('should satisfy interior subset', () => {
    const top = discreteTopology<number>()
    expect(interior_subset(top, new Set([1, 2, 3]))).toBe(true)
  })

  it('should satisfy boundary subset of closure', () => {
    const top = discreteTopology<number>()
    expect(boundary_subset_closure(top, new Set([1, 2]))).toBe(true)
  })

  it('should satisfy closure is closed', () => {
    const top = discreteTopology<number>()
    expect(closure_is_closed(top, new Set([1, 2]))).toBe(true)
  })

  it('should satisfy continuous identity', () => {
    const top = discreteTopology<number>()
    expect(continuous_identity(top, new Set([1, 2, 3]))).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runTopologyTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
