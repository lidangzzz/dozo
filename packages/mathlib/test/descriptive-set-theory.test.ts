/**
 * Tests for Descriptive Set Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createDescriptiveSetTheoryEnv,
  discreteTopology,
  sierpinskiTopology,
  isOpen,
  isClosed,
  borelSigmaAlgebra,
  borelRank,
  isContinuous,
  continuousImage,
  verifySuslinTheorem,
  cantorSpace,
  natMetric,
  verifyTriangleInequality,
  verifyMetricPositivity,
  verifyMetricSymmetry,
  isIsolated,
  isPerfectSet,
  verifyPerfectSetPropertyDiscrete,
  isDense,
  isNowhereDense,
  computeClosure,
  computeInterior,
  isMeager,
  verifyBaireCategory,
  verifyWadgeLemma,
  baireSpaceFinitary,
  runDescriptiveSetTheoryTheorems,
} from '../src/SetTheory/DescriptiveSetTheory'

describe('Descriptive Set Theory', () => {
  it('should create environment', () => {
    const env = createDescriptiveSetTheoryEnv()
    expect(env.has('BorelSet')).toBe(true)
    expect(env.has('AnalyticSet')).toBe(true)
    expect(env.has('PolishSpace')).toBe(true)
    expect(env.has('BaireSpace')).toBe(true)
    expect(env.has('WadgeHierarchy')).toBe(true)
  })

  // Topological spaces
  it('should create discrete topology', () => {
    const disc = discreteTopology(3)
    expect(disc.points).toEqual([0, 1, 2])
    expect(disc.openSets.length).toBe(8) // 2^3
  })

  it('should create Sierpinski topology', () => {
    const sierp = sierpinskiTopology()
    expect(sierp.points).toEqual([0, 1])
    expect(sierp.openSets.length).toBe(3)
  })

  it('should detect open and closed sets in Sierpinski space', () => {
    const sierp = sierpinskiTopology()
    expect(isOpen(sierp, [])).toBe(true)
    expect(isOpen(sierp, [0])).toBe(true)
    expect(isOpen(sierp, [0, 1])).toBe(true)
    expect(isOpen(sierp, [1])).toBe(false)

    expect(isClosed(sierp, [])).toBe(true)
    expect(isClosed(sierp, [1])).toBe(true) // complement of {0} is {1}
    expect(isClosed(sierp, [0, 1])).toBe(true)
  })

  it('should compute Borel sigma-algebra', () => {
    const disc = discreteTopology(3)
    const borel = borelSigmaAlgebra(disc)
    expect(borel.length).toBe(8) // power set for discrete
  })

  it('should compute Borel rank', () => {
    const disc = discreteTopology(3)
    expect(borelRank(disc, [])).toBe(1) // open in discrete topology
    expect(borelRank(disc, [0, 1, 2])).toBe(1) // open in discrete topology
  })

  // Analytic sets
  it('should check continuity', () => {
    const disc = discreteTopology(3)
    expect(isContinuous(disc, disc, (x: number) => x)).toBe(true)
    expect(isContinuous(disc, disc, (_x: number) => 0)).toBe(true)
    expect(isContinuous(disc, disc, (x: number) => x * 2)).toBe(true)
  })

  it('should compute continuous image', () => {
    const disc = discreteTopology(3)
    const image = continuousImage(disc, (x: number) => 0)
    expect(image).toEqual([0])
  })

  it('should verify Suslin theorem for finite spaces', () => {
    const disc = discreteTopology(3)
    expect(verifySuslinTheorem(disc)).toBe(true)
  })

  // Polish spaces
  it('should verify Cantor space metric', () => {
    const cs = cantorSpace(2)
    expect(cs.points.length).toBe(4) // 2^2 = 4 binary strings of length 2
    expect(cs.dist(0, 0)).toBe(0)
    expect(cs.dist(0, 3)).toBeGreaterThan(0)
    expect(verifyTriangleInequality(cs)).toBe(true)
    expect(verifyMetricPositivity(cs)).toBe(true)
    expect(verifyMetricSymmetry(cs)).toBe(true)
  })

  it('should verify natural number metric', () => {
    expect(verifyTriangleInequality(natMetric)).toBe(true)
    expect(verifyMetricPositivity(natMetric)).toBe(true)
    expect(verifyMetricSymmetry(natMetric)).toBe(true)
  })

  // Perfect set property
  it('should detect isolated points', () => {
    const disc = discreteTopology(3)
    expect(isIsolated(disc, 0, [0])).toBe(true) // {0} is open in discrete topology
    expect(isIsolated(disc, 0, [0, 1])).toBe(true) // {0} is open
  })

  it('should detect perfect sets', () => {
    const sierp = sierpinskiTopology()
    // In Sierpinski, {0,1} is closed, but both points are isolated? Let's check
    // {0} is open, so 0 is isolated. {0,1} has 0 isolated. So not perfect.
    expect(isPerfectSet(sierp, [0, 1])).toBe(false)
  })

  it('should verify perfect set property for discrete', () => {
    expect(verifyPerfectSetPropertyDiscrete(3)).toBe(true)
  })

  // Baire category
  it('should detect dense sets', () => {
    const sierp = sierpinskiTopology()
    expect(isDense(sierp, [0, 1])).toBe(true)
    expect(isDense(sierp, [0])).toBe(true) // intersects {0}, {0,1}
    expect(isDense(sierp, [1])).toBe(false) // doesn't intersect {0}
  })

  it('should compute closure', () => {
    const sierp = sierpinskiTopology()
    // In Sierpinski space, {1} is closed (complement of {0} which is open)
    // So closure of {1} = {1}
    expect(computeClosure(sierp, [1])).toEqual([1])
    // {0} is open, and also closed since it's the complement of {1} which... wait
    // Complement of {0} = {1}, and {1} is not open. So {0} is not closed.
    // Closure of {0}: check if 1 is in the closure
    // Every open set containing 1 = only {0,1}. Does {0,1} ∩ {0} ≠ ∅? Yes.
    // So closure of {0} = {0, 1}
    expect(computeClosure(sierp, [0])).toEqual([0, 1])
  })

  it('should compute interior', () => {
    const sierp = sierpinskiTopology()
    expect(computeInterior(sierp, [1])).toEqual([])
    expect(computeInterior(sierp, [0])).toEqual([0])
    expect(computeInterior(sierp, [0, 1])).toEqual([0, 1])
  })

  it('should detect nowhere dense sets', () => {
    const sierp = sierpinskiTopology()
    // {1} has closure {1}, interior of closure = interior({1}) = {} (since {1} is not open)
    // So {1} IS nowhere dense
    expect(isNowhereDense(sierp, [1])).toBe(true)
    // Empty set is nowhere dense
    expect(isNowhereDense(sierp, [])).toBe(true)
    // {0} has closure {0,1}, interior of closure = interior({0,1}) = {0,1} (non-empty)
    // So {0} is NOT nowhere dense
    expect(isNowhereDense(sierp, [0])).toBe(false)
  })

  it('should verify Baire category theorem', () => {
    const disc = discreteTopology(3)
    expect(verifyBaireCategory(disc)).toBe(true)
    const sierp = sierpinskiTopology()
    expect(verifyBaireCategory(sierp)).toBe(true)
  })

  // Wadge hierarchy
  it('should verify Wadge lemma for discrete spaces', () => {
    const disc = discreteTopology(3)
    expect(verifyWadgeLemma(disc)).toBe(true)
  })

  // Baire space
  it('should build finitary Baire space', () => {
    const bs = baireSpaceFinitary(2, 2)
    expect(bs.sequences.length).toBe(4) // 2^2
    expect(bs.topology.points.length).toBe(4)
  })

  it('should pass all descriptive set theory theorem tests', () => {
    const results = runDescriptiveSetTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem ${r.name} failed`).toBe(true)
    })
  })
})
