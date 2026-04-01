/**
 * Tests for Homotopy Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createHomotopyEnv,
  fundamentalGroupCircle,
  fundamentalGroupDisk,
  fundamentalGroupSphere,
  windingNumber,
  arePathsHomotopic,
  straightPath,
  circularPath,
  isContractible,
  isContractiblePointSet,
  isSimplyConnected,
  createSimplicialComplex,
  eulerCharacteristic,
  eulerCharacteristicFromBetti,
  bettiNumbers,
  boundary,
  vanKampenCheck,
  circleCoveringMap,
  verifyCoveringMap,
  liftPath,
  verifyPathLifting,
  homotopyEquivalent,
  brouwerFixedPoint,
  borsukUlamCheck,
  circleComplex,
  sphereComplex,
  diskComplex,
  pointComplex,
  torusComplex,
  runHomotopyTheorems,
} from '../src/Topology/Homotopy'

describe('Homotopy', () => {
  // ---- Environment ----
  it('should create the Homotopy environment with correct axioms', () => {
    const env = createHomotopyEnv()
    expect(env.has('Homotopy')).toBe(true)
    expect(env.has('FundamentalGroup')).toBe(true)
    expect(env.has('HomotopyGroup')).toBe(true)
  })

  // ---- Fundamental Groups of Standard Spaces ----
  it('should identify pi_1(S^1) = Z', () => {
    const pi1 = fundamentalGroupCircle()
    expect(pi1.isomorphicTo).toBe('Z')
    expect(pi1.abelian).toBe(true)
  })

  it('should identify pi_1(D^2) = 0 (trivial)', () => {
    const pi1 = fundamentalGroupDisk()
    expect(pi1.isomorphicTo).toBe('0')
    expect(pi1.abelian).toBe(true)
  })

  it('should identify pi_1(S^n) = 0 for n > 1', () => {
    expect(fundamentalGroupSphere(2).isomorphicTo).toBe('0')
    expect(fundamentalGroupSphere(3).isomorphicTo).toBe('0')
    expect(fundamentalGroupSphere(10).isomorphicTo).toBe('0')
  })

  it('should fall back to circle for pi_1(S^1)', () => {
    expect(fundamentalGroupSphere(1).isomorphicTo).toBe('Z')
  })

  // ---- Winding Number ----
  it('should compute winding number 1 for a unit circle around origin', () => {
    const path: number[][] = []
    for (let i = 0; i <= 100; i++) {
      const t = (2 * Math.PI * i) / 100
      path.push([Math.cos(t), Math.sin(t)])
    }
    expect(windingNumber(path, [0, 0])).toBe(1)
  })

  it('should compute winding number 2 for a double-wrapped path', () => {
    const path: number[][] = []
    for (let i = 0; i <= 200; i++) {
      const t = (2 * Math.PI * i) / 100
      path.push([Math.cos(t), Math.sin(t)])
    }
    expect(windingNumber(path, [0, 0])).toBe(2)
  })

  it('should compute winding number -1 for reversed circle', () => {
    const path: number[][] = []
    for (let i = 0; i <= 100; i++) {
      const t = (2 * Math.PI * i) / 100
      path.push([Math.cos(t), Math.sin(t)])
    }
    path.reverse()
    expect(windingNumber(path, [0, 0])).toBe(-1)
  })

  it('should compute winding number 0 for a point outside', () => {
    const path: number[][] = []
    for (let i = 0; i <= 100; i++) {
      const t = (2 * Math.PI * i) / 100
      path.push([Math.cos(t), Math.sin(t)])
    }
    expect(windingNumber(path, [5, 5])).toBe(0)
  })

  it('should compute winding number 0 for a straight line (non-closed)', () => {
    const path = straightPath([0, 0], [1, 0], 10)
    expect(windingNumber(path, [0.5, 0])).toBe(0)
  })

  it('should compute winding number 3 for triple-wrapped path', () => {
    const path = circularPath([0, 0], 1, 3, 300)
    expect(windingNumber(path, [0, 0])).toBe(3)
  })

  // ---- Homotopy of Paths ----
  it('should find identical paths homotopic', () => {
    const p1 = straightPath([0, 0], [1, 1], 10)
    const p2 = straightPath([0, 0], [1, 1], 10)
    expect(arePathsHomotopic(p1, p2, new Set())).toBe(true)
  })

  it('should reject paths with different endpoints', () => {
    const p1 = straightPath([0, 0], [1, 1], 10)
    const p2 = straightPath([0, 0], [2, 2], 10)
    expect(arePathsHomotopic(p1, p2, new Set())).toBe(false)
  })

  it('should reject paths with different start points', () => {
    const p1 = straightPath([0, 0], [1, 1], 10)
    const p2 = straightPath([1, 0], [1, 1], 10)
    expect(arePathsHomotopic(p1, p2, new Set())).toBe(false)
  })

  it('should accept empty paths as homotopic', () => {
    expect(arePathsHomotopic([], [], new Set())).toBe(true)
  })

  it('should reject paths of different lengths', () => {
    const p1 = straightPath([0, 0], [1, 1], 10)
    const p2 = straightPath([0, 0], [1, 1], 5)
    expect(arePathsHomotopic(p1, p2, new Set())).toBe(false)
  })

  // ---- Path Generators ----
  it('should generate straight paths with correct endpoints', () => {
    const p = straightPath([0, 0], [3, 4], 5)
    expect(p.length).toBe(6) // 0..5 inclusive
    expect(p[0][0]).toBeCloseTo(0)
    expect(p[0][1]).toBeCloseTo(0)
    expect(p[5][0]).toBeCloseTo(3)
    expect(p[5][1]).toBeCloseTo(4)
  })

  it('should generate circular paths', () => {
    const p = circularPath([0, 0], 1, 1, 100)
    expect(p.length).toBe(101)
    // Start and end should be close for winding number 1
    expect(p[0][0]).toBeCloseTo(1)
    expect(p[0][1]).toBeCloseTo(0)
  })

  // ---- Contractible Spaces ----
  it('should detect a single point as contractible', () => {
    expect(isContractible(pointComplex())).toBe(true)
  })

  it('should detect a disk (filled triangle) as contractible', () => {
    expect(isContractible(diskComplex())).toBe(true)
  })

  it('should detect the circle as not contractible', () => {
    expect(isContractible(circleComplex())).toBe(false)
  })

  it('should detect the sphere as not contractible', () => {
    expect(isContractible(sphereComplex())).toBe(false)
  })

  it('should detect convex point sets as contractible', () => {
    expect(isContractiblePointSet([[0, 0]])).toBe(true)
    expect(isContractiblePointSet([[0, 0], [1, 0]])).toBe(true)
    expect(isContractiblePointSet([])).toBe(true)
  })

  // ---- Simply Connected ----
  it('should detect the sphere as simply connected', () => {
    expect(isSimplyConnected(sphereComplex())).toBe(true)
  })

  it('should detect the disk as simply connected', () => {
    expect(isSimplyConnected(diskComplex())).toBe(true)
  })

  it('should detect a point as simply connected', () => {
    expect(isSimplyConnected(pointComplex())).toBe(true)
  })

  it('should detect the circle as not simply connected', () => {
    expect(isSimplyConnected(circleComplex())).toBe(false)
  })

  // ---- Simplicial Complex Construction ----
  it('should create simplicial complexes with correct dimensions', () => {
    expect(circleComplex().dim).toBe(1)
    expect(sphereComplex().dim).toBe(2)
    expect(diskComplex().dim).toBe(2)
    expect(pointComplex().dim).toBe(0)
    expect(torusComplex().dim).toBe(2)
  })

  it('should compute boundary correctly', () => {
    expect(boundary([0, 1, 2]).length).toBe(3)
    expect(boundary([0, 1]).length).toBe(2)
    expect(boundary([0]).length).toBe(0)
  })

  // ---- Euler Characteristic ----
  it('should compute chi(S^1) = 0', () => {
    expect(eulerCharacteristic(circleComplex())).toBe(0)
  })

  it('should compute chi(S^2) = 2', () => {
    expect(eulerCharacteristic(sphereComplex())).toBe(2)
  })

  it('should compute chi(D^2) = 1', () => {
    expect(eulerCharacteristic(diskComplex())).toBe(1)
  })

  it('should compute chi(point) = 1', () => {
    expect(eulerCharacteristic(pointComplex())).toBe(1)
  })

  it('should agree between direct and Betti-based Euler characteristic', () => {
    const circle = circleComplex()
    const sphere = sphereComplex()
    const disk = diskComplex()
    expect(eulerCharacteristic(circle)).toBe(eulerCharacteristicFromBetti(circle))
    expect(eulerCharacteristic(sphere)).toBe(eulerCharacteristicFromBetti(sphere))
    expect(eulerCharacteristic(disk)).toBe(eulerCharacteristicFromBetti(disk))
  })

  // ---- Betti Numbers ----
  it('should compute Betti numbers for the circle: b0=1, b1=1', () => {
    const b = bettiNumbers(circleComplex())
    expect(b[0]).toBe(1)
    expect(b[1]).toBe(1)
  })

  it('should compute Betti numbers for the sphere: b0=1, b1=0, b2=1', () => {
    const b = bettiNumbers(sphereComplex())
    expect(b[0]).toBe(1)
    expect(b.length > 1 ? b[1] : 0).toBe(0)
    expect(b.length > 2 ? b[2] : 0).toBe(1)
  })

  it('should compute Betti numbers for the disk: b0=1, rest=0', () => {
    const b = bettiNumbers(diskComplex())
    expect(b[0]).toBe(1)
    expect(b.length > 1 ? b[1] : 0).toBe(0)
    expect(b.length > 2 ? b[2] : 0).toBe(0)
  })

  it('should compute Betti numbers for a point: b0=1', () => {
    const b = bettiNumbers(pointComplex())
    expect(b[0]).toBe(1)
    expect(b.length).toBe(1)
  })

  // ---- Van Kampen ----
  it('should verify Van Kampen for two contractible sets', () => {
    const tri = createSimplicialComplex(
      [[0, 0], [1, 0], [0, 1]],
      [[0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]]
    )
    expect(vanKampenCheck(tri, tri, tri, tri)).toBe(true)
  })

  it('should verify Van Kampen for two contractible sets covering a contractible space', () => {
    // Two edges overlapping in a vertex: both contractible, intersection is a point (contractible)
    const edge1 = createSimplicialComplex(
      [[0, 0], [1, 0]],
      [[0], [1], [0, 1]]
    )
    const edge2 = createSimplicialComplex(
      [[1, 0], [2, 0]],
      [[0], [1], [0, 1]]
    )
    const intersection = createSimplicialComplex(
      [[1, 0]],
      [[0]]
    )
    const full = createSimplicialComplex(
      [[0, 0], [1, 0], [2, 0]],
      [[0], [1], [2], [0, 1], [1, 2]]
    )
    expect(vanKampenCheck(edge1, edge2, intersection, full)).toBe(true)
  })

  // ---- Covering Spaces ----
  it('should create valid covering maps for the circle', () => {
    const cover3 = circleCoveringMap(3)
    expect(cover3.sheets).toBe(3)
    expect(cover3.baseVertices).toBe(3)
    expect(cover3.totalVertices).toBe(9)
    expect(verifyCoveringMap(cover3)).toBe(true)
  })

  it('should create valid covering maps with 5 sheets', () => {
    const cover5 = circleCoveringMap(5)
    expect(cover5.totalVertices).toBe(15)
    expect(verifyCoveringMap(cover5)).toBe(true)
  })

  it('should reject invalid covering maps', () => {
    // Manually create a bad covering map with uneven fibers
    const badCover = {
      totalVertices: 5,
      baseVertices: 3,
      sheets: 2,
      vertexMap: [0, 1, 1, 2, 0], // fiber: 0->2, 1->2, 2->1 (not uniform)
    }
    expect(verifyCoveringMap(badCover)).toBe(false)
  })

  // ---- Lifting Property ----
  it('should verify path lifting for n=3 sheets', () => {
    expect(verifyPathLifting(3)).toBe(true)
  })

  it('should verify path lifting for n=5 sheets', () => {
    expect(verifyPathLifting(5)).toBe(true)
  })

  it('should compute specific lifts correctly', () => {
    expect(liftPath(1, 0, 3)).toBe(1)
    expect(liftPath(2, 0, 3)).toBe(2)
    expect(liftPath(3, 0, 3)).toBe(0) // wraps around
    expect(liftPath(-1, 1, 3)).toBe(0)
    expect(liftPath(-1, 0, 3)).toBe(2)
    expect(liftPath(0, 2, 5)).toBe(2) // winding 0 => same sheet
  })

  // ---- Homotopy Equivalence ----
  it('should detect point ~ point', () => {
    expect(homotopyEquivalent(pointComplex(), pointComplex())).toBe(true)
  })

  it('should detect disk ~ point (both contractible)', () => {
    expect(homotopyEquivalent(diskComplex(), pointComplex())).toBe(true)
  })

  it('should detect circle !~ point', () => {
    expect(homotopyEquivalent(circleComplex(), pointComplex())).toBe(false)
  })

  it('should detect sphere !~ circle', () => {
    expect(homotopyEquivalent(sphereComplex(), circleComplex())).toBe(false)
  })

  it('should detect circle ~ circle', () => {
    expect(homotopyEquivalent(circleComplex(), circleComplex())).toBe(true)
  })

  // ---- Brouwer Fixed Point ----
  it('should verify Brouwer for the identity map', () => {
    expect(brouwerFixedPoint((p: number[]) => [p[0], p[1]], 50)).toBe(true)
  })

  it('should verify Brouwer for the contraction map', () => {
    expect(brouwerFixedPoint((p: number[]) => [p[0] * 0.5, p[1] * 0.5], 50)).toBe(true)
  })

  it('should verify Brouwer for a map with fixed point at origin', () => {
    expect(brouwerFixedPoint(
      (p: number[]) => [(1 - p[0] * p[0] - p[1] * p[1]) * 0.5, 0],
      100
    )).toBe(true)
  })

  it('should verify Brouwer for a small contraction', () => {
    expect(brouwerFixedPoint(
      (p: number[]) => [p[0] * 0.3 + p[1] * 0.1, -p[0] * 0.1 + p[1] * 0.3],
      100
    )).toBe(true)
  })

  // ---- Borsuk-Ulam ----
  it('should verify Borsuk-Ulam for x-projection', () => {
    expect(borsukUlamCheck((p: number[]) => [p[0]], 100)).toBe(true)
  })

  it('should verify Borsuk-Ulam for y-projection', () => {
    expect(borsukUlamCheck((p: number[]) => [p[1]], 100)).toBe(true)
  })

  it('should verify Borsuk-Ulam for sum projection', () => {
    expect(borsukUlamCheck((p: number[]) => [p[0] + p[1]], 100)).toBe(true)
  })

  it('should verify Borsuk-Ulam for x^2 - 0.5', () => {
    expect(borsukUlamCheck((p: number[]) => [p[0] * p[0] - 0.5], 100)).toBe(true)
  })

  // ---- Comprehensive Theorem Test ----
  it('should pass all homotopy theorem tests', () => {
    const results = runHomotopyTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
