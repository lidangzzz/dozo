/**
 * Tests for Algebraic Topology (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicTopologyEnv,
  createSimplicialComplex,
  boundary,
  eulerCharacteristic,
  simplicialHomology,
  fundamentalGroup,
  isSimplyConnected,
  isContractible,
  universalCover,
  coveringMap,
  circleComplex,
  sphereComplex,
  torusComplex,
  projectivePlaneComplex,
  brouwerFixedPoint,
  borsukUlamCheck,
  lefschetzNumber,
  runAlgebraicTopologyTheorems
} from '../src/Topology/AlgebraicTopology'

describe('Algebraic Topology', () => {
  it('should create environment', () => {
    const env = createAlgebraicTopologyEnv()
    expect(env.has('SimplicialComplex')).toBe(true)
    expect(env.has('FundamentalGroup')).toBe(true)
    expect(env.has('Homology')).toBe(true)
  })

  it('should create a simplicial complex', () => {
    const vertices = [[0, 0], [1, 0], [0, 1]]
    const simplices = [[0, 1], [1, 2], [0, 2]]
    const sc = createSimplicialComplex(vertices, simplices)
    expect(sc.dim).toBe(1)
    expect(sc.vertices.length).toBe(3)
    expect(sc.simplices.length).toBe(3)
  })

  it('should compute boundary of a simplex', () => {
    // Boundary of a triangle (2-simplex) has 3 edges
    const bd = boundary([0, 1, 2])
    expect(bd.length).toBe(3)
    expect(bd[0]).toEqual([1, 2])
    expect(bd[1]).toEqual([0, 2])
    expect(bd[2]).toEqual([0, 1])

    // Boundary of an edge has 2 vertices
    const bdEdge = boundary([0, 1])
    expect(bdEdge.length).toBe(2)

    // Boundary of a vertex is empty
    const bdPt = boundary([0])
    expect(bdPt.length).toBe(0)
  })

  it('should compute Euler characteristic', () => {
    // S^1 (3 vertices, 3 edges): chi = 3 - 3 = 0
    const circle = circleComplex()
    expect(eulerCharacteristic(circle)).toBe(0)

    // S^2 (4 vertices, 6 edges, 4 triangles): chi = 4 - 6 + 4 = 2
    const sphere = sphereComplex()
    expect(eulerCharacteristic(sphere)).toBe(2)
  })

  it('should compute Betti numbers for circle', () => {
    const circle = circleComplex()
    const betti = simplicialHomology(circle)
    // S^1: b_0 = 1 (connected), b_1 = 1 (one loop)
    expect(betti[0]).toBe(1)
    expect(betti[1]).toBe(1)
  })

  it('should compute Betti numbers for sphere', () => {
    const sphere = sphereComplex()
    const betti = simplicialHomology(sphere)
    // S^2: b_0 = 1, b_1 = 0, b_2 = 1
    expect(betti[0]).toBe(1)
    expect(betti.length > 1 ? betti[1] : 0).toBe(0)
    expect(betti.length > 2 ? betti[2] : 0).toBe(1)
  })

  it('should compute fundamental group of circle', () => {
    const circle = circleComplex()
    const pi1 = fundamentalGroup(circle)
    // S^1 has pi_1 = Z, at least one generator
    expect(pi1.generators.length).toBeGreaterThanOrEqual(1)
  })

  it('should compute fundamental group of sphere (trivial)', () => {
    const sphere = sphereComplex()
    // S^2 is simply connected: pi_1 = 0
    // Verify via H_1 = 0 (abelianization of pi_1)
    expect(isSimplyConnected(sphere)).toBe(true)
    // The presentation may have generators but relations make them trivial
    const pi1 = fundamentalGroup(sphere)
    expect(pi1.relations.length).toBeGreaterThan(0)
  })

  it('should detect simply connected spaces', () => {
    const sphere = sphereComplex()
    const circle = circleComplex()
    expect(isSimplyConnected(sphere)).toBe(true)
    expect(isSimplyConnected(circle)).toBe(false)
  })

  it('should detect contractible spaces', () => {
    // A single point is contractible
    const point = createSimplicialComplex([[0, 0]], [[0]])
    expect(isContractible(point)).toBe(true)

    // Circle is not contractible
    const circle = circleComplex()
    expect(isContractible(circle)).toBe(false)
  })

  it('should construct specific complexes with correct structure', () => {
    const circle = circleComplex()
    expect(circle.vertices.length).toBe(3)
    expect(circle.simplices.length).toBe(6)  // 3 vertices + 3 edges
    expect(circle.dim).toBe(1)

    const sphere = sphereComplex()
    expect(sphere.vertices.length).toBe(4)
    expect(sphere.simplices.length).toBe(14) // 4 vertices + 6 edges + 4 triangles
    expect(sphere.dim).toBe(2)

    const torus = torusComplex()
    expect(torus.vertices.length).toBe(7)
    expect(torus.dim).toBe(2)

    const rp2 = projectivePlaneComplex()
    expect(rp2.vertices.length).toBe(6)
    expect(rp2.dim).toBe(2)
  })

  it('should compute covering spaces', () => {
    const circle = circleComplex()
    const cover = universalCover(circle)
    // Universal cover of S^1 is R (approximated with multiple sheets)
    expect(cover.vertices.length).toBeGreaterThan(circle.vertices.length)

    const cMap = coveringMap(cover, circle)
    expect(cMap.vertexMap.length).toBe(cover.vertices.length)
    // Every vertex maps back to the base
    for (const v of cMap.vertexMap) {
      expect(v).toBeGreaterThanOrEqual(0)
      expect(v).toBeLessThan(circle.vertices.length)
    }
  })

  it('should verify Brouwer fixed point for identity map', () => {
    // Identity map on D^2: every point is a fixed point
    const hasFixed = brouwerFixedPoint(
      (p: number[]) => [p[0], p[1]],
      50
    )
    expect(hasFixed).toBe(true)
  })

  it('should verify Brouwer fixed point for contraction', () => {
    // f(x) = x/2 has fixed point at origin
    const hasFixed = brouwerFixedPoint(
      (p: number[]) => [p[0] * 0.5, p[1] * 0.5],
      50
    )
    expect(hasFixed).toBe(true)
  })

  it('should verify Borsuk-Ulam theorem', () => {
    // f(x,y) = x on S^1 -> R: exists x with f(x) = f(-x)
    const holds = borsukUlamCheck(
      (p: number[]) => [p[0]],
      100
    )
    expect(holds).toBe(true)

    // f(x,y) = y
    const holdsY = borsukUlamCheck(
      (p: number[]) => [p[1]],
      100
    )
    expect(holdsY).toBe(true)
  })

  it('should compute Lefschetz number equal to Euler characteristic for identity', () => {
    const sphere = sphereComplex()
    const circle = circleComplex()
    // For identity map, Lefschetz number = Euler characteristic
    expect(lefschetzNumber(sphere)).toBe(eulerCharacteristic(sphere))
    expect(lefschetzNumber(circle)).toBe(eulerCharacteristic(circle))
  })

  it('should confirm Lefschetz number of sphere is nonzero', () => {
    const sphere = sphereComplex()
    // chi(S^2) = 2 != 0, so every map homotopic to identity has a fixed point
    expect(lefschetzNumber(sphere)).not.toBe(0)
  })

  it('should pass all algebraic topology theorem tests', () => {
    const results = runAlgebraicTopologyTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
