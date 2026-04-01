/**
 * Tests for Graph Theory advanced (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createGraphTheoryEnv,
  emptyGraph,
  addVertex,
  addEdge,
  neighbors,
  degree,
  hasEdge,
  numVertices,
  numEdges,
  adjacencyMatrix,
  isConnected,
  isKConnected,
  isBiconnected,
  areIsomorphic,
  isEulerian,
  hasEulerianPath,
  isHamiltonian,
  hasHamiltonianPath,
  chromaticNumber,
  isKColorable,
  isPlanar,
  completeGraph,
  pathGraph,
  cycleGraph,
  completeBipartiteGraph,
  petersenGraph,
  minimumSpanningTree,
  maximumMatching,
  ramseyCheck,
  graphEigenvalues,
  runGraphTheoryTheorems
} from '../src/Combinatorics/GraphTheory'

describe('Graph Theory', () => {
  it('should create environment', () => {
    const env = createGraphTheoryEnv()
    expect(env.has('Graph')).toBe(true)
    expect(env.has('Vertex')).toBe(true)
    expect(env.has('Edge')).toBe(true)
    expect(env.has('Adjacency')).toBe(true)
    expect(env.has('Path')).toBe(true)
    expect(env.has('Cycle')).toBe(true)
    expect(env.has('Coloring')).toBe(true)
    expect(env.has('Matching')).toBe(true)
    expect(env.has('SpanningTree')).toBe(true)
  })

  // Adjacency matrix
  it('should produce correct adjacency matrix', () => {
    const g = completeGraph(4)
    const A = adjacencyMatrix(g)
    expect(A.length).toBe(4)
    for (let i = 0; i < 4; i++) {
      expect(A[i][i]).toBe(0)
      for (let j = 0; j < 4; j++) {
        if (i !== j) expect(A[i][j]).toBe(1)
      }
    }
  })

  it('should produce symmetric adjacency matrix', () => {
    const g = cycleGraph(5)
    const A = adjacencyMatrix(g)
    for (let i = 0; i < 5; i++) {
      for (let j = 0; j < 5; j++) {
        expect(A[i][j]).toBe(A[j][i])
      }
    }
  })

  // Connectivity
  it('should detect connected graphs', () => {
    expect(isConnected(completeGraph(5))).toBe(true)
    expect(isConnected(pathGraph(5))).toBe(true)
    expect(isConnected(cycleGraph(5))).toBe(true)
  })

  it('should detect disconnected graphs', () => {
    let g = emptyGraph<number>()
    g = addVertex(g, 0)
    g = addVertex(g, 1)
    expect(isConnected(g)).toBe(false)
  })

  it('should detect biconnected graphs', () => {
    expect(isBiconnected(completeGraph(4))).toBe(true)
    expect(isBiconnected(cycleGraph(4))).toBe(true)
    expect(isBiconnected(pathGraph(4))).toBe(false)
  })

  it('should detect k-connectivity', () => {
    // K4 is 3-connected
    expect(isKConnected(completeGraph(4), 3)).toBe(true)
    // K4 is not 4-connected
    expect(isKConnected(completeGraph(4), 4)).toBe(false)
  })

  // Isomorphism
  it('should detect isomorphic graphs', () => {
    expect(areIsomorphic(completeGraph(4), completeGraph(4))).toBe(true)
    expect(areIsomorphic(cycleGraph(4), cycleGraph(4))).toBe(true)
  })

  it('should detect non-isomorphic graphs', () => {
    expect(areIsomorphic(completeGraph(4), cycleGraph(4))).toBe(false)
    expect(areIsomorphic(pathGraph(4), cycleGraph(4))).toBe(false)
  })

  // Eulerian
  it('should detect Eulerian graphs', () => {
    expect(isEulerian(cycleGraph(5))).toBe(true)
    expect(isEulerian(completeGraph(5))).toBe(true) // K5: all degree 4 (even)
    // K4: each vertex has degree 3 (odd), so NOT Eulerian
    expect(isEulerian(completeGraph(4))).toBe(false)
  })

  it('should detect Eulerian paths', () => {
    // Path graph P3 has 2 odd-degree vertices
    expect(hasEulerianPath(pathGraph(3))).toBe(true)
    expect(isEulerian(pathGraph(3))).toBe(false)
    // Cycle graph has all even degrees
    expect(hasEulerianPath(cycleGraph(5))).toBe(true)
    expect(isEulerian(cycleGraph(5))).toBe(true)
  })

  // Hamiltonian
  it('should detect Hamiltonian graphs', () => {
    expect(isHamiltonian(completeGraph(5))).toBe(true)
    expect(isHamiltonian(cycleGraph(5))).toBe(true)
  })

  it('should detect Hamiltonian paths', () => {
    expect(hasHamiltonianPath(pathGraph(5))).toBe(true)
    expect(hasHamiltonianPath(completeGraph(4))).toBe(true)
  })

  // Graph coloring
  it('should compute chromatic numbers', () => {
    expect(chromaticNumber(completeGraph(4))).toBe(4)
    expect(chromaticNumber(completeGraph(3))).toBe(3)
    expect(chromaticNumber(completeBipartiteGraph(3, 3))).toBe(2)
    expect(chromaticNumber(cycleGraph(4))).toBe(2) // even cycle bipartite
    expect(chromaticNumber(cycleGraph(3))).toBe(3) // odd cycle
  })

  it('should compute Petersen graph chromatic number', () => {
    expect(chromaticNumber(petersenGraph())).toBe(3)
  })

  it('should verify k-colorability', () => {
    expect(isKColorable(completeGraph(3), 3)).toBe(true)
    expect(isKColorable(completeGraph(3), 2)).toBe(false)
  })

  // Planarity
  it('should detect planar graphs', () => {
    expect(isPlanar(completeGraph(4))).toBe(true)
    expect(isPlanar(pathGraph(5))).toBe(true)
    expect(isPlanar(cycleGraph(5))).toBe(true)
    expect(isPlanar(completeBipartiteGraph(2, 3))).toBe(true)
  })

  it('should detect non-planar graphs', () => {
    expect(isPlanar(completeGraph(5))).toBe(false)
    expect(isPlanar(completeBipartiteGraph(3, 3))).toBe(false)
    expect(isPlanar(petersenGraph())).toBe(false)
  })

  // Spanning tree
  it('should compute minimum spanning tree', () => {
    const g = completeGraph(4)
    const mst = minimumSpanningTree(g, (u, v) => Math.abs(u - v) + 1)
    expect(mst.edges.length).toBe(3) // n-1 edges
    expect(mst.totalWeight).toBe(6) // edges 0-1(2), 1-2(2), 2-3(2)
  })

  it('should compute MST for weighted graph', () => {
    const g = completeGraph(3)
    const mst = minimumSpanningTree(g, () => 1)
    expect(mst.edges.length).toBe(2)
    expect(mst.totalWeight).toBe(2)
  })

  // Matching
  it('should find maximum matching in complete bipartite', () => {
    const g = completeBipartiteGraph(3, 3)
    const matching = maximumMatching(g, [0, 1, 2], [3, 4, 5])
    expect(matching.size).toBe(3)
  })

  it('should find maximum matching in partial bipartite', () => {
    const g = completeBipartiteGraph(2, 3)
    const matching = maximumMatching(g, [0, 1], [2, 3, 4])
    expect(matching.size).toBe(2)
  })

  // Ramsey numbers
  it('should verify R(3,3) = 6', () => {
    // R(3,3) <= 6: every 2-coloring of K6 has a red K3 or blue K3
    expect(ramseyCheck(6, 3, 3)).toBe(true)
    // R(3,3) > 5: there exists a 2-coloring of K5 without red K3 or blue K3
    expect(ramseyCheck(5, 3, 3)).toBe(false)
  })

  it('should verify small Ramsey bounds', () => {
    // R(2,3) = 3
    expect(ramseyCheck(3, 2, 3)).toBe(true)
    expect(ramseyCheck(2, 2, 3)).toBe(false)
  })

  // Eigenvalues
  it('should compute graph eigenvalues for K4', () => {
    const eigs = graphEigenvalues(completeGraph(4))
    expect(eigs.length).toBe(4)
    // K4: eigenvalues 3, -1, -1, -1
    expect(Math.abs(eigs[0] - 3)).toBeLessThan(0.01)
    for (let i = 1; i < 4; i++) {
      expect(Math.abs(eigs[i] + 1)).toBeLessThan(0.01)
    }
  })

  it('should compute graph eigenvalues for P3', () => {
    const eigs = graphEigenvalues(pathGraph(3))
    expect(eigs.length).toBe(3)
    // P3: sqrt(2), 0, -sqrt(2)
    expect(Math.abs(eigs[0] - Math.sqrt(2))).toBeLessThan(0.01)
    expect(Math.abs(eigs[1])).toBeLessThan(0.01)
    expect(Math.abs(eigs[2] + Math.sqrt(2))).toBeLessThan(0.01)
  })

  it('should compute eigenvalues for K3,3', () => {
    const eigs = graphEigenvalues(completeBipartiteGraph(3, 3))
    expect(eigs.length).toBe(6)
    // K3,3 eigenvalues: 3, 0, 0, 0, 0, -3
    expect(Math.abs(eigs[0] - 3)).toBeLessThan(0.01)
    expect(Math.abs(eigs[5] + 3)).toBeLessThan(0.01)
  })

  // Standard graph properties
  it('should construct Petersen graph correctly', () => {
    const g = petersenGraph()
    expect(numVertices(g)).toBe(10)
    expect(numEdges(g)).toBe(15)
    for (let i = 0; i < 10; i++) {
      expect(degree(g, i)).toBe(3)
    }
  })

  it('should satisfy handshaking lemma', () => {
    const g = completeGraph(5)
    let sumDeg = 0
    for (let i = 0; i < 5; i++) sumDeg += degree(g, i)
    expect(sumDeg).toBe(2 * numEdges(g))
  })

  it('should pass all theorem tests', () => {
    const results = runGraphTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
