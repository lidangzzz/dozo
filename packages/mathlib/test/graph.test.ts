/**
 * Tests for Graph Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createGraphEnv,
  emptyGraph,
  addVertex,
  addEdge,
  neighbors,
  degree,
  hasEdge,
  shortestPath,
  connectedComponents,
  isConnected,
  hasCycle,
  isTree,
  isBipartite,
  numVertices,
  numEdges,
  completeGraph,
  pathGraph,
  cycleGraph,
  completeGraphEdges,
  completeGraphConnected,
  pathGraphTree,
  cycleGraphCycle,
  completeGraphBipartite,
  handshaking,
  treeEdgeCount,
  runGraphTheorems
} from '../src/Combinatorics/Graph'

describe('Graph Theory', () => {
  it('should create environment', () => {
    const env = createGraphEnv()
    expect(env.has('SimpleGraph')).toBe(true)
    expect(env.has('Walk')).toBe(true)
  })

  it('should create empty graph', () => {
    const g = emptyGraph<number>()
    expect(numVertices(g)).toBe(0)
    expect(numEdges(g)).toBe(0)
  })

  it('should add vertices', () => {
    const g = addVertex(addVertex(emptyGraph<number>(), 1), 2)
    expect(numVertices(g)).toBe(2)
    expect(degree(g, 1)).toBe(0)
  })

  it('should add edges', () => {
    let g = addVertex(addVertex(emptyGraph<number>(), 1), 2)
    g = addEdge(g, 1, 2)
    expect(hasEdge(g, 1, 2)).toBe(true)
    expect(hasEdge(g, 2, 1)).toBe(true)
    expect(degree(g, 1)).toBe(1)
  })

  it('should find shortest path', () => {
    let g = pathGraph(5)
    const path = shortestPath(g, 0, 4)
    expect(path).not.toBeNull()
    expect(path).toEqual([0, 1, 2, 3, 4])
  })

  it('should find connected components', () => {
    let g = emptyGraph<number>()
    g = addVertex(g, 1)
    g = addVertex(g, 2)
    g = addVertex(g, 3)
    g = addEdge(g, 1, 2)
    const components = connectedComponents(g)
    expect(components.length).toBe(2)
  })

  it('should detect connectivity', () => {
    expect(isConnected(pathGraph(5))).toBe(true)
    let g = emptyGraph<number>()
    g = addVertex(g, 1)
    g = addVertex(g, 2)
    expect(isConnected(g)).toBe(false)
  })

  it('should detect cycles', () => {
    expect(hasCycle(cycleGraph(5))).toBe(true)
    expect(hasCycle(pathGraph(5))).toBe(false)
  })

  it('should detect trees', () => {
    expect(isTree(pathGraph(5))).toBe(true)
    expect(isTree(cycleGraph(5))).toBe(false)
  })

  it('should detect bipartite graphs', () => {
    expect(isBipartite(pathGraph(5))).toBe(true)
    expect(isBipartite(cycleGraph(4))).toBe(true)
    expect(isBipartite(cycleGraph(3))).toBe(false) // odd cycle
    expect(isBipartite(completeGraph(3))).toBe(false)
  })

  it('should create complete graphs', () => {
    const g = completeGraph(4)
    expect(numVertices(g)).toBe(4)
    expect(numEdges(g)).toBe(6)
    for (let i = 0; i < 4; i++) {
      expect(degree(g, i)).toBe(3)
    }
  })

  it('should satisfy graph theorems', () => {
    expect(completeGraphEdges(5)).toBe(true)
    expect(completeGraphConnected(5)).toBe(true)
    expect(pathGraphTree(5)).toBe(true)
    expect(cycleGraphCycle(5)).toBe(true)
    expect(handshaking(5)).toBe(true)
    expect(treeEdgeCount(5)).toBe(true)
  })

  it('should pass all graph theorem tests', () => {
    const results = runGraphTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
