/**
 * Graph Theory: graphs, paths, connectivity
 * Inspired by mathlib4's Combinatorics.SimpleGraph.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eVar,
  eConst,
  lvlZero,
  lvlSucc,
  type Expr
} from '@dozo/core'

export function createGraphEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SimpleGraph', eSort(lvlSucc(lvlZero)))
  env.axiom('Walk', eSort(lvlZero))
  return env
}

// Simple graph: undirected, no self-loops, no multiple edges
export interface Graph<V> {
  vertices: Set<V>
  edges: Map<V, Set<V>>
}

export function emptyGraph<V>(): Graph<V> {
  return { vertices: new Set(), edges: new Map() }
}

export function addVertex<V>(g: Graph<V>, v: V): Graph<V> {
  const vertices = new Set(g.vertices)
  const edges = new Map(g.edges)
  vertices.add(v)
  if (!edges.has(v)) edges.set(v, new Set())
  return { vertices, edges }
}

export function addEdge<V>(g: Graph<V>, u: V, v: V): Graph<V> {
  if (!g.vertices.has(u) || !g.vertices.has(v) || u === v) return g
  const edges = new Map(g.edges)
  const uNeighbors = new Set(edges.get(u) || new Set())
  const vNeighbors = new Set(edges.get(v) || new Set())
  uNeighbors.add(v)
  vNeighbors.add(u)
  edges.set(u, uNeighbors)
  edges.set(v, vNeighbors)
  return { vertices: g.vertices, edges }
}

export function neighbors<V>(g: Graph<V>, v: V): Set<V> {
  return g.edges.get(v) || new Set()
}

export function degree<V>(g: Graph<V>, v: V): number {
  return neighbors(g, v).size
}

export function hasEdge<V>(g: Graph<V>, u: V, v: V): boolean {
  return neighbors(g, u).has(v)
}

// Path finding (BFS)
export function shortestPath<V>(g: Graph<V>, start: V, end: V): V[] | null {
  if (!g.vertices.has(start) || !g.vertices.has(end)) return null
  if (start === end) return [start]

  const queue: V[][] = [[start]]
  const visited = new Set<V>([start])

  while (queue.length > 0) {
    const path = queue.shift()!
    const current = path[path.length - 1]

    for (const neighbor of neighbors(g, current)) {
      if (neighbor === end) return [...path, neighbor]
      if (!visited.has(neighbor)) {
        visited.add(neighbor)
        queue.push([...path, neighbor])
      }
    }
  }
  return null
}

// Connected components
export function connectedComponents<V>(g: Graph<V>): Set<V>[] {
  const components: Set<V>[] = []
  const visited = new Set<V>()

  for (const v of g.vertices) {
    if (visited.has(v)) continue
    const component = new Set<V>()
    const queue = [v]
    while (queue.length > 0) {
      const u = queue.shift()!
      if (component.has(u)) continue
      component.add(u)
      visited.add(u)
      for (const w of neighbors(g, u)) {
        if (!component.has(w)) queue.push(w)
      }
    }
    components.push(component)
  }
  return components
}

// Check if graph is connected
export function isConnected<V>(g: Graph<V>): boolean {
  return connectedComponents(g).length <= 1
}

// Check if graph has cycle
export function hasCycle<V>(g: Graph<V>): boolean {
  if (g.vertices.size === 0) return false
  const visited = new Set<V>()

  const dfs = (v: V, parent: V | null): boolean => {
    visited.add(v)
    for (const w of neighbors(g, v)) {
      if (!visited.has(w)) {
        if (dfs(w, v)) return true
      } else if (w !== parent) {
        return true
      }
    }
    return false
  }

  for (const v of g.vertices) {
    if (!visited.has(v)) {
      if (dfs(v, null)) return true
    }
  }
  return false
}

// Check if tree (connected and acyclic)
export function isTree<V>(g: Graph<V>): boolean {
  return isConnected(g) && !hasCycle(g)
}

// Check if bipartite
export function isBipartite<V>(g: Graph<V>): boolean {
  const color = new Map<V, boolean>()

  for (const v of g.vertices) {
    if (color.has(v)) continue

    const queue = [v]
    color.set(v, true)

    while (queue.length > 0) {
      const u = queue.shift()!
      const uColor = color.get(u)!

      for (const w of neighbors(g, u)) {
        if (!color.has(w)) {
          color.set(w, !uColor)
          queue.push(w)
        } else if (color.get(w) === uColor) {
          return false
        }
      }
    }
  }
  return true
}

// Graph properties
export function numVertices<V>(g: Graph<V>): number {
  return g.vertices.size
}

export function numEdges<V>(g: Graph<V>): number {
  let count = 0
  for (const [_, ns] of g.edges) count += ns.size
  return count / 2
}

// Complete graph
export function completeGraph(n: number): Graph<number> {
  let g = emptyGraph<number>()
  for (let i = 0; i < n; i++) g = addVertex(g, i)
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      g = addEdge(g, i, j)
    }
  }
  return g
}

// Path graph
export function pathGraph(n: number): Graph<number> {
  let g = emptyGraph<number>()
  for (let i = 0; i < n; i++) g = addVertex(g, i)
  for (let i = 0; i < n - 1; i++) g = addEdge(g, i, i + 1)
  return g
}

// Cycle graph
export function cycleGraph(n: number): Graph<number> {
  let g = pathGraph(n)
  if (n >= 3) g = addEdge(g, 0, n - 1)
  return g
}

// Theorems
export function completeGraphEdges(n: number): boolean {
  const g = completeGraph(n)
  return numEdges(g) === n * (n - 1) / 2
}

export function completeGraphConnected(n: number): boolean {
  if (n <= 1) return true
  return isConnected(completeGraph(n))
}

export function pathGraphTree(n: number): boolean {
  return isTree(pathGraph(n))
}

export function cycleGraphCycle(n: number): boolean {
  if (n < 3) return !hasCycle(cycleGraph(n))
  return hasCycle(cycleGraph(n))
}

export function completeGraphBipartite(n: number): boolean {
  // K_n is bipartite iff n <= 2
  return isBipartite(completeGraph(n)) === (n <= 2)
}

export function handshaking(n: number): boolean {
  const g = completeGraph(n)
  let sumDegrees = 0
  for (let i = 0; i < n; i++) sumDegrees += degree(g, i)
  return sumDegrees === 2 * numEdges(g)
}

export function treeEdgeCount(n: number): boolean {
  const g = pathGraph(n)
  return isTree(g) && numEdges(g) === n - 1
}

export function runGraphTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'completeGraphEdges', result: completeGraphEdges(5) },
    { name: 'completeGraphConnected', result: completeGraphConnected(5) },
    { name: 'pathGraphTree', result: pathGraphTree(5) },
    { name: 'cycleGraphCycle', result: cycleGraphCycle(5) },
    { name: 'completeGraphBipartite', result: completeGraphBipartite(3) },
    { name: 'handshaking', result: handshaking(5) },
    { name: 'treeEdgeCount', result: treeEdgeCount(5) },
  ]
}
