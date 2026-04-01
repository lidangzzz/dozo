/**
 * Graph Theory: advanced graph algorithms, isomorphism, Eulerian/Hamiltonian,
 * coloring, planarity, connectivity, trees, matching, Ramsey numbers, eigenvalues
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

export function createGraphTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Graph', eSort(lvlSucc(lvlZero)))
  env.axiom('Vertex', eSort(lvlSucc(lvlZero)))
  env.axiom('Edge', eSort(lvlSucc(lvlZero)))
  env.axiom('Adjacency', ePi(eConst('Vertex'), ePi(eConst('Vertex'), eSort(lvlZero))))
  env.axiom('Path', eSort(lvlSucc(lvlZero)))
  env.axiom('Cycle', eSort(lvlSucc(lvlZero)))
  env.axiom('Coloring', ePi(eConst('Graph'), ePi(eConst('Vertex'), eSort(lvlZero))))
  env.axiom('Matching', eSort(lvlSucc(lvlZero)))
  env.axiom('SpanningTree', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Graph representation
// ============================================================================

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
  if (v === undefined || v === null) return new Set()
  return g.edges.get(v) || new Set()
}

export function degree<V>(g: Graph<V>, v: V): number {
  return neighbors(g, v).size
}

export function hasEdge<V>(g: Graph<V>, u: V, v: V): boolean {
  return neighbors(g, u).has(v)
}

export function numVertices<V>(g: Graph<V>): number {
  return g.vertices.size
}

export function numEdges<V>(g: Graph<V>): number {
  let count = 0
  for (const [_, ns] of g.edges) count += ns.size
  return count / 2
}

// ============================================================================
// Adjacency Matrix
// ============================================================================

/**
 * Convert a graph on vertex set {0,...,n-1} to an adjacency matrix.
 */
export function adjacencyMatrix(g: Graph<number>): number[][] {
  const n = numVertices(g)
  const mat: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))
  for (const u of g.vertices) {
    for (const v of neighbors(g, u)) {
      mat[u][v] = 1
    }
  }
  return mat
}

// ============================================================================
// Connectivity
// ============================================================================

function bfs<V>(g: Graph<V>, start: V): Set<V> {
  const visited = new Set<V>()
  const queue: V[] = [start]
  visited.add(start)
  while (queue.length > 0) {
    const u = queue.shift()!
    for (const w of neighbors(g, u)) {
      if (!visited.has(w)) {
        visited.add(w)
        queue.push(w)
      }
    }
  }
  return visited
}

export function connectedComponents<V>(g: Graph<V>): Set<V>[] {
  const components: Set<V>[] = []
  const visited = new Set<V>()
  for (const v of g.vertices) {
    if (visited.has(v)) continue
    const comp = bfs(g, v)
    components.push(comp)
    for (const u of comp) visited.add(u)
  }
  return components
}

export function isConnected<V>(g: Graph<V>): boolean {
  if (g.vertices.size === 0) return true
  const start = g.vertices.values().next().value!
  return bfs(g, start).size === g.vertices.size
}

/**
 * Check if graph is k-vertex-connected (minimum vertex cut >= k).
 * Only practical for small graphs. Uses brute force: try all (k-1)-subsets
 * of vertices and check if removing them disconnects the graph.
 */
export function isKConnected<V>(g: Graph<V>, k: number): boolean {
  if (k <= 0) return true
  const verts = Array.from(g.vertices)
  const n = verts.length
  if (n < k + 1) return false // Need at least k+1 vertices for k-connectivity
  if (k === 1) return isConnected(g)

  // Try all subsets of size k-1
  const subsets = combinations(verts, k - 1)
  for (const subset of subsets) {
    const removeSet = new Set(subset)
    // Build graph with subset removed
    const remaining = verts.filter(v => !removeSet.has(v))
    if (remaining.length === 0) continue
    // Check connectivity among remaining vertices
    let reduced: Graph<V> = emptyGraph()
    for (const v of remaining) reduced = addVertex(reduced, v)
    for (const u of remaining) {
      for (const w of neighbors(g, u)) {
        if (!removeSet.has(w) && u < w) {
          reduced = addEdge(reduced, u, w)
        }
      }
    }
    if (!isConnected(reduced)) return false
  }
  return true
}

/**
 * Check if graph is biconnected (2-connected): connected and no articulation point.
 */
export function isBiconnected<V>(g: Graph<V>): boolean {
  if (numVertices(g) < 3) return numVertices(g) >= 2 && isConnected(g)
  return isKConnected(g, 2)
}

// ============================================================================
// Graph Isomorphism (small graphs via canonical form)
// ============================================================================

/**
 * Compute a canonical string representation of a graph's structure
 * for isomorphism testing. Uses degree sequence + neighbor degree sequences.
 */
export function canonicalForm<V>(g: Graph<V>): string {
  const verts = Array.from(g.vertices)
  const n = verts.length
  const indexMap = new Map<V, number>()
  verts.forEach((v, i) => indexMap.set(v, i))

  // Build degree sequence and neighbor degree sorted signatures
  const adj: number[][] = Array.from({ length: n }, () => [])
  for (let i = 0; i < n; i++) {
    for (const w of neighbors(g, verts[i])) {
      adj[i].push(indexMap.get(w)!)
    }
    adj[i].sort((a, b) => a - b)
  }

  // Try all permutations and pick the lexicographically smallest adjacency representation
  const perms = permutations(Array.from({ length: n }, (_, i) => i))

  let best = ''
  for (const perm of perms) {
    const sig: string[] = []
    for (let i = 0; i < n; i++) {
      const mappedNeighbors = adj[perm[i]].map(v => perm.indexOf(v)).sort((a, b) => a - b)
      sig.push(mappedNeighbors.join(','))
    }
    const s = sig.join(';')
    if (best === '' || s < best) best = s
  }
  return best
}

/**
 * Check if two graphs are isomorphic (for small graphs only).
 */
export function areIsomorphic<V>(g1: Graph<V>, g2: Graph<V>): boolean {
  if (numVertices(g1) !== numVertices(g2)) return false
  if (numEdges(g1) !== numEdges(g2)) return false
  return canonicalForm(g1) === canonicalForm(g2)
}

// ============================================================================
// Eulerian path/circuit
// ============================================================================

/**
 * A graph has an Eulerian circuit iff it is connected and all vertices have even degree.
 */
export function isEulerian<V>(g: Graph<V>): boolean {
  if (!isConnected(g)) return false
  for (const v of g.vertices) {
    if (degree(g, v) % 2 !== 0) return false
  }
  return true
}

/**
 * A graph has an Eulerian path iff it is connected and has exactly 0 or 2 vertices of odd degree.
 */
export function hasEulerianPath<V>(g: Graph<V>): boolean {
  if (!isConnected(g)) return false
  let oddCount = 0
  for (const v of g.vertices) {
    if (degree(g, v) % 2 !== 0) oddCount++
  }
  return oddCount === 0 || oddCount === 2
}

// ============================================================================
// Hamiltonian Path (small graphs)
// ============================================================================

/**
 * Check if the graph has a Hamiltonian path (visits every vertex exactly once).
 * Uses backtracking; only practical for small graphs.
 */
export function hasHamiltonianPath<V>(g: Graph<V>): boolean {
  const verts = Array.from(g.vertices)
  const n = verts.length
  if (n <= 1) return true

  const visited = new Set<V>()

  function dfs(current: V, count: number): boolean {
    if (count === n) return true
    for (const w of neighbors(g, current)) {
      if (!visited.has(w)) {
        visited.add(w)
        if (dfs(w, count + 1)) return true
        visited.delete(w)
      }
    }
    return false
  }

  for (const start of verts) {
    visited.clear()
    visited.add(start)
    if (dfs(start, 1)) return true
  }
  return false
}

/**
 * Check if the graph has a Hamiltonian cycle.
 */
export function isHamiltonian<V>(g: Graph<V>): boolean {
  const verts = Array.from(g.vertices)
  const n = verts.length
  if (n <= 2) return false
  if (n === 3) return hasEdge(g, verts[0], verts[1]) && hasEdge(g, verts[1], verts[2]) && hasEdge(g, verts[2], verts[0])

  const start = verts[0]
  const visited = new Set<V>([start])

  function dfs(current: V, count: number): boolean {
    if (count === n) return hasEdge(g, current, start)
    for (const w of neighbors(g, current)) {
      if (!visited.has(w)) {
        visited.add(w)
        if (dfs(w, count + 1)) return true
        visited.delete(w)
      }
    }
    return false
  }

  return dfs(start, 1)
}

// ============================================================================
// Graph Coloring / Chromatic Number
// ============================================================================

/**
 * Check if a graph can be colored with k colors.
 * Uses backtracking.
 */
export function isKColorable<V>(g: Graph<V>, k: number): boolean {
  const verts = Array.from(g.vertices)
  const n = verts.length
  const color = new Map<V, number>()

  function isSafe(v: V, c: number): boolean {
    for (const w of neighbors(g, v)) {
      if (color.get(w) === c) return false
    }
    return true
  }

  function dfs(idx: number): boolean {
    if (idx === n) return true
    for (let c = 0; c < k; c++) {
      if (isSafe(verts[idx], c)) {
        color.set(verts[idx], c)
        if (dfs(idx + 1)) return true
        color.set(verts[idx], -1)
      }
    }
    return false
  }

  return dfs(0)
}

/**
 * Compute the chromatic number (minimum colors needed) for a small graph.
 */
export function chromaticNumber<V>(g: Graph<V>): number {
  const n = numVertices(g)
  if (n === 0) return 0
  for (let k = 1; k <= n; k++) {
    if (isKColorable(g, k)) return k
  }
  return n
}

// ============================================================================
// Planarity Testing (Kuratowski's theorem for small graphs)
// ============================================================================

/**
 * Check if K5 is a subgraph of g (as a minor).
 */
function containsK5<V>(g: Graph<V>): boolean {
  const verts = Array.from(g.vertices)
  const n = verts.length
  if (n < 5) return false

  // Check all 5-vertex subsets
  const subsets = combinations(verts, 5)
  for (const subset of subsets) {
    const subSet = new Set(subset)
    let isComplete = true
    for (let i = 0; i < 5 && isComplete; i++) {
      for (let j = i + 1; j < 5 && isComplete; j++) {
        if (!hasEdge(g, subset[i], subset[j])) isComplete = false
      }
    }
    if (isComplete) return true
  }
  return false
}

/**
 * Check if K3,3 is a subgraph of g (as a minor).
 * K3,3 has vertices partitioned into two sets of 3, with all cross-edges.
 */
function containsK33<V>(g: Graph<V>): boolean {
  const verts = Array.from(g.vertices)
  const n = verts.length
  if (n < 6) return false

  const subsets = combinations(verts, 6)
  for (const subset of subsets) {
    // Try all ways to split 6 vertices into two groups of 3
    const splits = combinations(subset, 3)
    for (const left of splits) {
      const leftSet = new Set(left)
      const right = subset.filter(v => !leftSet.has(v))
      if (right.length !== 3) continue

      let isBipartiteComplete = true
      for (const u of left) {
        for (const v of right) {
          if (!hasEdge(g, u, v)) {
            isBipartiteComplete = false
            break
          }
        }
        if (!isBipartiteComplete) break
      }
      if (isBipartiteComplete) return true
    }
  }
  return false
}

/**
 * Compute the girth (length of shortest cycle) of a graph.
 * Returns Infinity if the graph is acyclic.
 */
function girth<V>(g: Graph<V>): number {
  const verts = Array.from(g.vertices)
  let minGirth = Infinity

  for (const start of verts) {
    // BFS from start, track distance and parent
    const dist = new Map<V, number>()
    const parent = new Map<V, V | null>()
    const queue: V[] = [start]
    dist.set(start, 0)
    parent.set(start, null)

    while (queue.length > 0) {
      const u = queue.shift()!
      const du = dist.get(u)!

      for (const w of neighbors(g, u)) {
        if (!dist.has(w)) {
          dist.set(w, du + 1)
          parent.set(w, u)
          queue.push(w)
        } else if (w !== parent.get(u)) {
          // Found a cycle
          const cycleLen = du + 1 + dist.get(w)!
          // Actually, cycle through u-w where u and w are both visited
          // The cycle length is dist[u] + dist[w] + 1
          // But we might double-count. For BFS tree, the shortest cycle
          // through edge (u,w) that's not a tree edge is dist[u] + dist[w] + 1
          minGirth = Math.min(minGirth, du + dist.get(w)! + 1)
        }
      }
    }
    // Early termination: if we found a triangle, can't do better
    if (minGirth === 3) return 3
  }
  return minGirth
}

/**
 * Planarity test for small graphs using Kuratowski's theorem:
 * A graph is planar iff it does not contain K5 or K3,3 as a minor.
 * For small graphs, we use multiple necessary conditions plus subgraph/minor checks.
 */
export function isPlanar<V>(g: Graph<V>): boolean {
  const n = numVertices(g)
  const e = numEdges(g)

  if (n <= 4) return true // K4 is planar

  // Euler's formula: for planar graph, e <= 3n - 6 (n >= 3)
  if (n >= 3 && e > 3 * n - 6) return false

  // K5 subgraph check
  if (containsK5(g)) return false

  // K3,3 subgraph check
  if (containsK33(g)) return false

  // Girth-based necessary condition:
  // For planar graph with girth gr >= 3: e <= gr*(n-2)/(gr-2)
  const gr = girth(g)
  if (gr >= 3 && gr < Infinity) {
    const bound = Math.floor(gr * (n - 2) / (gr - 2))
    if (e > bound) return false
  }

  // For small graphs (n <= 10), try K5/K3,3 minor check via edge contraction
  if (n <= 12) {
    if (hasK5Minor(g) || hasK33Minor(g)) return false
  }

  return true
}

/**
 * Check if the graph has K5 as a minor by trying single edge contractions
 * then checking for K5 subgraph. Limited depth for performance.
 */
function hasK5Minor<V>(g: Graph<V>): boolean {
  // If already contains K5 subgraph, done
  if (containsK5(g)) return true
  if (numVertices(g) <= 5) return false

  const verts = Array.from(g.vertices)
  // Try contracting each edge once
  for (const u of verts) {
    for (const v of neighbors(g, u)) {
      if (u === v) continue
      const contracted = contractEdge(g, u, v)
      if (containsK5(contracted)) return true
    }
  }
  return false
}

/**
 * Check if the graph has K3,3 as a minor.
 */
function hasK33Minor<V>(g: Graph<V>): boolean {
  if (containsK33(g)) return true
  if (numVertices(g) <= 6) return false

  const verts = Array.from(g.vertices)
  for (const u of verts) {
    for (const v of neighbors(g, u)) {
      if (u === v) continue
      const contracted = contractEdge(g, u, v)
      if (containsK33(contracted)) return true
    }
  }
  return false
}

/**
 * Contract edge (u,v): merge v into u, removing v and relabeling.
 * Returns a new graph with one fewer vertex.
 */
function contractEdge<V>(g: Graph<V>, u: V, v: V): Graph<V> {
  // All neighbors of v become neighbors of u
  const vNeighbors = neighbors(g, v)
  let newG = emptyGraph<V>()

  // Keep all vertices except v
  for (const w of g.vertices) {
    if (w !== v) newG = addVertex(newG, w)
  }

  // Re-add all edges except those involving v
  for (const w of g.vertices) {
    if (w === v) continue
    for (const x of neighbors(g, w)) {
      if (x === v) continue
      if (w < x || !hasEdge(newG, w, x)) {
        newG = addEdge(newG, w, x)
      }
    }
  }

  // Add edges from u to all former neighbors of v (except u itself)
  for (const w of vNeighbors) {
    if (w !== u && w !== v) {
      newG = addEdge(newG, u, w)
    }
  }

  return newG
}

// ============================================================================
// Standard graph constructors
// ============================================================================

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

export function pathGraph(n: number): Graph<number> {
  let g = emptyGraph<number>()
  for (let i = 0; i < n; i++) g = addVertex(g, i)
  for (let i = 0; i < n - 1; i++) g = addEdge(g, i, i + 1)
  return g
}

export function cycleGraph(n: number): Graph<number> {
  let g = pathGraph(n)
  if (n >= 3) g = addEdge(g, 0, n - 1)
  return g
}

/** Complete bipartite graph K(m,n) */
export function completeBipartiteGraph(m: number, n: number): Graph<number> {
  let g = emptyGraph<number>()
  for (let i = 0; i < m + n; i++) g = addVertex(g, i)
  for (let i = 0; i < m; i++) {
    for (let j = m; j < m + n; j++) {
      g = addEdge(g, i, j)
    }
  }
  return g
}

/** Petersen graph */
export function petersenGraph(): Graph<number> {
  let g = emptyGraph<number>()
  for (let i = 0; i < 10; i++) g = addVertex(g, i)
  // Outer cycle: 0-1-2-3-4-0
  for (let i = 0; i < 5; i++) g = addEdge(g, i, (i + 1) % 5)
  // Inner star: 5-7-9-6-8-5 (vertices 5-9, connected to make a 5-cycle)
  // Petersen inner connections: 5-7, 7-9, 9-6, 6-8, 8-5
  g = addEdge(g, 5, 7)
  g = addEdge(g, 7, 9)
  g = addEdge(g, 9, 6)
  g = addEdge(g, 6, 8)
  g = addEdge(g, 8, 5)
  // Spokes: vertex i connects to vertex i+5
  for (let i = 0; i < 5; i++) g = addEdge(g, i, i + 5)
  return g
}

// ============================================================================
// Trees: Minimum Spanning Tree
// ============================================================================

export interface WeightedEdge<V> {
  from: V
  to: V
  weight: number
}

/**
 * Kruskal's algorithm for minimum spanning tree.
 * Returns the set of edges in the MST and the total weight.
 */
export function minimumSpanningTree<V>(g: Graph<V>, weightFn: (u: V, v: V) => number): { edges: WeightedEdge<V>[]; totalWeight: number } {
  // Collect all edges
  const allEdges: WeightedEdge<V>[] = []
  const seen = new Set<string>()
  for (const u of g.vertices) {
    for (const v of neighbors(g, u)) {
      const key = String(u < v ? `${u},${v}` : `${v},${u}`)
      if (!seen.has(key)) {
        seen.add(key)
        allEdges.push({ from: u, to: v, weight: weightFn(u, v) })
      }
    }
  }

  // Sort edges by weight
  allEdges.sort((a, b) => a.weight - b.weight)

  // Union-Find
  const parent = new Map<V, V>()
  const rank = new Map<V, number>()
  for (const v of g.vertices) {
    parent.set(v, v)
    rank.set(v, 0)
  }

  function find(v: V): V {
    let root = v
    while (parent.get(root) !== root) root = parent.get(root)!
    // Path compression
    let current = v
    while (parent.get(current) !== current) {
      const next = parent.get(current)!
      parent.set(current, root)
      current = next
    }
    return root
  }

  function union(a: V, b: V): boolean {
    const ra = find(a)
    const rb = find(b)
    if (ra === rb) return false
    const rankA = rank.get(ra)!
    const rankB = rank.get(rb)!
    if (rankA < rankB) {
      parent.set(ra, rb)
    } else if (rankA > rankB) {
      parent.set(rb, ra)
    } else {
      parent.set(rb, ra)
      rank.set(ra, rankA + 1)
    }
    return true
  }

  const mstEdges: WeightedEdge<V>[] = []
  let totalWeight = 0
  for (const edge of allEdges) {
    if (union(edge.from, edge.to)) {
      mstEdges.push(edge)
      totalWeight += edge.weight
    }
  }

  return { edges: mstEdges, totalWeight }
}

// ============================================================================
// Matching: Maximum Bipartite Matching
// ============================================================================

/**
 * Find maximum matching in a bipartite graph using augmenting paths (Hungarian).
 * leftPart and rightPart are the two partitions.
 * Returns a map from left vertex to matched right vertex.
 */
export function maximumMatching<V>(g: Graph<V>, leftPart: V[], rightPart: V[]): Map<V, V> {
  const matchLeft = new Map<V, V>()
  const matchRight = new Map<V, V>()

  function augment(u: V, visited: Set<V>): boolean {
    for (const v of neighbors(g, u)) {
      if (visited.has(v)) continue
      visited.add(v)
      const currentMatch = matchRight.get(v)
      if (currentMatch === undefined || augment(currentMatch, visited)) {
        matchLeft.set(u, v)
        matchRight.set(v, u)
        return true
      }
    }
    return false
  }

  for (const u of leftPart) {
    augment(u, new Set())
  }

  return matchLeft
}

// ============================================================================
// Ramsey Numbers
// ============================================================================

/**
 * Check Ramsey property: R(s, t) <= n.
 * Verifies that any 2-coloring of the edges of K_n contains either
 * a red K_s or a blue K_t.
 * WARNING: exponential time. Only use for small n.
 */
export function ramseyCheck(n: number, s: number, t: number): boolean {
  if (n === 0) return s === 0 || t === 0
  if (s <= 1 || t <= 1) return true

  // Generate all edges of K_n
  const edges: [number, number][] = []
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      edges.push([i, j])
    }
  }

  const numEdges = edges.length
  // Try all 2^numEdges colorings (red=0, blue=1)
  // For n <= 5, this is manageable
  const total = 1 << numEdges

  for (let mask = 0; mask < total; mask++) {
    // Check if this coloring avoids both red K_s and blue K_t
    const redAdj: number[][] = Array.from({ length: n }, () => [])
    const blueAdj: number[][] = Array.from({ length: n }, () => [])

    for (let e = 0; e < numEdges; e++) {
      const [u, v] = edges[e]
      if ((mask >> e) & 1) {
        blueAdj[u].push(v)
        blueAdj[v].push(u)
      } else {
        redAdj[u].push(v)
        redAdj[v].push(u)
      }
    }

    // Check for red K_s
    if (hasKs(redAdj, n, s)) continue // Found red K_s, coloring doesn't avoid it
    // Check for blue K_t
    if (hasKs(blueAdj, n, t)) continue // Found blue K_t

    // This coloring avoids both
    return false // n is NOT enough for R(s,t)
  }

  return true // All colorings contain red K_s or blue K_t
}

/**
 * Check if the adjacency list contains a K_s clique.
 */
function hasKs(adj: number[][], n: number, s: number): boolean {
  if (s === 0) return true
  if (s === 1) return n >= 1
  if (s > n) return false

  const adjSet: Set<number>[] = adj.map(a => new Set(a))

  // Try all s-subsets of vertices
  const verts = Array.from({ length: n }, (_, i) => i)
  const subsets = combinations(verts, s)
  for (const subset of subsets) {
    let isClique = true
    for (let i = 0; i < s && isClique; i++) {
      for (let j = i + 1; j < s && isClique; j++) {
        if (!adjSet[subset[i]].has(subset[j])) isClique = false
      }
    }
    if (isClique) return true
  }
  return false
}

// ============================================================================
// Graph Eigenvalues
// ============================================================================

/**
 * Compute eigenvalues of the adjacency matrix using the power method
 * and characteristic polynomial for small matrices.
 * Returns all eigenvalues (approximate) sorted in decreasing order.
 */
export function graphEigenvalues(g: Graph<number>): number[] {
  const A = adjacencyMatrix(g)
  return matrixEigenvalues(A)
}

/**
 * Compute eigenvalues of a symmetric matrix using Jacobi eigenvalue algorithm.
 * Returns eigenvalues sorted in decreasing order.
 */
function matrixEigenvalues(A: number[][]): number[] {
  const n = A.length
  if (n === 0) return []
  if (n === 1) return [A[0][0]]

  // Use characteristic polynomial for n <= 4
  if (n <= 4) {
    return eigenvaluesCharacteristic(A)
  }

  // For larger matrices, use Jacobi iteration (limited iterations)
  return eigenvaluesJacobi(A, 100)
}

/**
 * Compute eigenvalues via the characteristic polynomial for small matrices.
 */
function eigenvaluesCharacteristic(A: number[][]): number[] {
  const n = A.length
  const coeffs = characteristicPolynomial(A)

  // Find roots using companion matrix eigenvalues (for small n)
  // Use Durand-Kerner method for polynomial roots
  const roots = durandKerner(coeffs, 50)
  return roots.sort((a, b) => b - a)
}

/**
 * Compute coefficients of the characteristic polynomial det(A - xI).
 */
function characteristicPolynomial(A: number[][]): number[] {
  const n = A.length
  if (n === 1) return [-A[0][0], 1]
  if (n === 2) {
    const tr = A[0][0] + A[1][1]
    const det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    return [det, -tr, 1]
  }
  if (n === 3) {
    const tr = A[0][0] + A[1][1] + A[2][2]
    // Minor determinants for 3x3
    const m01 = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    const m02 = A[0][0] * A[2][2] - A[0][2] * A[2][0]
    const m12 = A[1][1] * A[2][2] - A[1][2] * A[2][1]
    const sigma2 = m01 + m02 + m12
    const det =
      A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) -
      A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0]) +
      A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    return [det, -sigma2, tr, -1] // Note: det(A - xI) for 3x3
  }
  // 4x4 - use expansion
  if (n === 4) {
    // det(A - xI) via cofactor expansion
    const B = A.map((row, i) => row.map((val, j) => i === j ? -1 : 0))
    // Actually, build A - xI symbolically... let's use numerical approach
    // We evaluate at n+1 points and interpolate
    const points: [number, number][] = []
    for (let k = 0; k <= n; k++) {
      const x = k - n / 2
      const M = A.map((row, i) => row.map((val, j) => (i === j ? val - x : val)))
      points.push([x, determinant4(M)])
    }
    return lagrangeInterpolation(points, n)
  }

  // Fallback: shouldn't reach here for our use cases
  return Array(n + 1).fill(0)
}

function determinant4(M: number[][]): number {
  const n = M.length
  if (n === 1) return M[0][0]
  if (n === 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0]
  let det = 0
  for (let j = 0; j < n; j++) {
    const minor: number[][] = []
    for (let i = 1; i < n; i++) {
      const row: number[] = []
      for (let k = 0; k < n; k++) {
        if (k !== j) row.push(M[i][k])
      }
      minor.push(row)
    }
    det += Math.pow(-1, j) * M[0][j] * determinant4(minor)
  }
  return det
}

function lagrangeInterpolation(points: [number, number][], degree: number): number[] {
  const n = degree + 1
  const coeffs = new Array(n).fill(0)

  for (let i = 0; i < points.length; i++) {
    const [xi, yi] = points[i]
    let basis = new Array(n).fill(0)
    basis[0] = 1

    for (let j = 0; j < points.length; j++) {
      if (i === j) continue
      const xj = points[j][0]
      // Multiply basis by (x - xj) / (xi - xj)
      const denom = xi - xj
      const newBasis = new Array(n).fill(0)
      for (let k = 0; k < n; k++) {
        newBasis[k] += basis[k] * (-xj / denom)
        if (k + 1 < n) newBasis[k + 1] += basis[k] * (1 / denom)
      }
      basis = newBasis
    }

    for (let k = 0; k < n; k++) {
      coeffs[k] += yi * basis[k]
    }
  }

  return coeffs
}

/**
 * Durand-Kerner method for finding polynomial roots.
 */
function durandKerner(coeffs: number[], iterations: number): number[] {
  const n = coeffs.length - 1
  if (n === 0) return []
  if (n === 1) return [-coeffs[0] / coeffs[1]]

  // Normalize
  const lead = coeffs[n]
  const c = coeffs.map(v => v / lead)

  // Initial guesses: equally spaced on a circle
  let roots: number[] = []
  for (let i = 0; i < n; i++) {
    const angle = (2 * Math.PI * i) / n + 0.4
    roots.push(0.5 * Math.cos(angle) + 0.5 * Math.sin(angle))
  }

  function evalPoly(x: number): number {
    let val = 0
    for (let i = 0; i <= n; i++) {
      val += c[i] * Math.pow(x, i)
    }
    return val
  }

  for (let iter = 0; iter < iterations; iter++) {
    const newRoots = [...roots]
    for (let i = 0; i < n; i++) {
      let denom = 1
      for (let j = 0; j < n; j++) {
        if (i !== j) denom *= (roots[i] - roots[j])
      }
      if (Math.abs(denom) < 1e-12) denom = 1e-12
      newRoots[i] = roots[i] - evalPoly(roots[i]) / denom
    }
    roots = newRoots
  }

  return roots
}

/**
 * Jacobi eigenvalue algorithm for symmetric matrices.
 */
function eigenvaluesJacobi(A: number[][], maxIter: number): number[] {
  const n = A.length
  const S = A.map(row => [...row])

  for (let iter = 0; iter < maxIter; iter++) {
    // Find largest off-diagonal element
    let maxVal = 0
    let p = 0, q = 1
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        if (Math.abs(S[i][j]) > maxVal) {
          maxVal = Math.abs(S[i][j])
          p = i
          q = j
        }
      }
    }

    if (maxVal < 1e-10) break

    // Compute rotation angle
    const theta = (S[q][q] - S[p][p]) / (2 * S[p][q])
    const t = theta >= 0
      ? 1 / (theta + Math.sqrt(1 + theta * theta))
      : 1 / (theta - Math.sqrt(1 + theta * theta))
    const c = 1 / Math.sqrt(1 + t * t)
    const s = t * c

    // Apply Givens rotation
    for (let i = 0; i < n; i++) {
      if (i !== p && i !== q) {
        const sip = S[i][p]
        const siq = S[i][q]
        S[i][p] = c * sip - s * siq
        S[p][i] = S[i][p]
        S[i][q] = s * sip + c * siq
        S[q][i] = S[i][q]
      }
    }

    const spp = S[p][p]
    const sqq = S[q][q]
    const spq = S[p][q]
    S[p][p] = c * c * spp - 2 * s * c * spq + s * s * sqq
    S[q][q] = s * s * spp + 2 * s * c * spq + c * c * sqq
    S[p][q] = 0
    S[q][p] = 0
  }

  const eigenvals: number[] = []
  for (let i = 0; i < n; i++) eigenvals.push(S[i][i])
  return eigenvals.sort((a, b) => b - a)
}

// ============================================================================
// Combinatorics helpers (local copies to avoid circular imports)
// ============================================================================

function combinations<A>(arr: A[], k: number): A[][] {
  if (k === 0) return [[]]
  if (arr.length < k) return []
  const [first, ...rest] = arr
  const withFirst = combinations(rest, k - 1).map(c => [first, ...c])
  const withoutFirst = combinations(rest, k)
  return [...withFirst, ...withoutFirst]
}

function permutations<A>(arr: A[]): A[][] {
  if (arr.length <= 1) return [arr]
  const result: A[][] = []
  for (let i = 0; i < arr.length; i++) {
    const rest = [...arr.slice(0, i), ...arr.slice(i + 1)]
    for (const perm of permutations(rest)) {
      result.push([arr[i], ...perm])
    }
  }
  return result
}

// ============================================================================
// Theorem verification functions
// ============================================================================

function theorem_k4IsPlanar(): boolean {
  return isPlanar(completeGraph(4))
}

function theorem_k5IsNotPlanar(): boolean {
  return !isPlanar(completeGraph(5))
}

function theorem_k33IsNotPlanar(): boolean {
  return !isPlanar(completeBipartiteGraph(3, 3))
}

function theorem_petersenNotPlanar(): boolean {
  return !isPlanar(petersenGraph())
}

function theorem_cycleEulerian(): boolean {
  // C_n is Eulerian for n >= 3
  return isEulerian(cycleGraph(5))
}

function theorem_k5Hamiltonian(): boolean {
  return isHamiltonian(completeGraph(5))
}

function theorem_pathHamiltonianPath(): boolean {
  return hasHamiltonianPath(pathGraph(5))
}

function theorem_k4Chromatic(): boolean {
  return chromaticNumber(completeGraph(4)) === 4
}

function theorem_bipartiteChromatic(): boolean {
  return chromaticNumber(completeBipartiteGraph(3, 3)) === 2
}

function theorem_petersenChromatic(): boolean {
  return chromaticNumber(petersenGraph()) === 3
}

function theorem_mstPath(): boolean {
  const g = completeGraph(4)
  const mst = minimumSpanningTree(g, (u, v) => Math.abs(u - v) + 1)
  // MST of K4 with edge weights |u-v|+1 should pick the 3 lightest edges
  // Edges: 0-1(2), 0-2(3), 0-3(4), 1-2(2), 1-3(3), 2-3(2)
  // MST picks: 0-1(2), 1-2(2), 2-3(2) => total = 6
  return mst.edges.length === 3 && mst.totalWeight === 6
}

function theorem_matchingBipartite(): boolean {
  const g = completeBipartiteGraph(3, 3)
  const matching = maximumMatching(g, [0, 1, 2], [3, 4, 5])
  return matching.size === 3
}

function theorem_matchingPartial(): boolean {
  // K(2,3) - max matching is 2
  const g = completeBipartiteGraph(2, 3)
  const matching = maximumMatching(g, [0, 1], [2, 3, 4])
  return matching.size === 2
}

function theorem_eulerianPathOddDegrees(): boolean {
  // Path graph P3 has 2 odd-degree vertices, has Eulerian path but not circuit
  return hasEulerianPath(pathGraph(3)) && !isEulerian(pathGraph(3))
}

function theorem_adjacencyMatrixSymmetric(): boolean {
  const A = adjacencyMatrix(completeGraph(4))
  const n = A.length
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (A[i][j] !== A[j][i]) return false
    }
  }
  return true
}

function theorem_adjacencyMatrixTrace(): boolean {
  // Trace of adjacency matrix = 0 (no self-loops)
  const A = adjacencyMatrix(completeGraph(5))
  return A.every(row => row.every((_, i) => {
    if (i === A.indexOf(row)) return row[i] === 0
    return true
  })) && A.reduce((s, row, i) => s + row[i], 0) === 0
}

function theorem_eigenvaluesK4(): boolean {
  const eigs = graphEigenvalues(completeGraph(4))
  // K4 has eigenvalues: 3 (multiplicity 1), -1 (multiplicity 3)
  return eigs.length === 4 &&
    Math.abs(eigs[0] - 3) < 0.01 &&
    eigs.slice(1).every(e => Math.abs(e - (-1)) < 0.01)
}

function theorem_eigenvaluesPath(): boolean {
  const eigs = graphEigenvalues(pathGraph(3))
  // P3 eigenvalues: sqrt(2), 0, -sqrt(2)
  return eigs.length === 3 &&
    Math.abs(eigs[0] - Math.sqrt(2)) < 0.01 &&
    Math.abs(eigs[1]) < 0.01 &&
    Math.abs(eigs[2] + Math.sqrt(2)) < 0.01
}

function theorem_handshaking(): boolean {
  const g = completeGraph(5)
  let sumDeg = 0
  for (let i = 0; i < 5; i++) sumDeg += degree(g, i)
  return sumDeg === 2 * numEdges(g)
}

function theorem_isomorphismSame(): boolean {
  const g1 = completeGraph(4)
  const g2 = completeGraph(4)
  return areIsomorphic(g1, g2)
}

function theorem_biconnectedComplete(): boolean {
  return isBiconnected(completeGraph(4))
}

function theorem_notBiconnectedPath(): boolean {
  return !isBiconnected(pathGraph(4))
}

function theorem_ramseyR33(): boolean {
  // R(3,3) = 6: K5 can avoid both, K6 cannot
  return ramseyCheck(6, 3, 3) && !ramseyCheck(5, 3, 3)
}

// ============================================================================
// Run all theorems
// ============================================================================

export function runGraphTheoryTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'K4 is planar', result: theorem_k4IsPlanar() },
    { name: 'K5 is not planar', result: theorem_k5IsNotPlanar() },
    { name: 'K3,3 is not planar', result: theorem_k33IsNotPlanar() },
    { name: 'Petersen graph is not planar', result: theorem_petersenNotPlanar() },
    { name: 'C5 is Eulerian', result: theorem_cycleEulerian() },
    { name: 'K5 is Hamiltonian', result: theorem_k5Hamiltonian() },
    { name: 'P5 has Hamiltonian path', result: theorem_pathHamiltonianPath() },
    { name: 'K4 chromatic number is 4', result: theorem_k4Chromatic() },
    { name: 'K3,3 chromatic number is 2', result: theorem_bipartiteChromatic() },
    { name: 'Petersen chromatic number is 3', result: theorem_petersenChromatic() },
    { name: 'MST of K4 weighted', result: theorem_mstPath() },
    { name: 'Perfect matching K3,3', result: theorem_matchingBipartite() },
    { name: 'Partial matching K2,3', result: theorem_matchingPartial() },
    { name: 'Eulerian path vs circuit', result: theorem_eulerianPathOddDegrees() },
    { name: 'Adjacency matrix symmetric', result: theorem_adjacencyMatrixSymmetric() },
    { name: 'Adjacency matrix trace zero', result: theorem_adjacencyMatrixTrace() },
    { name: 'K4 eigenvalues', result: theorem_eigenvaluesK4() },
    { name: 'P3 eigenvalues', result: theorem_eigenvaluesPath() },
    { name: 'Handshaking lemma', result: theorem_handshaking() },
    { name: 'Isomorphism K4=K4', result: theorem_isomorphismSame() },
    { name: 'K4 biconnected', result: theorem_biconnectedComplete() },
    { name: 'P4 not biconnected', result: theorem_notBiconnectedPath() },
    { name: 'R(3,3) = 6', result: theorem_ramseyR33() },
  ]
}
