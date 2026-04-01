/**
 * Combinatorics Examples for @dozo/mathlib
 *
 * This file demonstrates combinatorial functions, graph algorithms,
 * matroid theory, and probabilistic method.
 */

import {
  // Basic functions
  choose
  factorial
  permutations
  combinations

  derangements
  stirlingNumbers

  bellNumbers
  catalanNumbers

  // Graph functions
  Graph
  createGraph
  addEdge
  getNeighbors
  bfs
  dfs
  isConnected
  hasCycle
  topologicalSort
  shortestPath
  dijkstra
  // Matroid functions
  Matroid
  uniformMatroid
  graphicMatroid
  findBases
  findCircuits
  matroidRank
  isIndependent

  dualMatroid
  // Probabilistic method
  lovaszLocalLemmaCondition
  ramseyLowerBound
  erdosRenyiGraph
  hasClique
  hasIndependentSet

  turanThreshold
  // Environment
  createCombinatoricsEnv
  createGraphTheoryEnv
  createMatroidTheoryEnv
  createProbabilisticMethodEnv
  // Theorems
  runCombinatoricsTheorems
  runGraphTheoryTheorems
  runMatroidTheoryTheorems
  runProbabilisticMethodTheorems
} from '@dozo/mathlib'

// ============================================
// Basic Combinatorics
// ============================================

console.log('=== Combinatorics Examples ===\n')

// Binomial coefficients
console.log('choose(10, 3) =', choose(10, 3)) // 120
console.log('choose(5, 0) =', choose(5, 0)) // 1
console.log('choose(5, 5) =', choose(5, 5)) // 1
console.log('choose(10, 10) =', choose(10, 10)) // 1
console.log('')

// Factorial
console.log('factorial(0) =', factorial(0)) // 1
console.log('factorial(5) =', factorial(5)) // 120
console.log('factorial(10) =', factorial(10)) // 3628800
console.log('')

// Permutations and combinations
console.log('permutations(4) =', permutations(4)) // 24
console.log('combinations(4, 2) =', combinations(4, 2)) // 6
console.log('')

// Special numbers
console.log('stirlingNumbers(5, 3) =', stirlingNumbers(5, 3))
console.log('bellNumbers(3) =', bellNumbers(3))
console.log('catalanNumbers(4) =', catalanNumbers(4))
console.log('')

// ============================================
// Graph Theory
// ============================================

console.log('=== Graph Theory Examples ===\n')

// Create a simple graph
const graph = createGraph(5)
addEdge(graph, 0, 1)
addEdge(graph, 1, 2)
addEdge(graph, 2, 3)
addEdge(graph, 3, 4)

console.log('Graph with 5 vertices and 4 edges')

console.log('Number of vertices:', graph.numVertices)
console.log('Number of edges:', graph.edges.length)
console.log('')

// BFS and DFS
const traversal = bfs(graph, 0)
console.log('BFS from vertex 0:', traversal)

const dfsTraversal = dfs(graph, 0)
console.log('DFS from vertex 0:', dfsTraversal)
console.log('')

// Connectivity
console.log('Is connected:', isConnected(graph))
console.log('')

// Add a cycle
addEdge(graph, 4, 0) // Creates a cycle
console.log('Has cycle:', hasCycle(graph))
console.log('Is still connected:', isConnected(graph))
console.log('')

// Topological sort
const sorted = topologicalSort(graph)
console.log('Topological sort order:', sorted)
console.log('')

// Shortest path (Dijkstra)
const weightedGraph = createGraph(4)
addEdge(weightedGraph, 0, 1, 5)
addEdge(weightedGraph, 1, 2, 3)
addEdge(weightedGraph, 0, 2, 10)
addEdge(weightedGraph, 2, 3, 2)

const distances = dijkstra(weightedGraph, 0)
console.log('Shortest distances from vertex 0:', distances)
console.log('')

// ============================================
// Matroid Theory
// ============================================

console.log('=== Matroid Theory Examples ===\n')

// Uniform matroid U_{2,3}
const M = uniformMatroid(2, 3)
console.log('U_{2,3}:')
console.log('  isIndependent([0, 1]) =', M.isIndependent([0, 1])) // true
console.log('  isIndependent([0, 1, 2]) =', M.isIndependent([0, 1, 2])) // false
console.log('')

// Find bases
const bases = findBases(M)
console.log('Bases:', bases)
console.log('')

// Find circuits
const circuits = findCircuits(M)
console.log('Circuits:', circuits)
console.log('')

// Rank function
console.log('rank({0, 1}) =', matroidRank(M, [0, 1])) // 2
console.log('rank({0, 1, 2}) =', matroidRank(M, [0, 1, 2])) // 2
console.log('')

// Dual matroid
const dualM = dualMatroid(M)
console.log('Dual of U_{2,3}:')
console.log('  rank of dual:', matroidRank(dualM, dualM.groundSet))
console.log('')

// Graphic matroid (from a triangle graph)
const edges = [
  { u: 0, v: 1 },
  { u: 1, v: 2 },
  { u: 0, v: 2 }
]
const graphicM = graphicMatroid(3, edges)
console.log('Graphic matroid from triangle:')
console.log('  isIndependent([0, 1]) =', graphicM.isIndependent([0, 1])) // true (no cycle)
console.log('  isIndependent([0, 1, 2]) =', graphicM.isIndependent([0, 1, 2])) // false (cycle)
console.log('')

// ============================================
// Probabilistic Method
// ============================================

console.log('=== Probabilistic Method Examples ===\n')

// Lovasz Local Lemma
console.log('LLL condition (p=0.1, d=10):', lovaszLocalLemmaCondition(0.1, 10)) // true
console.log('LLL condition (p=0.5, d=10):', lovaszLocalLemmaCondition(0.5, 10)) // false
console.log('')

// Ramsey lower bound
console.log('R(4,4) > 17:', ramseyLowerBound(4, 17)) // true or false based on calculation
console.log('')

// Random graph
const G = erdosRenyiGraph(10, 0.5, 42)
console.log('Random graph G(10, 0.5):')
console.log('  Vertices:', G.numVertices)
console.log('  Edges:', G.edges.length)
console.log('')

// Check for cliques
console.log('Has K3:', hasClique(G, 3))
console.log('Has K4:', hasClique(G, 4))
console.log('')

// Turan threshold
console.log('Turan threshold (n=10, r=3):', turanThreshold(10, 3))
console.log('')

// ============================================
// Theorem Verification
// ============================================
console.log('=== Theorem Verification ===\n')

const combResults = runCombinatoricsTheorems()
console.log('Combinatorics theorems:')
for (const { name, result } of combResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

const graphResults = runGraphTheoryTheorems()
console.log('Graph Theory theorems:')
for (const { name, result } of graphResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

const matroidResults = runMatroidTheoryTheorems()
console.log('Matroid Theory theorems:')
for (const { name, result } of matroidResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

const probResults = runProbabilisticMethodTheorems()
console.log('Probabilistic Method theorems:')
for (const { name, result } of probResults) {
  console.log(`  ${name}: ${result ? 'PASS' : 'FAIL'}`)
}
console.log('')

// ============================================
// Environment Check
// ============================================
console.log('=== Environment Check ===\n')

const combEnv = createCombinatoricsEnv()
console.log('Combinatorics env has Combinatorics:', combEnv.has('Combinatorics'))

console.log('')

const graphEnv = createGraphTheoryEnv()
console.log('Graph Theory env has Graph:', graphEnv.has('Graph'))
console.log('Graph Theory env has Vertex:', graphEnv.has('Vertex'))
console.log('')

const matroidEnv = createMatroidTheoryEnv()
console.log('Matroid Theory env has Matroid:', matroidEnv.has('Matroid'))
console.log('Matroid Theory env has IndependentSet:', matroidEnv.has('IndependentSet'))
console.log('')

const probEnv = createProbabilisticMethodEnv()
console.log('Probabilistic Method env has ProbabilisticMethod:', probEnv.has('ProbabilisticMethod'))
console.log('Probabilistic Method env has LovaszLocalLemma:', probEnv.has('LovaszLocalLemma'))
