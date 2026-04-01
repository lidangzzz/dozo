/**
 * Tests for Computational Complexity Theory module
 */

import { describe, it, expect } from 'vitest'
import {
  createComplexityEnv,
  ComplexityFn,
  bigO,
  bigOmega,
  bigTheta,
  timeAdd,
  timeMul,
  timeCompose,
  isPolynomialTime,
  isExponentialTime,
  isLogarithmicTime,
  isLinearTime,
  Graph,
  satisfiabilityCheck,
  vertexCoverCheck,
  hamiltonianPathCheck,
  graphColoringCheck,
  subsetSumCheck,
  knapsackCheck,
  cliqeueCheck,
  independentSetCheck,
  reduceSatTo3Sat,
  reduce3SatToClique,
  reduceSatToVertexCover,
  runComplexityTheorems,
} from '../src/Computability/Complexity'

describe('Complexity Theory', () => {
  describe('Environment', () => {
    it('should create environment with all axioms', () => {
      const env = createComplexityEnv()
      expect(env.has('ComplexityClass')).toBe(true)
      expect(env.has('BigO')).toBe(true)
      expect(env.has('NPComplete')).toBe(true)
      expect(env.has('PolynomialReduction')).toBe(true)
    })

    it('should have all axioms marked as axioms', () => {
      const env = createComplexityEnv()
      for (const name of ['ComplexityClass', 'BigO', 'NPComplete', 'PolynomialReduction']) {
        const def = env.getDefinition(name)
        expect(def).toBeDefined()
        expect(def!.isAxiom).toBe(true)
      }
    })
  })

  describe('Big-O Notation', () => {
    it('should confirm n is O(n^2)', () => {
      expect(bigO(n => n, n => n * n)).toBe(true)
    })

    it('should confirm constant is O(n)', () => {
      expect(bigO(_n => 5, n => n)).toBe(true)
    })

    it('should confirm n log n is O(n^2)', () => {
      expect(bigO(n => n <= 1 ? 0 : n * Math.log2(n), n => n * n)).toBe(true)
    })

    it('should reject n^2 is O(n) with small constant', () => {
      expect(bigO(n => n * n, n => n, 1, 1, 20)).toBe(false)
    })

    it('should handle zero denominator gracefully', () => {
      // When g(n) = 0 for all n, only f(n) = 0 should be O(g)
      expect(bigO(_n => 0, _n => 0)).toBe(true)
      expect(bigO(_n => 1, _n => 0)).toBe(false)
    })

    it('should confirm n^2 is O(n) with large constant and limited range', () => {
      // n^2 <= 100 * n only for n <= 100, so for range 1..50 it passes
      expect(bigO(n => n * n, n => n, 100, 1, 50)).toBe(true)
    })
  })

  describe('Big-Omega Notation', () => {
    it('should confirm n^2 is Omega(n)', () => {
      expect(bigOmega(n => n * n, n => n)).toBe(true)
    })

    it('should reject n is Omega(n^2) with large enough range', () => {
      // With default c=0.001, n >= 0.001*n^2 fails for n > 1000
      expect(bigOmega(n => n, n => n * n, 0.001, 1, 2000)).toBe(false)
    })

    it('should confirm n is Omega(n^2) with small range', () => {
      // For small n, n >= 0.001 * n^2 holds
      expect(bigOmega(n => n, n => n * n)).toBe(true)
    })

    it('should confirm n is Omega(1)', () => {
      expect(bigOmega(n => n, _n => 1)).toBe(true)
    })
  })

  describe('Big-Theta Notation', () => {
    it('should confirm 3n is Theta(n)', () => {
      expect(bigTheta(n => 3 * n, n => n)).toBe(true)
    })

    it('should reject n is Theta(n^2) with large enough range', () => {
      // bigTheta uses default bigOmega with c=0.001 and maxN=200
      // For range 1..200, n >= 0.001 * n^2 holds, so bigOmega returns true
      // But bigO(n, n^2) is true. So bigTheta returns true for small range.
      // We need a larger range for bigOmega to fail.
      expect(bigTheta(n => n, n => n * n, 2000)).toBe(false)
    })

    it('should confirm n^2 is Theta(n^2)', () => {
      expect(bigTheta(n => n * n, n => n * n)).toBe(true)
    })
  })

  describe('Time Complexity Operations', () => {
    it('should add time complexities', () => {
      const t1 = (n: number) => n
      const t2 = (n: number) => n * n
      const added = timeAdd(t1, t2)
      expect(added(5)).toBe(5 + 25)
      expect(added(0)).toBe(0)
    })

    it('should multiply time complexities', () => {
      const t1 = (n: number) => n
      const t2 = (n: number) => 2
      const multiplied = timeMul(t1, t2)
      expect(multiplied(5)).toBe(10)
      expect(multiplied(0)).toBe(0)
    })

    it('should compose time complexities', () => {
      const t1 = (n: number) => n * n
      const t2 = (n: number) => n + 1
      const composed = timeCompose(t1, t2)
      expect(composed(3)).toBe(16) // (3+1)^2 = 16
      expect(composed(0)).toBe(1)  // (0+1)^2 = 1
    })
  })

  describe('Complexity Class Detection', () => {
    it('should detect polynomial time for n^2', () => {
      expect(isPolynomialTime(n => n * n)).toBe(true)
    })

    it('should detect polynomial time for n log n', () => {
      expect(isPolynomialTime(n => n <= 1 ? 0 : n * Math.log2(n))).toBe(true)
    })

    it('should detect exponential time for 2^n', () => {
      expect(isExponentialTime(n => Math.pow(2, n))).toBe(true)
    })

    it('should detect logarithmic time for log n', () => {
      expect(isLogarithmicTime(n => n <= 1 ? 0 : Math.log2(n))).toBe(true)
    })

    it('should detect linear time for 3n', () => {
      expect(isLinearTime(n => 3 * n)).toBe(true)
    })

    it('should not detect n^2 as linear time', () => {
      expect(isLinearTime(n => n * n)).toBe(false)
    })

    it('should not detect n^2 as logarithmic time', () => {
      expect(isLogarithmicTime(n => n * n)).toBe(false)
    })
  })

  describe('SAT Check', () => {
    it('should verify a satisfying assignment', () => {
      // (x1 OR x2) AND (~x1 OR x3)
      const formula = [[1, 2], [-1, 3]]
      const assignment = new Map([[1, true], [2, false], [3, true]])
      expect(satisfiabilityCheck(formula, assignment)).toBe(true)
    })

    it('should reject an unsatisfying assignment', () => {
      // (x1 OR x2) AND (~x1 OR x3)
      const formula = [[1, 2], [-1, 3]]
      const assignment = new Map([[1, false], [2, false], [3, false]])
      expect(satisfiabilityCheck(formula, assignment)).toBe(false)
    })

    it('should handle tautology', () => {
      // (x1 OR ~x1)
      const formula = [[1, -1]]
      const assignment = new Map([[1, true]])
      expect(satisfiabilityCheck(formula, assignment)).toBe(true)
      const assignment2 = new Map([[1, false]])
      expect(satisfiabilityCheck(formula, assignment2)).toBe(true)
    })

    it('should default missing variables to false', () => {
      // (x1) with no x1 in assignment -> false
      const formula = [[1]]
      const assignment = new Map<number, boolean>()
      expect(satisfiabilityCheck(formula, assignment)).toBe(false)
    })
  })

  describe('Vertex Cover Check', () => {
    it('should verify a valid vertex cover on triangle', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(vertexCoverCheck(graph, 3, new Set([0, 1]))).toBe(true)
    })

    it('should reject an insufficient cover on triangle', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(vertexCoverCheck(graph, 3, new Set([0]))).toBe(false)
    })

    it('should verify full cover', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(vertexCoverCheck(graph, 3, new Set([0, 1, 2]))).toBe(true)
    })

    it('should handle edgeless graph', () => {
      const graph: Graph = [[], [], []]
      expect(vertexCoverCheck(graph, 3, new Set())).toBe(true)
    })
  })

  describe('Hamiltonian Path Check', () => {
    it('should verify a valid Hamiltonian path on triangle', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(hamiltonianPathCheck(graph, 3, [0, 1, 2])).toBe(true)
    })

    it('should verify alternative valid path', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(hamiltonianPathCheck(graph, 3, [0, 2, 1])).toBe(true)
    })

    it('should reject wrong-length path', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(hamiltonianPathCheck(graph, 3, [0, 1])).toBe(false)
    })

    it('should reject path with non-adjacent vertices', () => {
      // Path graph: 0 - 1 - 2
      const graph: Graph = [[1], [0, 2], [1]]
      expect(hamiltonianPathCheck(graph, 3, [0, 2, 1])).toBe(false)
    })

    it('should reject path with duplicate vertices', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(hamiltonianPathCheck(graph, 3, [0, 1, 0])).toBe(false)
    })

    it('should reject path with out-of-range vertices', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(hamiltonianPathCheck(graph, 3, [0, 1, 5])).toBe(false)
    })
  })

  describe('Graph Coloring Check', () => {
    it('should verify a valid 3-coloring of triangle', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(graphColoringCheck(graph, 3, [0, 1, 2])).toBe(true)
    })

    it('should reject invalid 2-coloring of triangle', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(graphColoringCheck(graph, 3, [0, 1, 0])).toBe(false)
    })

    it('should reject wrong-length coloring', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(graphColoringCheck(graph, 3, [0, 1])).toBe(false)
    })
  })

  describe('Subset Sum Check', () => {
    it('should verify a valid subset', () => {
      expect(subsetSumCheck([3, 7, 1, 8, 4], 11, [3, 8])).toBe(true)
    })

    it('should reject subset with wrong sum', () => {
      expect(subsetSumCheck([3, 7, 1, 8, 4], 100, [3, 7])).toBe(false)
    })

    it('should reject subset with elements not in set', () => {
      expect(subsetSumCheck([3, 7], 10, [5, 5])).toBe(false)
    })

    it('should handle empty subset with target 0', () => {
      expect(subsetSumCheck([1, 2, 3], 0, [])).toBe(true)
    })

    it('should handle empty subset with non-zero target', () => {
      expect(subsetSumCheck([1, 2, 3], 5, [])).toBe(false)
    })
  })

  describe('Knapsack Check', () => {
    it('should verify a valid knapsack selection', () => {
      // weights [2,3,4,5], values [3,4,5,6], capacity 7, value 8, selection [0,2]
      // weight = 2+4=6 <= 7, value = 3+5=8
      expect(knapsackCheck([2, 3, 4, 5], [3, 4, 5, 6], 7, 8, [0, 2])).toBe(true)
    })

    it('should reject when value does not match', () => {
      // same selection but wrong claimed value
      expect(knapsackCheck([2, 3, 4, 5], [3, 4, 5, 6], 7, 9, [0, 2])).toBe(false)
    })

    it('should reject when weight exceeds capacity', () => {
      // selection [0,3]: weight = 2+5=7 <= 7, value = 3+6=9
      expect(knapsackCheck([2, 3, 4, 5], [3, 4, 5, 6], 6, 9, [0, 3])).toBe(false)
    })

    it('should reject mismatched weights/values arrays', () => {
      expect(knapsackCheck([2, 3], [3, 4, 5], 10, 7, [0])).toBe(false)
    })

    it('should reject out-of-range indices', () => {
      expect(knapsackCheck([2, 3], [3, 4], 10, 3, [5])).toBe(false)
    })

    it('should reject duplicate indices', () => {
      expect(knapsackCheck([2, 3], [3, 4], 10, 6, [0, 0])).toBe(false)
    })
  })

  describe('Clique Check', () => {
    it('should verify a complete subgraph (K3)', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(cliqeueCheck(graph, [0, 1, 2])).toBe(true)
    })

    it('should verify a pair as clique', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(cliqeueCheck(graph, [0, 1])).toBe(true)
    })

    it('should reject non-clique in path graph', () => {
      const pathGraph: Graph = [[1], [0, 2], [1]]
      expect(cliqeueCheck(pathGraph, [0, 1, 2])).toBe(false)
    })

    it('should accept single vertex as clique', () => {
      const graph: Graph = [[1], [0]]
      expect(cliqeueCheck(graph, [0])).toBe(true)
    })
  })

  describe('Independent Set Check', () => {
    it('should verify a single vertex as independent set', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(independentSetCheck(graph, [0])).toBe(true)
    })

    it('should reject adjacent vertices as independent set in triangle', () => {
      const graph: Graph = [[1, 2], [0, 2], [0, 1]]
      expect(independentSetCheck(graph, [0, 1])).toBe(false)
    })

    it('should verify independent set in path graph', () => {
      const pathGraph: Graph = [[1], [0, 2], [1]]
      expect(independentSetCheck(pathGraph, [0, 2])).toBe(true)
    })
  })

  describe('SAT to 3-SAT Reduction', () => {
    it('should break a 5-literal clause into 3-clauses', () => {
      const formula = [[1, 2, 3, 4, 5]]
      const reduced = reduceSatTo3Sat(formula)
      expect(reduced.formula3cnf.length).toBe(3)
      expect(reduced.formula3cnf.every(c => c.length === 3)).toBe(true)
    })

    it('should leave 3-literal clauses intact (padded)', () => {
      const formula = [[1, 2, 3]]
      const reduced = reduceSatTo3Sat(formula)
      expect(reduced.formula3cnf.length).toBe(1)
      expect(reduced.formula3cnf[0]).toEqual([1, 2, 3])
    })

    it('should pad 1-literal clause to 3', () => {
      const formula = [[5]]
      const reduced = reduceSatTo3Sat(formula)
      expect(reduced.formula3cnf.length).toBe(1)
      expect(reduced.formula3cnf[0].length).toBe(3)
      expect(reduced.formula3cnf[0].every(l => l === 5)).toBe(true)
    })

    it('should introduce auxiliary variables', () => {
      const formula = [[1, 2, 3, 4, 5]]
      const reduced = reduceSatTo3Sat(formula)
      expect(reduced.numVars).toBeGreaterThan(5)
    })
  })

  describe('3-SAT to Clique Reduction', () => {
    it('should produce correct graph size', () => {
      const formula3 = [[1, 2, 3], [-1, -2, 3]]
      const { graph, numVertices } = reduce3SatToClique(formula3)
      expect(numVertices).toBe(6) // 3 literals per clause, 2 clauses
      expect(graph.length).toBe(6)
    })

    it('should set expected clique size to number of clauses', () => {
      const formula3 = [[1, 2, 3], [-1, -2, 3], [1, -3, 2]]
      const { expectedCliqueSize } = reduce3SatToClique(formula3)
      expect(expectedCliqueSize).toBe(3)
    })
  })

  describe('SAT to Vertex Cover Reduction', () => {
    it('should produce positive graph size', () => {
      const formula = [[1, 2], [-1, 3]]
      const { numVertices, coverSize } = reduceSatToVertexCover(formula)
      expect(numVertices).toBeGreaterThan(0)
      expect(coverSize).toBeGreaterThan(0)
    })

    it('should produce correct graph structure for simple formula', () => {
      const formula = [[1]]
      const { numVertices } = reduceSatToVertexCover(formula)
      // 2 variable vertices + 1 clause literal vertex = 3
      expect(numVertices).toBe(3)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runComplexityTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name} should hold`).toBe(true)
      }
    })
  })
})
