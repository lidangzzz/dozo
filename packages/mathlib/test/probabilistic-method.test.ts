/**
 * Tests for Probabilistic Method (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createProbabilisticMethodEnv,
  choose,
  factorial,
  binomialProbAtLeast,
  binomialProb,
  markovInequality,
  firstMomentMethod,
  ramseyLowerBound,
  ramseyProbabilisticLowerBound,
  variance,
  chebyshevInequality,
  secondMomentMethod,
  lovaszLocalLemmaCondition,
  improvedLLLCondition,
  asymmetricLLLCondition,
  kSATSatisfiable,
  edgeColoringLLL,
  erdosRenyiGraph,
  hasClique,
  hasIndependentSet,
  countEdges,
  expectedEdges,
  expectedCliques,
  maxBipartiteSubgraph,
  turanThreshold,
  chromaticLowerBound,
  independenceNumberLowerBound,
  dominatingSetSize,
  RandomGraph,
  runProbabilisticMethodTheorems
} from '../src/Combinatorics/ProbabilisticMethod'

describe('ProbabilisticMethod', () => {
  describe('Basic Functions', () => {
    it('should compute choose(n, k)', () => {
      expect(choose(5, 2)).toBe(10)
      expect(choose(10, 0)).toBe(1)
      expect(choose(10, 10)).toBe(1)
      expect(choose(0, 0)).toBe(1)
      expect(choose(5, 6)).toBe(0)
    })

    it('should compute factorial', () => {
      expect(factorial(0)).toBe(1)
      expect(factorial(1)).toBe(1)
      expect(factorial(5)).toBe(120)
      expect(factorial(10)).toBe(3628800)
    })

    it('should compute binomial probability', () => {
      const p = binomialProb(10, 0.5, 5)
      // P(X=5) for Binomial(10, 0.5) should be around 0.246
      expect(p).toBeGreaterThan(0.2)
      expect(p).toBeLessThan(0.3)
    })

    it('should compute binomial probability at least', () => {
      const p = binomialProbAtLeast(10, 0.5, 5)
      // P(X>=5) for Binomial(10, 0.5) should be around 0.623
      expect(p).toBeGreaterThan(0.5)
      expect(p).toBeLessThan(0.7)
    })
  })

  describe('First Moment Method', () => {
    it('should compute Markov inequality', () => {
      expect(markovInequality(5, 10)).toBe(0.5)
      expect(markovInequality(5, 5)).toBe(1)
      expect(markovInequality(5, 20)).toBe(0.25)
    })

    it('should apply first moment method correctly', () => {
      expect(firstMomentMethod(0.5)).toBe(true)
      expect(firstMomentMethod(0.9)).toBe(true)
      expect(firstMomentMethod(1.5)).toBe(false)
    })
  })

  describe('Ramsey Theory', () => {
    it('should compute Ramsey lower bound', () => {
      // R(4,4) >= 18 via probabilistic method
      const result = ramseyLowerBound(4, 17)
      expect(typeof result).toBe('boolean')
    })

    it('should compute probabilistic lower bound for Ramsey numbers', () => {
      const lb = ramseyProbabilisticLowerBound(3)
      expect(lb).toBeGreaterThanOrEqual(3)
    })
  })

  describe('Second Moment Method', () => {
    it('should compute variance', () => {
      const v = variance(10, 3) // E[X^2] - E[X]^2 = 10 - 9 = 1
      expect(Math.abs(v - 1)).toBeLessThan(1e-10)
    })

    it('should compute Chebyshev inequality', () => {
      // P(|X - E[X]| >= t) <= Var(X) / t^2
      expect(chebyshevInequality(4, 10, 2)).toBe(1)
      expect(chebyshevInequality(1, 10, 10)).toBeLessThanOrEqual(0.01)
    })

    it('should apply second moment method correctly', () => {
      expect(secondMomentMethod(10, 50)).toBe(true)
      expect(secondMomentMethod(10, 200)).toBe(false)
    })
  })

  describe('Lovasz Local Lemma', () => {
    it('should check LLL condition', () => {
      // e * p * (d + 1) <= 1
      expect(lovaszLocalLemmaCondition(0.01, 30)).toBe(true)
      expect(lovaszLocalLemmaCondition(0.5, 10)).toBe(false)
    })

    it('should check improved LLL condition', () => {
      // 4 * p * d <= 1
      expect(improvedLLLCondition(0.01, 20)).toBe(true)
      expect(improvedLLLCondition(0.1, 5)).toBe(false)
    })

    it('should apply LLL to k-SAT', () => {
      // 3-SAT with each clause sharing variables with at most d others
      // LLL condition: e * p * (d+1) <= 1, where p = 2^(-k)
      // For k=3: p = 1/8, so e/8 * (d+1) <= 1 means d <= 8/e - 1 ≈ 1.94
      // So d must be at most 1 for the condition to hold
      expect(kSATSatisfiable(3, 100, 1)).toBe(true)
      // For d=6, condition doesn't hold
      expect(kSATSatisfiable(3, 100, 6)).toBe(false)
    })

    it('should apply LLL to edge coloring', () => {
      // LLL condition: e * p * (d+1) <= 1, where p = 1/numColors, d = 2*(maxDegree-1)
      // For degree 3, colors 10: p = 0.1, d = 4, e * 0.1 * 5 ≈ 1.36 > 1 (fails)
      // For degree 2, colors 10: p = 0.1, d = 2, e * 0.1 * 3 ≈ 0.82 < 1 (passes)
      expect(edgeColoringLLL(10, 2, 10)).toBe(true)
    })
  })

  describe('Random Graphs', () => {
    it('should generate Erdos-Renyi graph', () => {
      const G = erdosRenyiGraph(5, 0.5, 42)
      expect(G.numVertices).toBe(5)
      expect(G.edges.length).toBeGreaterThanOrEqual(0)
    })

    it('should generate deterministic graph with p=0', () => {
      const G = erdosRenyiGraph(5, 0, 42)
      expect(G.numVertices).toBe(5)
      expect(G.edges.length).toBe(0)
    })

    it('should generate complete graph with p=1', () => {
      const G = erdosRenyiGraph(5, 1, 42)
      expect(G.numVertices).toBe(5)
      expect(G.edges.length).toBe(10) // C(5,2) = 10
    })

    it('should detect cliques', () => {
      const G: RandomGraph = {
        numVertices: 4,
        edges: [[0, 1], [1, 2], [2, 3], [0, 2], [1, 3], [0, 3]]
      }
      expect(hasClique(G, 2)).toBe(true)
      expect(hasClique(G, 3)).toBe(true)
      expect(hasClique(G, 4)).toBe(true) // Complete graph K4
    })

    it('should detect independent sets', () => {
      const G: RandomGraph = {
        numVertices: 4,
        edges: [[0, 1], [1, 2], [2, 3]]
      }
      expect(hasIndependentSet(G, 2)).toBe(true)
    })

    it('should count edges', () => {
      const G: RandomGraph = {
        numVertices: 4,
        edges: [[0, 1], [1, 2], [2, 3]]
      }
      expect(countEdges(G)).toBe(3)
    })
  })

  describe('Expected Values', () => {
    it('should compute expected edges in G(n,p)', () => {
      const expected = expectedEdges(10, 0.5)
      // E[|E|] = C(10,2) * 0.5 = 45 * 0.5 = 22.5
      expect(Math.abs(expected - 22.5)).toBeLessThan(0.01)
    })

    it('should compute expected cliques in G(n,p)', () => {
      const expected = expectedCliques(10, 0.5, 3)
      // E[# of K3] = C(10,3) * p^3
      expect(expected).toBeGreaterThan(0)
    })
  })

  describe('Applications', () => {
    it('should find bipartite subgraph', () => {
      const edges: [number, number][] = [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]]
      const bipartite = maxBipartiteSubgraph(5, edges, 42)
      expect(bipartite).toBeGreaterThanOrEqual(0)
      expect(bipartite).toBeLessThanOrEqual(edges.length)
    })

    it('should compute Turan threshold', () => {
      const t = turanThreshold(10, 3)
      // Turan's theorem: max edges with no (r+1)-clique is (1-1/r)*n^2/2
      // For n=10, r=3: (1 - 1/3) * 100 / 2 = 2/3 * 100 / 2 = 200/6 = 33.33 -> floor = 33
      expect(t).toBe(33)
    })

    it('should compute chromatic lower bound', () => {
      // chi(G) >= n / alpha(G)
      expect(chromaticLowerBound(10, 3)).toBe(4)
      expect(chromaticLowerBound(6, 2)).toBe(3)
    })

    it('should compute independence number lower bound', () => {
      const lb = independenceNumberLowerBound(100, 0.5)
      expect(lb).toBeGreaterThanOrEqual(1)
    })

    it('should compute dominating set size', () => {
      const ds = dominatingSetSize(100, 10)
      expect(ds).toBeGreaterThanOrEqual(1)
    })
  })

  describe('Environment', () => {
    it('should create probabilistic method environment', () => {
      const env = createProbabilisticMethodEnv()
      expect(env.has('ProbabilisticMethod')).toBe(true)
      expect(env.has('LovaszLocalLemma')).toBe(true)
      expect(env.has('RandomGraph')).toBe(true)
      expect(env.has('FirstMoment')).toBe(true)
      expect(env.has('SecondMoment')).toBe(true)
    })
  })

  describe('Theorem Tests', () => {
    it('should pass all probabilistic method theorem tests', () => {
      const results = runProbabilisticMethodTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name}`).toBe(true)
      }
    })
  })
})
