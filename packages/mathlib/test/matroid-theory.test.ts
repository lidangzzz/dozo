/**
 * Tests for Matroid Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMatroidTheoryEnv,
  Matroid,
  matroidFromIndependentSets,
  uniformMatroid,
  freeMatroid,
  matroidFromRank,
  graphicMatroid,
  Edge,
  matroidRank,
  findBases,
  findCircuits,
  findAllIndependentSets,
  findFlats,
  closure,
  dualMatroid,
  dualRank,
  verifyIndependenceAxioms,
  verifyBasisExchange,
  matroidDeletion,
  matroidContraction,
  matroidDirectSum,
  greedyAlgorithm,
  isConnected,
  connectedComponents,
  runMatroidTheoryTheorems
} from '../src/Combinatorics/MatroidTheory'

describe('MatroidTheory', () => {
  describe('Uniform Matroid', () => {
    it('should create U_{2,3} correctly', () => {
      const M = uniformMatroid(2, 3)
      expect(M.groundSet).toEqual([0, 1, 2])
      expect(M.isIndependent([])).toBe(true)
      expect(M.isIndependent([0])).toBe(true)
      expect(M.isIndependent([0, 1])).toBe(true)
      expect(M.isIndependent([0, 1, 2])).toBe(false)
    })

    it('should create U_{1,3} correctly', () => {
      const M = uniformMatroid(1, 3)
      expect(M.isIndependent([0])).toBe(true)
      expect(M.isIndependent([0, 1])).toBe(false)
    })

    it('should satisfy independence axioms', () => {
      const M = uniformMatroid(2, 4)
      expect(verifyIndependenceAxioms(M)).toBe(true)
    })
  })

  describe('Free Matroid', () => {
    it('should make all subsets independent', () => {
      const M = freeMatroid(3)
      expect(M.isIndependent([])).toBe(true)
      expect(M.isIndependent([0])).toBe(true)
      expect(M.isIndependent([0, 1])).toBe(true)
      expect(M.isIndependent([0, 1, 2])).toBe(true)
    })

    it('should satisfy independence axioms', () => {
      const M = freeMatroid(4)
      expect(verifyIndependenceAxioms(M)).toBe(true)
    })
  })

  describe('Graphic Matroid', () => {
    it('should create a matroid from a triangle graph', () => {
      const M = graphicMatroid(3, [
        { u: 0, v: 1 },
        { u: 1, v: 2 },
        { u: 0, v: 2 }
      ])
      // Edges 0,1 form a tree (no cycle)
      expect(M.isIndependent([0, 1])).toBe(true)
      // All three edges form a cycle
      expect(M.isIndependent([0, 1, 2])).toBe(false)
    })

    it('should create a matroid from a path graph', () => {
      const M = graphicMatroid(4, [
        { u: 0, v: 1 },
        { u: 1, v: 2 },
        { u: 2, v: 3 }
      ])
      // No cycles in a path
      expect(M.isIndependent([0, 1, 2])).toBe(true)
    })

    it('should satisfy independence axioms', () => {
      const M = graphicMatroid(4, [
        { u: 0, v: 1 },
        { u: 1, v: 2 },
        { u: 2, v: 3 }
      ])
      expect(verifyIndependenceAxioms(M)).toBe(true)
    })
  })

  describe('Matroid from Independent Sets', () => {
    it('should create a matroid from explicit independent sets', () => {
      const M = matroidFromIndependentSets(
        [0, 1, 2],
        [[], [0], [1], [2], [0, 1], [1, 2]]
      )
      expect(M.isIndependent([0, 1])).toBe(true)
      expect(M.isIndependent([1, 2])).toBe(true)
      expect(M.isIndependent([0, 2])).toBe(false)
    })
  })

  describe('Rank Function', () => {
    it('should compute rank correctly for U_{2,3}', () => {
      const M = uniformMatroid(2, 3)
      expect(matroidRank(M, [])).toBe(0)
      expect(matroidRank(M, [0])).toBe(1)
      expect(matroidRank(M, [0, 1])).toBe(2)
      expect(matroidRank(M, [0, 1, 2])).toBe(2)
    })

    it('should compute rank correctly for graphic matroid', () => {
      const M = graphicMatroid(3, [
        { u: 0, v: 1 },
        { u: 1, v: 2 },
        { u: 0, v: 2 }
      ])
      expect(matroidRank(M, [0])).toBe(1)
      expect(matroidRank(M, [0, 1])).toBe(2)
      expect(matroidRank(M, [0, 1, 2])).toBe(2)
    })
  })

  describe('Bases', () => {
    it('should find all bases of U_{2,3}', () => {
      const M = uniformMatroid(2, 3)
      const bases = findBases(M)
      expect(bases.length).toBe(3)
      bases.forEach(b => expect(b.length).toBe(2))
    })

    it('should find all bases of U_{1,4}', () => {
      const M = uniformMatroid(1, 4)
      const bases = findBases(M)
      expect(bases.length).toBe(4)
      bases.forEach(b => expect(b.length).toBe(1))
    })
  })

  describe('Circuits', () => {
    it('should find the only circuit of U_{2,3}', () => {
      const M = uniformMatroid(2, 3)
      const circuits = findCircuits(M)
      expect(circuits.length).toBe(1)
      expect(circuits[0].length).toBe(3)
    })

    it('should find no circuits in free matroid', () => {
      const M = freeMatroid(3)
      const circuits = findCircuits(M)
      expect(circuits.length).toBe(0)
    })
  })

  describe('Independent Sets', () => {
    it('should find all independent sets of U_{1,3}', () => {
      const M = uniformMatroid(1, 3)
      const indep = findAllIndependentSets(M)
      // 1 empty + 3 singletons = 4
      expect(indep.length).toBe(4)
    })

    it('should find all independent sets of U_{2,2}', () => {
      const M = uniformMatroid(2, 2)
      const indep = findAllIndependentSets(M)
      // 1 empty + 2 singletons + 1 pair = 4
      expect(indep.length).toBe(4)
    })
  })

  describe('Flats', () => {
    it('should find flats of U_{2,3}', () => {
      const M = uniformMatroid(2, 3)
      const flats = findFlats(M)
      // The empty set, the whole ground set, and all singletons are flats
      expect(flats.length).toBeGreaterThan(0)
    })
  })

  describe('Closure', () => {
    it('should compute closure correctly', () => {
      const M = uniformMatroid(2, 3)
      const cl = closure(M, [0])
      // In U_{2,3}, closure of {0} is {0}
      expect(cl.length).toBe(1)
    })
  })

  describe('Dual Matroid', () => {
    it('should create dual of U_{2,4}', () => {
      const M = uniformMatroid(2, 4)
      const Mstar = dualMatroid(M)
      // U_{2,4}* = U_{2,4}
      expect(matroidRank(Mstar, Mstar.groundSet)).toBe(2)
    })

    it('should compute dual rank correctly', () => {
      const M = uniformMatroid(2, 4)
      const dr = dualRank(M, [0, 1])
      // r*(S) = |S| + r(E\S) - r(E) = 2 + 2 - 2 = 2
      expect(dr).toBe(2)
    })
  })

  describe('Basis Exchange', () => {
    it('should verify basis exchange axiom for U_{2,4}', () => {
      const M = uniformMatroid(2, 4)
      expect(verifyBasisExchange(M)).toBe(true)
    })
  })

  describe('Deletion', () => {
    it('should delete elements correctly', () => {
      const M = uniformMatroid(2, 4)
      const del = matroidDeletion(M, [3])
      expect(del.groundSet.length).toBe(3)
      expect(del.isIndependent([0, 1])).toBe(true)
    })
  })

  describe('Contraction', () => {
    it('should contract elements correctly', () => {
      const M = uniformMatroid(2, 4)
      const contracted = matroidContraction(M, [0])
      expect(contracted.groundSet.length).toBe(3)
    })
  })

  describe('Direct Sum', () => {
    it('should compute direct sum of matroids', () => {
      const M1 = uniformMatroid(1, 2)
      const M2 = uniformMatroid(1, 2)
      const sum = matroidDirectSum(M1, M2)
      expect(sum.groundSet.length).toBe(4)
    })
  })

  describe('Greedy Algorithm', () => {
    it('should find maximum weight independent set', () => {
      const M = uniformMatroid(2, 4)
      const weights = new Map<number, number>()
      weights.set(0, 4)
      weights.set(1, 3)
      weights.set(2, 2)
      weights.set(3, 1)
      const result = greedyAlgorithm(M, weights)
      expect(result.independentSet.length).toBe(2)
      expect(result.totalWeight).toBe(7) // 4 + 3
    })

    it('should handle single element case', () => {
      const M = uniformMatroid(1, 3)
      const weights = new Map<number, number>()
      weights.set(0, 5)
      weights.set(1, 3)
      weights.set(2, 10)
      const result = greedyAlgorithm(M, weights)
      expect(result.independentSet).toEqual([2])
      expect(result.totalWeight).toBe(10)
    })
  })

  describe('Connectivity', () => {
    it('should find connected components of U_{2,3}', () => {
      const M = uniformMatroid(2, 3)
      const components = connectedComponents(M)
      expect(components.length).toBe(1)
    })

    it('should detect disconnected matroid', () => {
      const M1 = uniformMatroid(1, 2)
      const M2 = uniformMatroid(1, 2)
      const sum = matroidDirectSum(M1, M2)
      expect(isConnected(sum)).toBe(false)
    })

    it('should detect connected matroid', () => {
      const M = uniformMatroid(2, 3)
      expect(isConnected(M)).toBe(true)
    })
  })

  describe('Environment', () => {
    it('should create matroid theory environment', () => {
      const env = createMatroidTheoryEnv()
      expect(env.has('Matroid')).toBe(true)
      expect(env.has('IndependentSet')).toBe(true)
      expect(env.has('Circuit')).toBe(true)
      expect(env.has('RankFunction')).toBe(true)
      expect(env.has('DualMatroid')).toBe(true)
    })
  })

  describe('Theorem Tests', () => {
    it('should pass all matroid theory theorem tests', () => {
      const results = runMatroidTheoryTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const { name, result } of results) {
        expect(result, `Theorem ${name}`).toBe(true)
      }
    })
  })
})
