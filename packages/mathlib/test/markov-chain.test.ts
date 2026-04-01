/**
 * Tests for Markov Chains (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createMarkovChainEnv,
  createChain,
  isValidTransitionMatrix,
  isIrreducible,
  isAperiodic,
  isErgodic,
  stationaryDistribution,
  nStepTransition,
  expectedHittingTime,
  absorbingStates,
  simulate,
  mixingTime,
  detailedBalance,
  runMarkovChainTheorems,
} from '../src/Probability/MarkovChain'

describe('Markov Chains', () => {
  // ---- Environment ----

  it('should create environment with axioms', () => {
    const env = createMarkovChainEnv()
    expect(env.has('MarkovChain')).toBe(true)
    expect(env.has('TransitionMatrix')).toBe(true)
    expect(env.has('StationaryDistribution')).toBe(true)
  })

  // ---- isValidTransitionMatrix ----

  it('should validate a valid transition matrix', () => {
    const P = [
      [0.7, 0.3],
      [0.4, 0.6],
    ]
    expect(isValidTransitionMatrix(P)).toBe(true)
  })

  it('should reject a matrix with negative entries', () => {
    const P = [
      [1.1, -0.1],
      [0.4, 0.6],
    ]
    expect(isValidTransitionMatrix(P)).toBe(false)
  })

  it('should reject a matrix where rows do not sum to 1', () => {
    const P = [
      [0.5, 0.3],
      [0.4, 0.6],
    ]
    expect(isValidTransitionMatrix(P)).toBe(false)
  })

  it('should validate the identity matrix', () => {
    const I = [
      [1, 0, 0],
      [0, 1, 0],
      [0, 0, 1],
    ]
    expect(isValidTransitionMatrix(I)).toBe(true)
  })

  // ---- isIrreducible ----

  it('should detect irreducible chain', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    expect(isIrreducible(chain)).toBe(true)
  })

  it('should detect non-irreducible (reducible) chain', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [1, 0],
        [0, 1],
      ]
    )
    expect(isIrreducible(chain)).toBe(false)
  })

  it('should detect random walk on cycle as irreducible', () => {
    const n = 5
    const P = Array.from({ length: n }, () => new Array(n).fill(0))
    for (let i = 0; i < n; i++) {
      P[i][(i + 1) % n] = 0.5
      P[i][(i - 1 + n) % n] = 0.5
    }
    const states = Array.from({ length: n }, (_, i) => `S${i}`)
    const chain = createChain(states, P)
    expect(isIrreducible(chain)).toBe(true)
  })

  // ---- isAperiodic ----

  it('should detect aperiodic chain with self-loops', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.6, 0.4],
        [0.3, 0.7],
      ]
    )
    expect(isAperiodic(chain)).toBe(true)
  })

  it('should detect periodic chain (2-cycle)', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0, 1],
        [1, 0],
      ]
    )
    expect(isAperiodic(chain)).toBe(false)
  })

  // ---- isErgodic ----

  it('should detect ergodic chain', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.5, 0.5],
        [0.5, 0.5],
      ]
    )
    expect(isErgodic(chain)).toBe(true)
  })

  it('should detect non-ergodic chain (absorbing states)', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [1, 0],
        [0, 1],
      ]
    )
    expect(isErgodic(chain)).toBe(false)
  })

  it('should detect 3-state ergodic chain', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.3, 0.2],
        [0.2, 0.6, 0.2],
        [0.1, 0.3, 0.6],
      ]
    )
    expect(isErgodic(chain)).toBe(true)
  })

  // ---- stationaryDistribution ----

  it('should find stationary distribution for two-state chain', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const pi = stationaryDistribution(chain)
    // Analytical: pi0 = 4/7, pi1 = 3/7
    expect(pi[0]).toBeCloseTo(4 / 7, 4)
    expect(pi[1]).toBeCloseTo(3 / 7, 4)
    expect(pi.reduce((s, v) => s + v, 0)).toBeCloseTo(1, 6)
  })

  it('should find uniform stationary distribution for uniform chain', () => {
    const P = [
      [1 / 3, 1 / 3, 1 / 3],
      [1 / 3, 1 / 3, 1 / 3],
      [1 / 3, 1 / 3, 1 / 3],
    ]
    const chain = createChain(['A', 'B', 'C'], P)
    const pi = stationaryDistribution(chain)
    expect(pi[0]).toBeCloseTo(1 / 3, 6)
    expect(pi[1]).toBeCloseTo(1 / 3, 6)
    expect(pi[2]).toBeCloseTo(1 / 3, 6)
  })

  it('should satisfy pi * P = pi (invariance)', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.3, 0.2],
        [0.2, 0.6, 0.2],
        [0.1, 0.3, 0.6],
      ]
    )
    const pi = stationaryDistribution(chain)
    const P = chain.transitionMatrix
    const n = chain.states.length
    for (let i = 0; i < n; i++) {
      let piP_i = 0
      for (let j = 0; j < n; j++) piP_i += pi[j] * P[j][i]
      expect(piP_i).toBeCloseTo(pi[i], 4)
    }
  })

  // ---- nStepTransition ----

  it('should compute P^0 = identity', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const P0 = nStepTransition(chain, 0)
    expect(P0[0][0]).toBeCloseTo(1, 10)
    expect(P0[0][1]).toBeCloseTo(0, 10)
    expect(P0[1][0]).toBeCloseTo(0, 10)
    expect(P0[1][1]).toBeCloseTo(1, 10)
  })

  it('should compute P^1 = P', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const P1 = nStepTransition(chain, 1)
    expect(P1[0][0]).toBeCloseTo(0.7, 10)
    expect(P1[0][1]).toBeCloseTo(0.3, 10)
    expect(P1[1][0]).toBeCloseTo(0.4, 10)
    expect(P1[1][1]).toBeCloseTo(0.6, 10)
  })

  it('should satisfy Chapman-Kolmogorov: P^(m+n) = P^m * P^n', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.6, 0.4],
        [0.3, 0.7],
      ]
    )
    const P3 = nStepTransition(chain, 3)
    const P5 = nStepTransition(chain, 5)
    const P8 = nStepTransition(chain, 8)
    // P^3 * P^5 should equal P^8
    const P3P5 = P3.map((row, i) =>
      row.map((_, j) => P3[i].reduce((sum, v, k) => sum + v * P5[k][j], 0))
    )
    for (let i = 0; i < 2; i++) {
      for (let j = 0; j < 2; j++) {
        expect(P8[i][j]).toBeCloseTo(P3P5[i][j], 6)
      }
    }
  })

  // ---- expectedHittingTime ----

  it('should have hitting time 0 for same state', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.5, 0],
        [0.3, 0.4, 0.3],
        [0, 0, 1],
      ]
    )
    expect(expectedHittingTime(chain, 0, 0)).toBe(0)
    expect(expectedHittingTime(chain, 1, 1)).toBe(0)
  })

  it('should compute positive hitting time between different states', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.5, 0],
        [0.3, 0.4, 0.3],
        [0, 0, 1],
      ]
    )
    const ht = expectedHittingTime(chain, 0, 2)
    expect(ht).toBeGreaterThan(0)
    expect(isFinite(ht)).toBe(true)
  })

  // ---- absorbingStates ----

  it('should find absorbing states', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.5, 0],
        [0, 1, 0],
        [0, 0.3, 0.7],
      ]
    )
    const absorbing = absorbingStates(chain)
    expect(absorbing).toEqual(['B'])
  })

  it('should return empty for chain with no absorbing states', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    expect(absorbingStates(chain)).toEqual([])
  })

  it('should find multiple absorbing states', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [1, 0, 0],
        [0, 1, 0],
        [0.5, 0, 0.5],
      ]
    )
    const absorbing = absorbingStates(chain)
    expect(absorbing).toEqual(['A', 'B'])
  })

  // ---- simulate ----

  it('should simulate chain for correct number of steps', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const path = simulate(chain, 50, 42)
    expect(path.length).toBe(51) // initial + 50 steps
  })

  it('should produce valid state labels', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.3, 0.2],
        [0.2, 0.6, 0.2],
        [0.1, 0.3, 0.6],
      ]
    )
    const path = simulate(chain, 100, 42)
    const validStates = new Set(chain.states)
    path.forEach(s => {
      expect(validStates.has(s)).toBe(true)
    })
  })

  it('should stay in absorbing state once entered', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [1, 0],
        [0.5, 0.5],
      ],
      [1, 0] // start in state A (absorbing)
    )
    const path = simulate(chain, 20, 42)
    // Should always be 'A'
    path.forEach(s => {
      expect(s).toBe('A')
    })
  })

  // ---- mixingTime ----

  it('should estimate mixing time for ergodic chain', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.7, 0.3],
        [0.4, 0.6],
      ]
    )
    const mt = mixingTime(chain, 0.01)
    expect(mt).toBeGreaterThan(0)
    expect(mt).toBeLessThan(50)
  })

  it('should have mixing time 1 for chain with immediate convergence', () => {
    // Chain where P = [[0.6, 0.4], [0.6, 0.4]] converges in 1 step
    const chain = createChain(
      ['A', 'B'],
      [
        [0.6, 0.4],
        [0.6, 0.4],
      ]
    )
    const mt = mixingTime(chain, 0.01)
    expect(mt).toBeLessThanOrEqual(1)
  })

  // ---- detailedBalance ----

  it('should satisfy detailed balance for symmetric chain', () => {
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.5, 0.25, 0.25],
        [0.25, 0.5, 0.25],
        [0.25, 0.25, 0.5],
      ]
    )
    expect(detailedBalance(chain)).toBe(true)
  })

  it('should detect detailed balance violation', () => {
    // Non-symmetric chain that is NOT reversible
    const chain = createChain(
      ['A', 'B', 'C'],
      [
        [0.0, 1.0, 0.0],
        [0.0, 0.0, 1.0],
        [0.5, 0.0, 0.5],
      ]
    )
    // This chain is not reversible
    expect(detailedBalance(chain)).toBe(false)
  })

  it('should satisfy detailed balance for two-state symmetric chain', () => {
    const chain = createChain(
      ['A', 'B'],
      [
        [0.5, 0.5],
        [0.5, 0.5],
      ]
    )
    expect(detailedBalance(chain)).toBe(true)
  })

  // ---- Doubly stochastic ----

  it('should verify doubly stochastic matrix', () => {
    const P = [
      [0.5, 0.25, 0.25],
      [0.25, 0.5, 0.25],
      [0.25, 0.25, 0.5],
    ]
    expect(isValidTransitionMatrix(P)).toBe(true)
    // Check columns sum to 1
    for (let j = 0; j < 3; j++) {
      let colSum = 0
      for (let i = 0; i < 3; i++) colSum += P[i][j]
      expect(colSum).toBeCloseTo(1, 10)
    }
  })

  // ---- Run all theorems ----

  it('should pass all Markov chain theorem tests', () => {
    const results = runMarkovChainTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) {
      console.log('Failed theorems:', failed.map(f => f.name))
    }
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
