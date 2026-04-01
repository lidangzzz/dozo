/**
 * Tests for Game Theory - Nash Equilibrium (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createNashEquilibriumEnv,
  createNormalFormGame,
  prisonersDilemma,
  battleOfTheSexes,
  matchingPennies,
  coordinationGame,
  mixedStrategyPayoff,
  bestResponse,
  isNashEquilibrium,
  findNashEquilibrium,
  findMixedNashEquilibrium,
  dominatesStrictly,
  dominatesWeakly,
  iteratedElimination,
  paretoOptimal,
  isZeroSum,
  minimax,
  maximin,
  nashWelfare,
  nashWelfareMixed,
  correlatedEquilibrium,
  runNashEquilibriumTheorems,
} from '../src/GameTheory/NashEquilibrium'

describe('Nash Equilibrium', () => {
  // -------------------------------------------------------------------------
  // Environment
  // -------------------------------------------------------------------------
  it('should create Nash equilibrium environment', () => {
    const env = createNashEquilibriumEnv()
    expect(env.has('NashEquilibrium')).toBe(true)
    expect(env.has('MixedStrategy')).toBe(true)
    expect(env.has('BestResponse')).toBe(true)
  })

  // -------------------------------------------------------------------------
  // Classic game construction
  // -------------------------------------------------------------------------
  it('should construct a normal form game', () => {
    const game = createNormalFormGame(
      [['A', 'B'], ['C', 'D']],
      [[3, 0], [5, 1]],
      [[3, 5], [0, 1]]
    )
    expect(game.players).toBe(2)
    expect(game.strategies[0]).toEqual(['A', 'B'])
    expect(game.strategies[1]).toEqual(['C', 'D'])
    expect(game.payoffs1[0][0]).toBe(3)
    expect(game.payoffs2[1][1]).toBe(1)
  })

  it('should return correct prisoner\'s dilemma payoffs', () => {
    const pd = prisonersDilemma()
    // (Cooperate, Cooperate)
    expect(pd.payoffs1[0][0]).toBe(-1)
    expect(pd.payoffs2[0][0]).toBe(-1)
    // (Defect, Cooperate)
    expect(pd.payoffs1[1][0]).toBe(0)
    expect(pd.payoffs2[1][0]).toBe(-3)
    // (Defect, Defect)
    expect(pd.payoffs1[1][1]).toBe(-2)
    expect(pd.payoffs2[1][1]).toBe(-2)
  })

  it('should return correct battle of the sexes payoffs', () => {
    const bos = battleOfTheSexes()
    expect(bos.payoffs1[0][0]).toBe(3)
    expect(bos.payoffs2[0][0]).toBe(2)
    expect(bos.payoffs1[1][1]).toBe(2)
    expect(bos.payoffs2[1][1]).toBe(3)
  })

  it('should return correct matching pennies payoffs', () => {
    const mp = matchingPennies()
    expect(mp.payoffs1[0][0]).toBe(1)
    expect(mp.payoffs1[0][1]).toBe(-1)
    expect(mp.payoffs2[0][0]).toBe(-1)
    expect(mp.payoffs2[0][1]).toBe(1)
  })

  it('should return correct coordination game payoffs', () => {
    const coord = coordinationGame()
    expect(coord.payoffs1[0][0]).toBe(2)
    expect(coord.payoffs2[0][0]).toBe(2)
    expect(coord.payoffs1[1][1]).toBe(1)
    expect(coord.payoffs2[1][1]).toBe(1)
  })

  // -------------------------------------------------------------------------
  // Mixed strategy expected payoff
  // -------------------------------------------------------------------------
  it('should compute mixed strategy payoff correctly', () => {
    const pd = prisonersDilemma()
    // Pure (Defect, Defect): both get -2
    expect(mixedStrategyPayoff(pd, 1, [0, 1], [0, 1])).toBeCloseTo(-2)
    expect(mixedStrategyPayoff(pd, 2, [0, 1], [0, 1])).toBeCloseTo(-2)
    // Pure (Cooperate, Cooperate): both get -1
    expect(mixedStrategyPayoff(pd, 1, [1, 0], [1, 0])).toBeCloseTo(-1)
    expect(mixedStrategyPayoff(pd, 2, [1, 0], [1, 0])).toBeCloseTo(-1)
  })

  it('should compute expected payoff for mixed strategies', () => {
    const mp = matchingPennies()
    // With (0.5, 0.5) vs (0.5, 0.5), both players get 0
    expect(mixedStrategyPayoff(mp, 1, [0.5, 0.5], [0.5, 0.5])).toBeCloseTo(0)
    expect(mixedStrategyPayoff(mp, 2, [0.5, 0.5], [0.5, 0.5])).toBeCloseTo(0)
  })

  // -------------------------------------------------------------------------
  // Best response
  // -------------------------------------------------------------------------
  it('should compute best response correctly', () => {
    const pd = prisonersDilemma()
    // Against opponent playing Cooperate (index 0), best response is Defect (index 1)
    const br = bestResponse(pd, 1, [1, 0])
    expect(br[1]).toBe(1)
    // Against opponent playing Defect (index 1), best response is Defect (index 1)
    const br2 = bestResponse(pd, 1, [0, 1])
    expect(br2[1]).toBe(1)
  })

  // -------------------------------------------------------------------------
  // Nash equilibrium verification
  // -------------------------------------------------------------------------
  describe('isNashEquilibrium', () => {
    it('should verify (Defect, Defect) is NE in prisoner\'s dilemma', () => {
      const pd = prisonersDilemma()
      expect(isNashEquilibrium(pd, [0, 1], [0, 1])).toBe(true)
    })

    it('should reject (Cooperate, Cooperate) as NE in prisoner\'s dilemma', () => {
      const pd = prisonersDilemma()
      expect(isNashEquilibrium(pd, [1, 0], [1, 0])).toBe(false)
    })

    it('should verify matching pennies mixed NE', () => {
      const mp = matchingPennies()
      expect(isNashEquilibrium(mp, [0.5, 0.5], [0.5, 0.5])).toBe(true)
    })

    it('should reject non-NE in matching pennies', () => {
      const mp = matchingPennies()
      // No pure strategy is a NE
      expect(isNashEquilibrium(mp, [1, 0], [1, 0])).toBe(false)
      expect(isNashEquilibrium(mp, [1, 0], [0, 1])).toBe(false)
      expect(isNashEquilibrium(mp, [0, 1], [1, 0])).toBe(false)
      expect(isNashEquilibrium(mp, [0, 1], [0, 1])).toBe(false)
    })

    it('should verify battle of the sexes pure NEs', () => {
      const bos = battleOfTheSexes()
      // (Opera, Opera)
      expect(isNashEquilibrium(bos, [1, 0], [1, 0])).toBe(true)
      // (Football, Football)
      expect(isNashEquilibrium(bos, [0, 1], [0, 1])).toBe(true)
      // (Opera, Football) is NOT a NE
      expect(isNashEquilibrium(bos, [1, 0], [0, 1])).toBe(false)
    })

    it('should verify coordination game pure NEs', () => {
      const coord = coordinationGame()
      expect(isNashEquilibrium(coord, [1, 0], [1, 0])).toBe(true)
      expect(isNashEquilibrium(coord, [0, 1], [0, 1])).toBe(true)
      expect(isNashEquilibrium(coord, [1, 0], [0, 1])).toBe(false)
    })
  })

  // -------------------------------------------------------------------------
  // findNashEquilibrium (pure)
  // -------------------------------------------------------------------------
  describe('findNashEquilibrium (pure)', () => {
    it('should find unique NE in prisoner\'s dilemma', () => {
      const pd = prisonersDilemma()
      const ne = findNashEquilibrium(pd)
      expect(ne).toEqual([[1, 1]])
    })

    it('should find two pure NEs in battle of the sexes', () => {
      const bos = battleOfTheSexes()
      const ne = findNashEquilibrium(bos)
      expect(ne.length).toBe(2)
      expect(ne).toContainEqual([0, 0])
      expect(ne).toContainEqual([1, 1])
    })

    it('should find no pure NE in matching pennies', () => {
      const mp = matchingPennies()
      const ne = findNashEquilibrium(mp)
      expect(ne.length).toBe(0)
    })

    it('should find two pure NEs in coordination game', () => {
      const coord = coordinationGame()
      const ne = findNashEquilibrium(coord)
      expect(ne.length).toBe(2)
      expect(ne).toContainEqual([0, 0])
      expect(ne).toContainEqual([1, 1])
    })
  })

  // -------------------------------------------------------------------------
  // findMixedNashEquilibrium (2x2 analytical)
  // -------------------------------------------------------------------------
  describe('findMixedNashEquilibrium', () => {
    it('should find matching pennies mixed NE at 50/50', () => {
      const mp = matchingPennies()
      const ne = findMixedNashEquilibrium(mp)
      expect(ne.p1[0]).toBeCloseTo(0.5)
      expect(ne.p1[1]).toBeCloseTo(0.5)
      expect(ne.p2[0]).toBeCloseTo(0.5)
      expect(ne.p2[1]).toBeCloseTo(0.5)
      expect(isNashEquilibrium(mp, ne.p1, ne.p2)).toBe(true)
    })

    it('should find battle of the sexes mixed NE', () => {
      const bos = battleOfTheSexes()
      const ne = findMixedNashEquilibrium(bos)
      expect(isNashEquilibrium(bos, ne.p1, ne.p2)).toBe(true)
    })

    it('should find prisoner\'s dilemma mixed NE (pure Defect)', () => {
      const pd = prisonersDilemma()
      const ne = findMixedNashEquilibrium(pd)
      expect(isNashEquilibrium(pd, ne.p1, ne.p2)).toBe(true)
    })
  })

  // -------------------------------------------------------------------------
  // Dominance
  // -------------------------------------------------------------------------
  describe('dominance', () => {
    it('should identify strict dominance in prisoner\'s dilemma', () => {
      const pd = prisonersDilemma()
      // Defect (1) strictly dominates Cooperate (0) for both players
      expect(dominatesStrictly(pd, 1, 1, 0)).toBe(true)
      expect(dominatesStrictly(pd, 2, 1, 0)).toBe(true)
      // Cooperate does not dominate Defect
      expect(dominatesStrictly(pd, 1, 0, 1)).toBe(false)
      expect(dominatesStrictly(pd, 2, 0, 1)).toBe(false)
    })

    it('should identify weak dominance', () => {
      // Create a game where a strategy weakly dominates another
      const game = createNormalFormGame(
        [['A', 'B'], ['A', 'B']],
        [[2, 1], [2, 0]],
        [[2, 1], [2, 0]]
      )
      // Row 0 weakly dominates row 1: (2 >= 2, 1 >= 0) with strict in one case
      expect(dominatesWeakly(game, 1, 0, 1)).toBe(true)
      // Row 1 does not weakly dominate row 0
      expect(dominatesWeakly(game, 1, 1, 0)).toBe(false)
    })

    it('should handle no dominance in matching pennies', () => {
      const mp = matchingPennies()
      expect(dominatesStrictly(mp, 1, 0, 1)).toBe(false)
      expect(dominatesStrictly(mp, 1, 1, 0)).toBe(false)
      expect(dominatesStrictly(mp, 2, 0, 1)).toBe(false)
      expect(dominatesStrictly(mp, 2, 1, 0)).toBe(false)
    })
  })

  // -------------------------------------------------------------------------
  // Iterated elimination
  // -------------------------------------------------------------------------
  describe('iteratedElimination', () => {
    it('should eliminate Cooperate in prisoner\'s dilemma', () => {
      const pd = prisonersDilemma()
      const result = iteratedElimination(pd)
      expect(result.player1).toEqual([1])
      expect(result.player2).toEqual([1])
    })

    it('should not eliminate anything in matching pennies', () => {
      const mp = matchingPennies()
      const result = iteratedElimination(mp)
      expect(result.player1).toEqual([0, 1])
      expect(result.player2).toEqual([0, 1])
    })

    it('should preserve Nash equilibria after elimination', () => {
      const pd = prisonersDilemma()
      const ne = findNashEquilibrium(pd)
      const survivers = iteratedElimination(pd)
      for (const [i, j] of ne) {
        expect(survivers.player1).toContain(i)
        expect(survivers.player2).toContain(j)
      }
    })
  })

  // -------------------------------------------------------------------------
  // Pareto optimality
  // -------------------------------------------------------------------------
  describe('paretoOptimal', () => {
    it('should identify Pareto optimal outcomes in prisoner\'s dilemma', () => {
      const pd = prisonersDilemma()
      // (Cooperate, Cooperate) = (-1, -1) is Pareto optimal
      expect(paretoOptimal(pd, 0, 0)).toBe(true)
      // (Defect, Cooperate) = (0, -3) is Pareto optimal
      expect(paretoOptimal(pd, 1, 0)).toBe(true)
      // (Cooperate, Defect) = (-3, 0) is Pareto optimal
      expect(paretoOptimal(pd, 0, 1)).toBe(true)
      // (Defect, Defect) = (-2, -2) is NOT Pareto optimal
      expect(paretoOptimal(pd, 1, 1)).toBe(false)
    })

    it('should identify all outcomes as Pareto optimal in matching pennies', () => {
      const mp = matchingPennies()
      expect(paretoOptimal(mp, 0, 0)).toBe(true)
      expect(paretoOptimal(mp, 0, 1)).toBe(true)
      expect(paretoOptimal(mp, 1, 0)).toBe(true)
      expect(paretoOptimal(mp, 1, 1)).toBe(true)
    })
  })

  // -------------------------------------------------------------------------
  // Zero-sum detection
  // -------------------------------------------------------------------------
  describe('isZeroSum', () => {
    it('should detect matching pennies as zero-sum', () => {
      expect(isZeroSum(matchingPennies())).toBe(true)
    })

    it('should detect prisoner\'s dilemma as NOT zero-sum', () => {
      expect(isZeroSum(prisonersDilemma())).toBe(false)
    })

    it('should detect battle of the sexes as NOT zero-sum', () => {
      expect(isZeroSum(battleOfTheSexes())).toBe(false)
    })
  })

  // -------------------------------------------------------------------------
  // Minimax / Maximin
  // -------------------------------------------------------------------------
  describe('minimax and maximin', () => {
    it('should compute minimax value for matching pennies', () => {
      const mp = matchingPennies()
      expect(minimax(mp)).toBeCloseTo(0)
    })

    it('should compute maximin value for matching pennies', () => {
      const mp = matchingPennies()
      expect(maximin(mp)).toBeCloseTo(0)
    })

    it('should verify minimax = maximin for zero-sum games', () => {
      const mp = matchingPennies()
      expect(Math.abs(minimax(mp) - maximin(mp))).toBeLessThan(1e-8)
    })
  })

  // -------------------------------------------------------------------------
  // Nash welfare
  // -------------------------------------------------------------------------
  describe('nashWelfare', () => {
    it('should compute Nash welfare for pure outcomes', () => {
      const pd = prisonersDilemma()
      // (Cooperate, Cooperate) = (-1, -1) => welfare = 1
      expect(nashWelfare(pd, 0, 0)).toBeCloseTo(1)
      // (Defect, Defect) = (-2, -2) => welfare = 4
      expect(nashWelfare(pd, 1, 1)).toBeCloseTo(4)
    })

    it('should compute Nash welfare for mixed strategies', () => {
      const coord = coordinationGame()
      // (A, A) pure: (2, 2) => welfare = 4
      expect(nashWelfareMixed(coord, [1, 0], [1, 0])).toBeCloseTo(4)
      // (B, B) pure: (1, 1) => welfare = 1
      expect(nashWelfareMixed(coord, [0, 1], [0, 1])).toBeCloseTo(1)
    })
  })

  // -------------------------------------------------------------------------
  // Correlated equilibrium
  // -------------------------------------------------------------------------
  describe('correlatedEquilibrium', () => {
    it('should accept any Nash equilibrium distribution as correlated', () => {
      const pd = prisonersDilemma()
      // (Defect, Defect) as a correlated distribution
      const dist = [[0, 0], [0, 1]]
      expect(correlatedEquilibrium(pd, dist)).toBe(true)
    })

    it('should accept uniform distribution in matching pennies', () => {
      const mp = matchingPennies()
      // Uniform distribution is a correlated equilibrium for matching pennies
      const dist = [[0.25, 0.25], [0.25, 0.25]]
      expect(correlatedEquilibrium(mp, dist)).toBe(true)
    })

    it('should reject invalid distributions', () => {
      const pd = prisonersDilemma()
      // Distribution that doesn't sum to 1
      const badDist = [[0.5, 0], [0, 0]]
      expect(correlatedEquilibrium(pd, badDist)).toBe(false)
    })

    it('should verify correlated equilibrium for battle of the sexes', () => {
      const bos = battleOfTheSexes()
      // A correlated equilibrium that puts weight on (Opera, Opera) and (Football, Football)
      const dist = [[0.5, 0], [0, 0.5]]
      expect(correlatedEquilibrium(bos, dist)).toBe(true)
    })

    it('should reject non-equilibrium correlated distribution', () => {
      const bos = battleOfTheSexes()
      // Putting all weight on (Opera, Football) is NOT a correlated equilibrium
      const dist = [[0, 1], [0, 0]]
      expect(correlatedEquilibrium(bos, dist)).toBe(false)
    })
  })

  // -------------------------------------------------------------------------
  // Theorems
  // -------------------------------------------------------------------------
  it('should pass all Nash equilibrium theorem tests', () => {
    const results = runNashEquilibriumTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
