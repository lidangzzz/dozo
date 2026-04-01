/**
 * Tests for Game Theory (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createGameTheoryEnv,
  createGame,
  bestResponse,
  dominantStrategies,
  nashEquilibrium2x2,
  isNashEquilibrium,
  isZeroSum,
  minimaxValue,
  minimaxStrategy,
  prisonersDilemma,
  battleOfTheSexes,
  matchingPennies,
  isParetoOptimal,
  paretoOptimalOutcomes,
  verifyMinimaxTheorem,
  runGameTheoryTheorems,
} from '../src/GameTheory/Basic'

describe('Game Theory', () => {
  it('should create environment', () => {
    const env = createGameTheoryEnv()
    expect(env.has('Game')).toBe(true)
    expect(env.has('NashEquilibrium')).toBe(true)
    expect(env.has('Strategy')).toBe(true)
  })

  it('should create a normal form game', () => {
    const game = createGame(
      [[3, 0], [5, 1]],
      [[3, 5], [0, 1]]
    )
    expect(game.rows).toBe(2)
    expect(game.cols).toBe(2)
    expect(game.payoffs1[0][0]).toBe(3)
    expect(game.payoffs2[1][1]).toBe(1)
  })

  it('should compute best response', () => {
    const pd = prisonersDilemma()
    // Against opponent playing Cooperate (index 0), best response is Defect (index 1)
    const br = bestResponse(pd, 1, [1, 0])
    expect(br[1]).toBe(1)
  })

  it('should identify dominant strategies in prisoner\'s dilemma', () => {
    const pd = prisonersDilemma()
    const dom1 = dominantStrategies(pd, 1)
    const dom2 = dominantStrategies(pd, 2)
    // Defect (index 1) dominates Cooperate (index 0) for both players
    expect(dom1).toContain(1)
    expect(dom2).toContain(1)
  })

  it('should compute Nash equilibrium for 2x2 games', () => {
    const mp = matchingPennies()
    const nash = nashEquilibrium2x2(mp)
    expect(nash.p1.length).toBe(2)
    expect(nash.p2.length).toBe(2)
    expect(nash.p1[0] + nash.p1[1]).toBeCloseTo(1)
    expect(nash.p2[0] + nash.p2[1]).toBeCloseTo(1)
  })

  it('should verify Nash equilibrium for matching pennies', () => {
    const mp = matchingPennies()
    const nash = nashEquilibrium2x2(mp)
    // Matching pennies mixed NE is (0.5, 0.5) for both players
    expect(nash.p1[0]).toBeCloseTo(0.5)
    expect(nash.p2[0]).toBeCloseTo(0.5)
    expect(isNashEquilibrium(mp, nash.p1, nash.p2)).toBe(true)
  })

  it('should verify Nash equilibrium for prisoner\'s dilemma', () => {
    const pd = prisonersDilemma()
    // (Defect, Defect) is a pure Nash equilibrium
    expect(isNashEquilibrium(pd, [0, 1], [0, 1])).toBe(true)
    // (Cooperate, Cooperate) is not a Nash equilibrium
    expect(isNashEquilibrium(pd, [1, 0], [1, 0])).toBe(false)
  })

  it('should verify Nash equilibria for battle of the sexes', () => {
    const bos = battleOfTheSexes()
    // (Opera, Opera) = (0,0)
    expect(isNashEquilibrium(bos, [1, 0], [1, 0])).toBe(true)
    // (Football, Football) = (1,1)
    expect(isNashEquilibrium(bos, [0, 1], [0, 1])).toBe(true)
    // Mixed equilibrium
    const nash = nashEquilibrium2x2(bos)
    expect(isNashEquilibrium(bos, nash.p1, nash.p2)).toBe(true)
  })

  it('should detect zero-sum games', () => {
    expect(isZeroSum(matchingPennies())).toBe(true)
    expect(isZeroSum(prisonersDilemma())).toBe(false)
    expect(isZeroSum(battleOfTheSexes())).toBe(false)
  })

  it('should compute minimax value for matching pennies', () => {
    const mp = matchingPennies()
    expect(minimaxValue(mp)).toBeCloseTo(0)
  })

  it('should compute minimax strategy', () => {
    const mp = matchingPennies()
    const strat = minimaxStrategy(mp, 1)
    expect(strat.length).toBe(2)
    expect(strat[0] + strat[1]).toBeCloseTo(1)
  })

  it('should return prisoner\'s dilemma correctly', () => {
    const pd = prisonersDilemma()
    expect(pd.payoffs1[0][0]).toBe(-1) // (Coop, Coop)
    expect(pd.payoffs1[1][0]).toBe(0)  // (Defect, Coop)
  })

  it('should return battle of the sexes correctly', () => {
    const bos = battleOfTheSexes()
    expect(bos.payoffs1[0][0]).toBe(3) // (Opera, Opera)
    expect(bos.payoffs2[0][0]).toBe(2)
    expect(bos.payoffs1[1][1]).toBe(2) // (Football, Football)
    expect(bos.payoffs2[1][1]).toBe(3)
  })

  it('should return matching pennies correctly', () => {
    const mp = matchingPennies()
    expect(mp.payoffs1[0][0]).toBe(1)
    expect(mp.payoffs1[0][1]).toBe(-1)
    expect(mp.payoffs2[0][0]).toBe(-1)
    expect(mp.payoffs2[0][1]).toBe(1)
  })

  it('should identify Pareto optimal outcomes', () => {
    const pd = prisonersDilemma()
    // (Cooperate, Cooperate) is Pareto optimal
    expect(isParetoOptimal(pd, 0, 0)).toBe(true)
    // (Defect, Cooperate) is Pareto optimal
    expect(isParetoOptimal(pd, 1, 0)).toBe(true)
    // (Cooperate, Defect) is Pareto optimal
    expect(isParetoOptimal(pd, 0, 1)).toBe(true)
    // (Defect, Defect) is NOT Pareto optimal
    expect(isParetoOptimal(pd, 1, 1)).toBe(false)
  })

  it('should list all Pareto optimal outcomes', () => {
    const pd = prisonersDilemma()
    const pareto = paretoOptimalOutcomes(pd)
    expect(pareto.length).toBe(3)
    expect(pareto).toContainEqual([0, 0])
    expect(pareto).toContainEqual([1, 0])
    expect(pareto).toContainEqual([0, 1])
  })

  it('should verify minimax theorem for zero-sum games', () => {
    const mp = matchingPennies()
    expect(verifyMinimaxTheorem(mp)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runGameTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
