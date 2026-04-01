import { describe, it, expect } from 'vitest'
import {
  createRepeatedGamesEnv, createStageGame, getPayoff,
  prisonersDilemma, coordinationGame, battleOfTheSexes,
  findPureNashEquilibria, findDominantStrategies,
  repeatedGame,
  alwaysCooperate, alwaysDefect, grimTrigger, titForTat, suspiciousTitForTat, pavlov,
  simulateRepeatedGame,
  minmaxPayoff, individuallyRationalPayoffs,
  isFeasible, isIndividuallyRational, folkTheoremCheck,
  minDiscountFactorGrimTrigger, isGrimTriggerSPE,
  sustainablePayoffs,
  runRepeatedGamesTheorems,
} from '../src/GameTheory/RepeatedGames.js'
describe('GameTheory.RepeatedGames', () => {
  describe('createRepeatedGamesEnv', () => {
    it('creates environment', () => {
      const env = createRepeatedGamesEnv()
      expect(env.has('RepeatedGame')).toBe(true)
      expect(env.has('TriggerStrategy')).toBe(true)
      expect(env.has('FolkTheorem')).toBe(true)
    })
  })

  describe('stage games', () => {
    it('prisoner dilemma', () => {
      const pd = prisonersDilemma()
      const nash = findPureNashEquilibria(pd)
      expect(nash.length).toBe(1)
      expect(nash[0][0]).toBe('Defect')
      expect(nash[0][1]).toBe('Defect')
    })
    it('dominant strategy in PD', () => {
      const pd = prisonersDilemma()
      expect(findDominantStrategies(pd, 0)).toContain('Defect')
      expect(findDominantStrategies(pd, 1)).toContain('Defect')
    })
    it('coordination game Nash', () => {
      const cg = coordinationGame()
      expect(findPureNashEquilibria(cg).length).toBe(2)
    })
    it('battle of sexes Nash', () => {
      const bot = battleOfTheSexes()
      expect(findPureNashEquilibria(bot).length).toBe(2)
    })
  })

  describe('strategies', () => {
    it('grim trigger cooperates', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.9)
      const result = simulateRepeatedGame(rg, grimTrigger(), grimTrigger(), 10)
      expect(result.history.every(r => r[0] === 'Cooperate')).toBe(true)
    })
    it('grim trigger punishes', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.9)
      const result = simulateRepeatedGame(rg, grimTrigger(), alwaysDefect(), 10)
      expect(result.history.slice(1).every(r => r[0] === 'Defect')).toBe(true)
    })
    it('tit-for-tat mutual cooperation', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.9)
      const result = simulateRepeatedGame(rg, titForTat(), titForTat(), 10)
      expect(result.history.every(r => r[0] === 'Cooperate')).toBe(true)
    })
    it('tit-for-tat vs always defect', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.9)
      const result = simulateRepeatedGame(rg, titForTat(), alwaysDefect(), 10)
      expect(result.history[0][0]).toBe('Cooperate')
      expect(result.history.slice(1).every(r => r[0] === 'Defect')).toBe(true)
    })
    it('pavlov mutual cooperation', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.9)
      const result = simulateRepeatedGame(rg, pavlov(), pavlov(), 10)
      expect(result.history.every(r => r[0] === 'Cooperate')).toBe(true)
    })
  })

  describe('discounted payoffs', () => {
    it('computes discounted payoff', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.5)
      const result = simulateRepeatedGame(rg, alwaysCooperate(), alwaysCooperate(), 5)
      const expected = 3 * (1 + 0.5 + 0.25 + 0.125 + 0.0625)
      expect(Math.abs(result.discountedPayoffs[0] - expected)).toBeLessThan(0.01)
    })
    it('computes average payoff', () => {
      const pd = prisonersDilemma()
      const rg = repeatedGame(pd, 0.9)
      const result = simulateRepeatedGame(rg, alwaysCooperate(), alwaysCooperate(), 10)
      expect(Math.abs(result.averagePayoffs[0] - 3)).toBeLessThan(0.01)
    })
  })

  describe('folk theorem', () => {
    it('minmax payoff in PD', () => {
      const pd = prisonersDilemma()
      expect(minmaxPayoff(pd, 0)).toBe(1)
      expect(minmaxPayoff(pd, 1)).toBe(1)
    })
    it('feasible payoffs', () => {
      const pd = prisonersDilemma()
      expect(isFeasible(pd, [3, 3])).toBe(true)
      expect(isFeasible(pd, [1, 1])).toBe(true)
    })
    it('individually rational', () => {
      const pd = prisonersDilemma()
      expect(isIndividuallyRational(pd, [3, 3])).toBe(true)
      expect(isIndividuallyRational(pd, [1, 1])).toBe(true)
    })
    it('folk theorem check', () => {
      const pd = prisonersDilemma()
      expect(folkTheoremCheck(pd, [3, 3], 0.9)).toBe(true)
      expect(folkTheoremCheck(pd, [0, 5], 0.9)).toBe(false)
    })
    it('min discount factor for PD', () => {
      expect(Math.abs(minDiscountFactorGrimTrigger(5, 3, 1) - 0.5)).toBeLessThan(1e-10)
    })
    it('grim trigger SPE for PD', () => {
      expect(isGrimTriggerSPE(0.9, 5, 3, 1)).toBe(true)
      expect(isGrimTriggerSPE(0.3, 5, 3, 1)).toBe(false)
    })
  })

  describe('runRepeatedGamesTheorems', () => {
    it('passes all theorems', () => {
      const results = runRepeatedGamesTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
