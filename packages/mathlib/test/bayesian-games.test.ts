import { describe, it, expect } from 'vitest'
import {
  createBayesianGamesEnv, createTypeSpace, typeProbability, isValidType,
  createBayesianGame, getBayesianPayoff,
  simpleBayesianGame, firstPriceAuction,
  createBayesianStrategy, getStrategyAction,
  generateAllPureStrategies,
  expectedUtility, exAnteExpectedUtility,
  findPureBayesNashEquilibria,
  computeInformationSets,
  valueOfInformation,
  runBayesianGamesTheorems
} from '../src/GameTheory/BayesianGames.js'

describe('GameTheory.BayesianGames', () => {
  describe('createBayesianGamesEnv', () => {
    it('creates environment with all axioms', () => {
      const env = createBayesianGamesEnv()
      expect(env.has('BayesianGame')).toBe(true)
      expect(env.has('Type')).toBe(true)
      expect(env.has('BayesNashEquilibrium')).toBe(true)
    })
  })

  describe('type space', () => {
    it('creates type space', () => {
      const ts = createTypeSpace('P1', ['High', 'Low'], [0.6, 0.4])
      expect(ts.types.length).toBe(2)
      expect(Math.abs(ts.probabilities[0] - 0.6)).toBeLessThan(1e-10)
    })
  })

  describe('bayesian game', () => {
    it('creates simple bayesian game', () => {
      const game = simpleBayesianGame()
      expect(game.players.length).toBe(2)
      expect(game.typeSpaces.length).toBe(2)
    })

    it('gets payoffs', () => {
      const game = simpleBayesianGame()
      const payoff = getBayesianPayoff(game, ['Strong', 'Weak'], ['Fight', 'Fight'])
      expect(payoff).not.toBeNull()
      expect(payoff![0]).toBe(2)
      expect(payoff![1]).toBe(-2)
    })
  })

  describe('strategies', () => {
    it('creates strategy', () => {
      const strat = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
      expect(getStrategyAction(strat, 'Strong')).toBe('Fight')
      expect(getStrategyAction(strat, 'Weak')).toBe('Retreat')
    })
    it('generates all pure strategies', () => {
      const ts = createTypeSpace('P1', ['A', 'B'], [0.5, 0.5])
      const strats = generateAllPureStrategies(ts, ['X', 'Y'])
      expect(strats.length).toBe(4) // 2^2 = 4
    })
  })

  describe('expected utility', () => {
    it('computes expected utility', () => {
      const game = simpleBayesianGame()
      const s0 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
      const s1 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
      const eu = expectedUtility(game, 0, 'Strong', [s0, s1])
      expect(typeof eu).toBe('number')
      expect(isNaN(eu)).toBe(false)
    })
  })

  it('ex ante expected utility', () => {
    const game = simpleBayesianGame()
    const s0 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    const s1 = createBayesianStrategy([['Strong', 'Fight'], ['Weak', 'Retreat']])
    const eu = exAnteExpectedUtility(game, 0, [s0, s1])
    expect(typeof eu).toBe('number')
    expect(isNaN(eu)).toBe(false)
  })

  describe('Bayes-Nash equilibrium', () => {
    it('finds BNE', () => {
      const game = simpleBayesianGame()
      const bne = findPureBayesNashEquilibria(game)
      expect(bne.length).toBeGreaterThanOrEqual(1)
      expect(bne.every(b => b.length === 2)).toBe(true)
    })
  })

  describe('runBayesianGamesTheorems', () => {
    it('passes all theorems', () => {
      const results = runBayesianGamesTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
