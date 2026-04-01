/**
 * Tests for Cooperative Game Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createCooperativeGamesEnv,
  createCoalitionalGame,
  weightedVotingGame,
  grandCoalition,
  coalitionSize,
  inCoalition,
  addToCoalition,
  removeFromCoalition,
  marginalContribution,
  shapleyValue,
  shapleyValues,
  isInCore,
  coreNonEmpty,
  excess,
  nucleolus2Player,
  banzhafPower,
  banzhafPowerIndices,
  shapleyShubikIndex,
  shapleyShubikIndices,
  runCooperativeGamesTheorems
} from '../src/GameTheory/CooperativeGames'

describe('Cooperative Game Theory', () => {
  it('should create environment', () => {
    const env = createCooperativeGamesEnv()
    expect(env.has('CoalitionalGame')).toBe(true)
    expect(env.has('ShapleyValue')).toBe(true)
    expect(env.has('Core')).toBe(true)
    expect(env.has('PowerIndex')).toBe(true)
  })

  // --- Coalition Utilities ---
  describe('Coalition Utilities', () => {
    it('should compute grand coalition', () => {
      expect(grandCoalition(3)).toBe(7)  // 0b111
      expect(grandCoalition(4)).toBe(15) // 0b1111
    })

    it('should compute coalition size', () => {
      expect(coalitionSize(0)).toBe(0)
      expect(coalitionSize(1)).toBe(1)
      expect(coalitionSize(7)).toBe(3)
      expect(coalitionSize(5)).toBe(2)
    })

    it('should check coalition membership', () => {
      expect(inCoalition(5, 0)).toBe(true)   // 0b101
      expect(inCoalition(5, 1)).toBe(false)
      expect(inCoalition(5, 2)).toBe(true)
    })

    it('should add and remove from coalition', () => {
      expect(addToCoalition(4, 0)).toBe(5)    // 0b100 -> 0b101
      expect(removeFromCoalition(5, 0)).toBe(4) // 0b101 -> 0b100
    })
  })

  // --- Weighted Voting Game ---
  describe('Weighted Voting Game', () => {
    it('should create weighted voting game', () => {
      const game = weightedVotingGame([3, 2, 1], 4)
      expect(game.n).toBe(3)
      // {1,2} has weight 5 >= 4: wins
      expect(game.v(addToCoalition(addToCoalition(0, 0), 1))).toBe(1)
      // {0} alone has weight 3 < 4: loses
      expect(game.v(1)).toBe(0)
    })
  })

  // --- Marginal Contribution ---
  describe('Marginal Contribution', () => {
    it('should compute marginal contribution', () => {
      const game = weightedVotingGame([3, 2, 1], 4)
      // Player 1 (weight 2) joining {0} (weight 3): 3+2=5 >= 4, was 3 < 4
      expect(marginalContribution(game, 1, 1)).toBe(1)
      // Player 1 joining empty: 2 < 4
      expect(marginalContribution(game, 1, 0)).toBe(0)
    })
  })

  // --- Shapley Value ---
  describe('Shapley Value', () => {
    it('should compute Shapley values for glove game', () => {
      // 2 left gloves, 1 right glove
      const gloveGame = createCoalitionalGame(3, (S: number) => {
        const left = (inCoalition(S, 0) ? 1 : 0) + (inCoalition(S, 1) ? 1 : 0)
        const right = inCoalition(S, 2) ? 1 : 0
        return Math.min(left, right)
      })
      const sv = shapleyValues(gloveGame)
      // Sum should equal v(N) = 1
      expect(Math.abs(sv.reduce((s, x) => s + x, 0) - 1)).toBeLessThan(1e-10)
      // Right glove player (index 2) should have highest value
      expect(sv[2]).toBeGreaterThan(sv[0])
      expect(sv[2]).toBeGreaterThan(sv[1])
    })

    it('should give equal Shapley values for symmetric players', () => {
      const symGame = createCoalitionalGame(3, (S: number) => {
        if (S === 0) return 0
        return coalitionSize(S)
      })
      const sv = shapleyValues(symGame)
      expect(Math.abs(sv[0] - sv[1])).toBeLessThan(1e-10)
      expect(Math.abs(sv[1] - sv[2])).toBeLessThan(1e-10)
    })

    it('should give zero Shapley value for dummy player', () => {
      const dummyGame = createCoalitionalGame(3, (S: number) => {
        const count = (inCoalition(S, 0) ? 1 : 0) + (inCoalition(S, 1) ? 1 : 0)
        return count * 10
      })
      const sv = shapleyValues(dummyGame)
      expect(Math.abs(sv[2])).toBeLessThan(1e-10)
    })
  })

  // --- Core ---
  describe('Core', () => {
    it('should identify core allocations', () => {
      const game = createCoalitionalGame(3, (S: number) => {
        if (S === 0) return 0
        return coalitionSize(S)
      })
      expect(isInCore(game, [1, 1, 1])).toBe(true)
    })

    it('should reject non-core allocations', () => {
      const game = createCoalitionalGame(3, (S: number) => {
        if (S === 0) return 0
        return coalitionSize(S)
      })
      // This doesn't satisfy efficiency (sum must equal v(N) = 3)
      expect(isInCore(game, [2, 0, 0])).toBe(false)
    })
  })

  // --- Nucleolus ---
  describe('Nucleolus', () => {
    it('should compute nucleolus for 2-player game', () => {
      const game = createCoalitionalGame(2, (S: number) => {
        if (S === 0) return 0
        if (S === 1) return 2
        if (S === 2) return 4
        return 10
      })
      const nuc = nucleolus2Player(game)
      expect(Math.abs(nuc[0] - 4)).toBeLessThan(1e-10)
      expect(Math.abs(nuc[1] - 6)).toBeLessThan(1e-10)
    })
  })

  // --- Voting Power Indices ---
  describe('Voting Power Indices', () => {
    it('should compute Banzhaf power for equal weights', () => {
      const wvg = weightedVotingGame([1, 1, 1], 2)
      const bp = banzhafPowerIndices(wvg)
      expect(Math.abs(bp[0] - 1 / 3)).toBeLessThan(1e-10)
      expect(Math.abs(bp[1] - 1 / 3)).toBeLessThan(1e-10)
      expect(Math.abs(bp[2] - 1 / 3)).toBeLessThan(1e-10)
    })

    it('should give all power to dictator in Banzhaf', () => {
      const wvg = weightedVotingGame([3, 1, 1], 3)
      const bp = banzhafPowerIndices(wvg)
      expect(Math.abs(bp[0] - 1)).toBeLessThan(1e-10)
      expect(Math.abs(bp[1])).toBeLessThan(1e-10)
      expect(Math.abs(bp[2])).toBeLessThan(1e-10)
    })

    it('should compute Shapley-Shubik for equal weights', () => {
      const wvg = weightedVotingGame([1, 1, 1], 2)
      const ssi = shapleyShubikIndices(wvg)
      expect(Math.abs(ssi[0] - 1 / 3)).toBeLessThan(1e-10)
      expect(Math.abs(ssi[1] - 1 / 3)).toBeLessThan(1e-10)
      expect(Math.abs(ssi[2] - 1 / 3)).toBeLessThan(1e-10)
    })

    it('should give all power to dictator in Shapley-Shubik', () => {
      const wvg = weightedVotingGame([3, 1, 1], 3)
      const ssi = shapleyShubikIndices(wvg)
      expect(Math.abs(ssi[0] - 1)).toBeLessThan(1e-10)
      expect(Math.abs(ssi[1])).toBeLessThan(1e-10)
      expect(Math.abs(ssi[2])).toBeLessThan(1e-10)
    })
  })

  it('should pass all cooperative game theorem tests', () => {
    const results = runCooperativeGamesTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
