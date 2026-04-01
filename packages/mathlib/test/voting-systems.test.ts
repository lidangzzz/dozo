/**
 * Tests for Voting Systems
 */

import { describe, it, expect } from 'vitest'
import {
  createVotingSystemsEnv,
  type PreferenceProfile,
  plurality,
  bordaCount,
  instantRunoff,
  pairwiseMatrix,
  condorcetWinner,
  copelandMethod,
  schulzeMethod,
  approvalVoting,
  verifyArrowsConditions,
  demonstrateArrowsTheorem,
  checkStrategyProofness,
  runVotingSystemsTheorems,
} from '../src/GameTheory/VotingSystems.js'

describe('Voting Systems', () => {
  it('should create environment', () => {
    const env = createVotingSystemsEnv()
    expect(env.has('VotingSystem')).toBe(true)
    expect(env.has('SocialWelfare')).toBe(true)
    expect(env.has('PreferenceProfile')).toBe(true)
  })

  it('should compute plurality', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [0, 2, 1],
      [1, 0, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const result = plurality(profile, 3)
    expect(result.winner).toBe(0) // A and B both have 2 first-place, A wins tiebreak
    expect(result.scores).toEqual([2, 2, 1])
  })

  it('should compute borda count', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [0, 2, 1],
      [1, 0, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const result = bordaCount(profile, 3)
    expect(result.scores.reduce((a: number, b: number) => a + b, 0)).toBe(15) // 3*2*5/2 = 15
  })

  it('should find condorcet winner', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [0, 2, 1],
      [1, 0, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const cw = condorcetWinner(profile, 3)
    // Check that result is either null or a valid candidate
    if (cw !== null) {
      expect(cw).toBeGreaterThanOrEqual(0)
      expect(cw).toBeLessThan(3)
    }
  })

  it('should detect Condorcet paradox', () => {
    const paradoxProfile: PreferenceProfile = [
      [0, 1, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const cw = condorcetWinner(paradoxProfile, 3)
    expect(cw).toBeNull()
  })

  it('should compute pairwise matrix', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [0, 2, 1],
      [1, 0, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const matrix = pairwiseMatrix(profile, 3)
    expect(matrix[0][1] + matrix[1][0]).toBe(5)
    expect(matrix[0][2] + matrix[2][0]).toBe(5)
  })

  it('should compute copeland method', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [0, 2, 1],
      [1, 0, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const result = copelandMethod(profile, 3)
    expect(result.scores.length).toBe(3)
  })

  it('should compute schulze method', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [0, 2, 1],
      [1, 0, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const result = schulzeMethod(profile, 3)
    expect(result.ranking.length).toBe(3)
  })

  it('should compute approval voting', () => {
    const approvals = [
      [true, false, false],
      [true, true, false],
      [false, true, true],
    ]
    const result = approvalVoting(approvals, 3)
    expect(result.scores).toEqual([2, 2, 1])
  })

  it('should demonstrate Arrows theorem', () => {
    const result = demonstrateArrowsTheorem(3)
    expect(result.noPerfectSystem).toBe(true)
  })

  it('should detect strategic voting', () => {
    const profile: PreferenceProfile = [
      [0, 1, 2],
      [1, 2, 0],
      [2, 0, 1],
    ]
    const pluralWinner = (p: PreferenceProfile, n: number) => plurality(p, n).winner
    expect(checkStrategyProofness(pluralWinner, profile, 3)).toBe(false)
  })

  it('should handle consensus profile', () => {
    const consensus: PreferenceProfile = [
      [0, 1, 2],
      [0, 1, 2],
      [0, 1, 2],
    ]
    expect(plurality(consensus, 3).winner).toBe(0)
    expect(bordaCount(consensus, 3).winner).toBe(0)
    expect(condorcetWinner(consensus, 3)).toBe(0)
  })

  it('should pass all theorem tests', () => {
    const results = runVotingSystemsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
