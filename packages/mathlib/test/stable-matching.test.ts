/**
 * Tests for Stable Matching
 */

import { describe, it, expect } from 'vitest'
import {
  createStableMatchingEnv,
  type Matching,
  galeShapley,
  checkStability,
  findBlockingPairs,
  isPerfectMatching,
  isValidMatching,
  isProposerOptimal,
  isReceiverOptimal,
  collegeAdmissions,
  countStableMatchings,
  runStableMatchingTheorems,
} from '../src/GameTheory/StableMatching.js'

describe('Stable Matching', () => {
  it('should create environment', () => {
    const env = createStableMatchingEnv()
    expect(env.has('StableMatching')).toBe(true)
    expect(env.has('GaleShapley')).toBe(true)
    expect(env.has('Matching')).toBe(true)
  })

  it('should run Gale-Shapley for 3x3', () => {
    const proposerPrefs = [[0, 1, 2], [1, 0, 2], [0, 1, 2]]
    const receiverPrefs = [[1, 0, 2], [0, 1, 2], [1, 0, 2]]
    const result = galeShapley(proposerPrefs, receiverPrefs)
    expect(result.isStable).toBe(true)
    expect(result.matching.size).toBe(3)
    expect(isValidMatching(result.matching, 3)).toBe(true)
    expect(isPerfectMatching(result.matching, 3)).toBe(true)
  })

  it('should detect unstable matchings', () => {
    const proposerPrefs = [[0, 1, 2], [1, 0, 2], [0, 1, 2]]
    const receiverPrefs = [[1, 0, 2], [0, 1, 2], [1, 0, 2]]
    const unstableMatching: Matching = new Map([[0, 2], [1, 1], [2, 0]])
    expect(checkStability(unstableMatching, proposerPrefs, receiverPrefs)).toBe(false)
  })

  it('should find blocking pairs', () => {
    const proposerPrefs = [[0, 1, 2], [1, 0, 2], [0, 1, 2]]
    const receiverPrefs = [[1, 0, 2], [0, 1, 2], [1, 0, 2]]
    const unstableMatching: Matching = new Map([[0, 2], [1, 1], [2, 0]])
    const bp = findBlockingPairs(unstableMatching, proposerPrefs, receiverPrefs)
    expect(bp.length).toBeGreaterThan(0)
  })

  it('should handle symmetric preferences', () => {
    const uniformP = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
    const uniformR = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]
    const result = galeShapley(uniformP, uniformR)
    expect(result.isStable).toBe(true)
  })

  it('should verify Gale-Shapley is optimal for proposers', () => {
    const prefs1 = [[0, 1, 2], [1, 0, 2], [2, 1, 0]]
    const prefs2 = [[1, 0, 2], [0, 1, 2], [0, 1, 2]]
    const gs = galeShapley(prefs1, prefs2)
    expect(isProposerOptimal(gs.matching, prefs1, prefs2)).toBe(true)
  })

  it('should handle college admissions', () => {
    const studentPrefs = [[0, 1], [0, 1], [1, 0]]
    const collegePrefs = [[0, 1, 2], [2, 1, 0]]
    const capacities = [2, 1]
    const result = collegeAdmissions(studentPrefs, collegePrefs, capacities)
    expect(result.studentAssignments.size).toBe(3)
    expect(result.isStable).toBe(true)
    expect((result.assignments.get(0)?.length ?? 0)).toBeLessThanOrEqual(2)
    expect((result.assignments.get(1)?.length ?? 0)).toBeLessThanOrEqual(1)
  })

  it('should count stable matchings', () => {
    const prefs1 = [[0, 1, 2], [1, 0, 2], [0, 1, 2]]
    const prefs2 = [[1, 0, 2], [0, 1, 2], [0, 1, 2]]
    const count = countStableMatchings(prefs1, prefs2)
    expect(count).toBeGreaterThanOrEqual(1)
  })

  it('should verify Gale-Shapley rounds bounded by n^2', () => {
    const prefs = [[0, 1, 2], [1, 0, 2], [0, 1, 2]]
    const result = galeShapley(prefs, [[0, 1, 2], [1, 0, 2], [0, 1, 2]])
    expect(result.rounds).toBeLessThanOrEqual(9) // 3 * 3 = 9
  })

  it('should pass all theorem tests', () => {
    const results = runStableMatchingTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
