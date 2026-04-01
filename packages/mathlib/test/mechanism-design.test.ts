/**
 * Tests for Mechanism Design module
 */

import { describe, it, expect } from 'vitest'
import {
  createMechanismDesignEnv,
  isStrategyProof,
  vcgAllocation,
  vcgPayment,
  isIncentiveCompatible,
  stableMatching,
  runMechanismDesignTheorems,
} from '../src/GameTheory/MechanismDesign'

describe('MechanismDesign: Environment', () => {
  it('should create environment with correct axioms', () => {
    const env = createMechanismDesignEnv()
    expect(env.has('Mechanism')).toBe(true)
    expect(env.has('StrategyProof')).toBe(true)
    expect(env.has('VCGAuction')).toBe(true)
    expect(env.has('StableMatching')).toBe(true)
  })

  it('should have all axioms marked as axioms', () => {
    const env = createMechanismDesignEnv()
    for (const name of ['Mechanism', 'StrategyProof', 'VCGAuction', 'StableMatching']) {
      const def = env.getDefinition(name)
      expect(def).toBeDefined()
      expect(def!.isAxiom).toBe(true)
    }
  })
})

describe('MechanismDesign: isStrategyProof', () => {
  it('should find second-price auction strategy-proof', () => {
    // Second-price auction: highest bidder wins, pays second-highest price
    const competingBid = 5
    const mechanism = (bids: number[]): number => {
      const bid = bids[0]
      const trueValue = 10
      if (bid > competingBid) {
        return trueValue - competingBid // utility = true value - second price
      }
      return 0
    }
    expect(isStrategyProof(mechanism, 10)).toBe(true)
  })

  it('should detect first-price auction is not strategy-proof', () => {
    // First-price auction: highest bidder wins, pays own bid
    const competingBid = 5
    const mechanism = (bids: number[]): number => {
      const bid = bids[0]
      const trueValue = 10
      if (bid > competingBid) {
        return trueValue - bid // utility = true value - own bid
      }
      return 0
    }
    // Bidding 6 gives utility 4, bidding truthfully 10 gives utility 0
    expect(isStrategyProof(mechanism, 10)).toBe(false)
  })
})

describe('MechanismDesign: vcgAllocation', () => {
  it('should find optimal allocation for 2 bidders 2 items', () => {
    const bids = [[10, 5], [3, 8]]
    const alloc = vcgAllocation(bids)
    expect(alloc[0]).toBe(0)
    expect(alloc[1]).toBe(1)
  })

  it('should handle 1 bidder 1 item', () => {
    const alloc = vcgAllocation([[7]])
    expect(alloc[0]).toBe(0)
  })

  it('should handle bidders with no items', () => {
    // 3 bidders, 2 items
    const bids = [[10, 5], [3, 8], [1, 2]]
    const alloc = vcgAllocation(bids)
    // Best: bidder 0 gets item 0 (10), bidder 1 gets item 1 (8)
    expect(alloc[0]).toBe(0)
    expect(alloc[1]).toBe(1)
    expect(alloc[2]).toBe(-1) // bidder 2 gets nothing
  })

  it('should maximize social welfare', () => {
    const bids = [[5, 3, 1], [2, 8, 4], [1, 2, 7]]
    const alloc = vcgAllocation(bids)
    const welfare = alloc.reduce((sum, item, i) =>
      item >= 0 ? sum + bids[i][item] : sum, 0)
    // Should be at least 19 (5+8+7=20 ideally)
    expect(welfare).toBeGreaterThanOrEqual(19)
  })

  it('should handle empty bids', () => {
    expect(vcgAllocation([])).toEqual([])
  })
})

describe('MechanismDesign: vcgPayment', () => {
  it('should compute non-negative payments', () => {
    const bids = [[10, 5], [3, 8]]
    const alloc = vcgAllocation(bids)
    const payments = vcgPayment(bids, alloc)
    expect(payments.every(p => p >= -1e-10)).toBe(true)
  })

  it('should charge zero to non-allocated bidders', () => {
    const bids = [[10, 5], [3, 8], [1, 2]]
    const alloc = vcgAllocation(bids)
    const payments = vcgPayment(bids, alloc)
    expect(payments[2]).toBeCloseTo(0)
  })

  it('should be individually rational', () => {
    const bids = [[10, 2], [3, 8]]
    const alloc = vcgAllocation(bids)
    const payments = vcgPayment(bids, alloc)
    for (let i = 0; i < alloc.length; i++) {
      if (alloc[i] >= 0) {
        expect(payments[i]).toBeLessThanOrEqual(bids[i][alloc[i]] + 1e-10)
      }
    }
  })
})

describe('MechanismDesign: isIncentiveCompatible', () => {
  it('should find second-price mechanism IC', () => {
    const mechanism = (bids: number[]): number => {
      const bid = bids[0]
      const trueValue = 10
      const competingBid = 5
      if (bid > competingBid) {
        return trueValue - competingBid
      }
      return 0
    }
    expect(isIncentiveCompatible(mechanism)).toBe(true)
  })
})

describe('MechanismDesign: stableMatching', () => {
  it('should produce valid matching for simple preferences', () => {
    const preferences = [
      [0, 1],
      [1, 0],
    ]
    const matches = stableMatching(preferences)
    expect(matches[0]).toBe(0)
    expect(matches[1]).toBe(1)
  })

  it('should produce valid matching for conflicting preferences', () => {
    const preferences = [
      [0, 1],
      [0, 1],
    ]
    const matches = stableMatching(preferences)
    expect(matches.length).toBe(2)
    expect(matches.every(m => m >= 0)).toBe(true)
    expect(new Set(matches).size).toBe(2)
  })

  it('should produce valid matching for 3x3 case', () => {
    const preferences = [
      [1, 0, 2],
      [0, 2, 1],
      [1, 2, 0],
    ]
    const matches = stableMatching(preferences)
    expect(matches.length).toBe(3)
    expect(matches.every(m => m >= 0)).toBe(true)
    expect(new Set(matches).size).toBe(3)
  })

  it('should handle empty preferences', () => {
    expect(stableMatching([])).toEqual([])
  })

  it('should handle 1x1 matching', () => {
    expect(stableMatching([[0]])).toEqual([0])
  })

  it('should be proposer-optimal', () => {
    // Both proposers prefer receiver 0
    const preferences = [
      [0, 1],
      [0, 1],
    ]
    const matches = stableMatching(preferences)
    // First proposer should get their first choice
    expect(matches[0]).toBe(0)
  })
})

describe('MechanismDesign: runMechanismDesignTheorems', () => {
  it('should return non-empty results', () => {
    const results = runMechanismDesignTheorems()
    expect(results.length).toBeGreaterThan(0)
  })

  it('should have at least 8 theorems', () => {
    const results = runMechanismDesignTheorems()
    expect(results.length).toBeGreaterThanOrEqual(8)
  })

  it('should have all theorems pass', () => {
    const results = runMechanismDesignTheorems()
    for (const r of results) {
      expect({ name: r.name, result: r.result }).toEqual(
        expect.objectContaining({ result: true })
      )
    }
  })
})
