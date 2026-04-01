/**
 * Tests for Auction Theory (Game Theory)
 */

import { describe, it, expect } from 'vitest'
import {
  createAuctionTheoryEnv,
  vickreyAuction,
  vickreySurplus,
  firstPriceAuction,
  firstPriceOptimalBid,
  expectedRevenueSecondPrice,
  expectedRevenueFirstPrice,
  revenueEquivalenceHolds,
  virtualValuation,
  myersonAuction,
  expectedRevenueMyerson,
  combinatorialAllocation,
  vcgPayments,
  allPayAuction,
  expectedRevenueAllPay,
  runAuctionTheoryTheorems
} from '../src/GameTheory/AuctionTheory'

describe('Auction Theory', () => {
  it('should create environment', () => {
    const env = createAuctionTheoryEnv()
    expect(env.has('Auction')).toBe(true)
    expect(env.has('Bid')).toBe(true)
    expect(env.has('Allocation')).toBe(true)
    expect(env.has('Revenue')).toBe(true)
  })

  // --- Vickrey Auction ---
  describe('Vickrey (Second-Price) Auction', () => {
    it('should select highest bidder as winner', () => {
      const result = vickreyAuction([10, 8, 6])
      expect(result.winner).toBe(0)
    })

    it('should charge second-highest price', () => {
      const result = vickreyAuction([10, 8, 6])
      expect(result.payment).toBe(8)
    })

    it('should handle single bidder', () => {
      const result = vickreyAuction([10])
      expect(result.winner).toBe(0)
      expect(result.payment).toBe(0)
    })

    it('should handle empty bids', () => {
      const result = vickreyAuction([])
      expect(result.winner).toBe(-1)
    })

    it('should compute surplus correctly', () => {
      const surplus = vickreySurplus([10, 8, 6], [10, 8, 6])
      expect(surplus[0]).toBe(2)  // 10 - 8
      expect(surplus[1]).toBe(0)
      expect(surplus[2]).toBe(0)
    })
  })

  // --- First-Price Auction ---
  describe('First-Price Auction', () => {
    it('should charge winner their own bid', () => {
      const result = firstPriceAuction([10, 8, 6])
      expect(result.winner).toBe(0)
      expect(result.payment).toBe(10)
    })

    it('should compute optimal bid', () => {
      // With 3 bidders uniform on [0,1]: b(v) = 2/3 * v
      expect(Math.abs(firstPriceOptimalBid(0.6, 3) - 0.4)).toBeLessThan(1e-10)
      expect(Math.abs(firstPriceOptimalBid(1.0, 2) - 0.5)).toBeLessThan(1e-10)
    })
  })

  // --- Revenue Equivalence ---
  describe('Revenue Equivalence', () => {
    it('should hold for various numbers of bidders', () => {
      expect(revenueEquivalenceHolds(2)).toBe(true)
      expect(revenueEquivalenceHolds(5)).toBe(true)
      expect(revenueEquivalenceHolds(10)).toBe(true)
    })

    it('should give equal expected revenue', () => {
      const n = 4
      const r1 = expectedRevenueFirstPrice(n)
      const r2 = expectedRevenueSecondPrice(n)
      expect(Math.abs(r1 - r2)).toBeLessThan(1e-10)
    })

    it('should give correct expected revenue values', () => {
      // E[revenue] = (n-1)/(n+1)
      // For n=2: 1/3
      expect(Math.abs(expectedRevenueSecondPrice(2) - 1 / 3)).toBeLessThan(1e-10)
      // For n=3: 2/4 = 0.5
      expect(Math.abs(expectedRevenueSecondPrice(3) - 0.5)).toBeLessThan(1e-10)
    })
  })

  // --- Myerson Optimal Auction ---
  describe('Myerson Optimal Auction', () => {
    it('should compute virtual valuations', () => {
      // phi(v) = 2v - 1
      expect(virtualValuation(0.5)).toBe(0)
      expect(virtualValuation(0.8)).toBeCloseTo(0.6)
      expect(virtualValuation(0.2)).toBeCloseTo(-0.6)
    })

    it('should allocate to highest positive virtual valuation', () => {
      const result = myersonAuction([0.8, 0.5, 0.3])
      expect(result.winner).toBe(0)
      expect(result.revenue).toBeGreaterThan(0)
    })

    it('should not allocate when all virtual valuations are negative', () => {
      const result = myersonAuction([0.3, 0.2, 0.1])
      expect(result.winner).toBe(-1)
      expect(result.revenue).toBe(0)
    })
  })

  // --- Combinatorial Allocation ---
  describe('Combinatorial Allocation', () => {
    it('should allocate highest-value feasible bundles', () => {
      const items = ['A', 'B']
      const bids = [
        { bidder: 0, bundle: ['A'], value: 5 },
        { bidder: 1, bundle: ['B'], value: 4 },
        { bidder: 2, bundle: ['A', 'B'], value: 8 },
      ]
      const result = combinatorialAllocation(items, bids)
      expect(result.allocations.length).toBe(1)
      expect(result.allocations[0].bidder).toBe(2)
      expect(result.totalValue).toBe(8)
    })

    it('should allocate separate bundles when combined is not best', () => {
      const items = ['A', 'B']
      const bids = [
        { bidder: 0, bundle: ['A'], value: 10 },
        { bidder: 1, bundle: ['B'], value: 9 },
        { bidder: 2, bundle: ['A', 'B'], value: 8 },
      ]
      const result = combinatorialAllocation(items, bids)
      expect(result.totalValue).toBe(19) // 10 + 9
    })
  })

  // --- VCG Payments ---
  describe('VCG Payments', () => {
    it('should compute correct VCG payments', () => {
      const items = ['A', 'B']
      const bids = [
        { bidder: 0, bundle: ['A'], value: 5 },
        { bidder: 1, bundle: ['B'], value: 4 },
        { bidder: 2, bundle: ['A', 'B'], value: 8 },
      ]
      const { allocations } = combinatorialAllocation(items, bids)
      const payments = vcgPayments(items, bids, allocations)
      // Bidder 2 wins. Without bidder 2: others get 5+4=9. Payment = 9 - 0 = 9.
      expect(payments[0].bidder).toBe(2)
      expect(payments[0].payment).toBe(9)
    })
  })

  // --- All-Pay Auction ---
  describe('All-Pay Auction', () => {
    it('should charge everyone', () => {
      const result = allPayAuction([10, 7, 5])
      expect(result.winner).toBe(0)
      expect(result.totalPayments).toBe(22)
      expect(result.revenue).toBe(22)
    })
  })

  it('should pass all auction theory theorem tests', () => {
    const results = runAuctionTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
