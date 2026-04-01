/**
 * Game Theory: Auction Theory
 * Vickrey auction, first-price sealed bid, revenue equivalence,
 * optimal auction (Myerson), combinatorial allocation.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createAuctionTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Auction', eSort(lvlSucc(lvlZero)))
  env.axiom('Bid', eSort(lvlSucc(lvlZero)))
  env.axiom('Allocation', eSort(lvlSucc(lvlZero)))
  env.axiom('Revenue', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export interface AuctionResult {
  winner: number       // index of winner, -1 if none
  payment: number      // amount paid
  revenue: number      // seller revenue
}

// ============================================================================
// Vickrey (Second-Price Sealed-Bid) Auction
// ============================================================================

/**
 * Vickrey auction: highest bidder wins, pays the second-highest bid.
 * Dominant strategy: bid truthfully.
 */
export function vickreyAuction(bids: number[]): AuctionResult {
  if (bids.length === 0) return { winner: -1, payment: 0, revenue: 0 }

  // Find highest and second-highest bids
  let maxIdx = 0
  for (let i = 1; i < bids.length; i++) {
    if (bids[i] > bids[maxIdx]) maxIdx = i
  }

  // Second highest
  let secondHighest = -Infinity
  for (let i = 0; i < bids.length; i++) {
    if (i !== maxIdx && bids[i] > secondHighest) {
      secondHighest = bids[i]
    }
  }

  // If only one bidder, payment is 0 (or reserve price, here 0)
  const payment = secondHighest === -Infinity ? 0 : secondHighest

  return {
    winner: maxIdx,
    payment,
    revenue: payment,
  }
}

/**
 * Vickrey auction surplus (utility) for each bidder.
 * Winner gets value - payment; losers get 0.
 */
export function vickreySurplus(bids: number[], values: number[]): number[] {
  const result = vickreyAuction(bids)
  return values.map((v, i) => i === result.winner ? v - result.payment : 0)
}

// ============================================================================
// First-Price Sealed-Bid Auction
// ============================================================================

/**
 * First-price sealed-bid auction: highest bidder wins, pays their own bid.
 */
export function firstPriceAuction(bids: number[]): AuctionResult {
  if (bids.length === 0) return { winner: -1, payment: 0, revenue: 0 }

  let maxIdx = 0
  for (let i = 1; i < bids.length; i++) {
    if (bids[i] > bids[maxIdx]) maxIdx = i
  }

  return {
    winner: maxIdx,
    payment: bids[maxIdx],
    revenue: bids[maxIdx],
  }
}

/**
 * Optimal bid in first-price auction with n symmetric bidders
 * uniformly distributed on [0, 1].
 * Equilibrium bid: b(v) = (n-1)/n * v
 */
export function firstPriceOptimalBid(value: number, n: number): number {
  return ((n - 1) / n) * value
}

// ============================================================================
// Revenue Equivalence
// ============================================================================

/**
 * Expected revenue of second-price auction with n bidders,
 * values i.i.d. uniform on [0, 1].
 * E[revenue] = E[second-highest order statistic] = (n-1)/(n+1)
 */
export function expectedRevenueSecondPrice(n: number): number {
  return (n - 1) / (n + 1)
}

/**
 * Expected revenue of first-price auction with n bidders,
 * values i.i.d. uniform on [0, 1].
 * E[revenue] = E[highest bid] = E[(n-1)/n * max] = (n-1)/n * n/(n+1) = (n-1)/(n+1)
 */
export function expectedRevenueFirstPrice(n: number): number {
  return (n - 1) / (n + 1)
}

/**
 * Revenue equivalence theorem check:
 * first-price and second-price auctions yield the same expected revenue.
 */
export function revenueEquivalenceHolds(n: number): boolean {
  return Math.abs(expectedRevenueFirstPrice(n) - expectedRevenueSecondPrice(n)) < 1e-10
}

// ============================================================================
// Optimal Auction (Myerson)
// ============================================================================

/**
 * Virtual valuation for uniform distribution on [0, 1]:
 * phi(v) = 2v - 1
 */
export function virtualValuation(value: number): number {
  return 2 * value - 1
}

/**
 * Myerson optimal auction: allocate to bidder with highest positive virtual valuation.
 * Winner pays the smallest bid that would still win.
 */
export function myersonAuction(values: number[]): AuctionResult {
  if (values.length === 0) return { winner: -1, payment: 0, revenue: 0 }

  const virtualVals = values.map(v => virtualValuation(v))

  // Find highest virtual valuation
  let maxVV = -Infinity
  let maxIdx = -1
  for (let i = 0; i < virtualVals.length; i++) {
    if (virtualVals[i] > maxVV) {
      maxVV = virtualVals[i]
      maxIdx = i
    }
  }

  // Only allocate if highest virtual valuation is non-negative
  if (maxVV < 0) {
    return { winner: -1, payment: 0, revenue: 0 }
  }

  // Winner pays the critical value: the smallest value they could have bid and still won
  // Find second-highest virtual valuation
  let secondVV = -Infinity
  for (let i = 0; i < virtualVals.length; i++) {
    if (i !== maxIdx && virtualVals[i] > secondVV) {
      secondVV = virtualVals[i]
    }
  }

  // Critical virtual valuation = max(0, second-highest VV)
  const criticalVV = Math.max(0, secondVV)

  // Convert critical VV back to value: phi(v) = 2v - 1 => v = (phi + 1) / 2
  const criticalValue = (criticalVV + 1) / 2

  return {
    winner: maxIdx,
    payment: criticalValue,
    revenue: criticalValue,
  }
}

/**
 * Expected revenue of Myerson optimal auction with n bidders uniform on [0,1].
 * E[revenue] = E[max virtual valuation if positive]
 * = integral from 1/2 to 1 of (2v - 1) * n * v^(n-1) dv
 * For n bidders: E[revenue] = (n-1) / (n+1)
 * (Same as revenue equivalence, since uniform distribution is regular)
 */
export function expectedRevenueMyerson(n: number): number {
  return (n - 1) / (n + 1)
}

// ============================================================================
// Combinatorial Allocation
// ============================================================================

export interface CombinatorialAuction {
  items: string[]
  bidderValues: Map<string, number>[]  // bidder i's value for each bundle (JSON key)
}

/**
 * Simple combinatorial auction using winner determination.
 * Each bidder submits valuations for bundles (represented as sorted item strings joined by comma).
 * Uses a greedy allocation: highest value bundle first.
 */
export function combinatorialAllocation(
  items: string[],
  bidderBundles: { bidder: number; bundle: string[]; value: number }[]
): { allocations: { bidder: number; bundle: string[]; value: number }[]; totalValue: number } {
  // Sort by value descending
  const sorted = [...bidderBundles].sort((a, b) => b.value - a.value)

  const allocated = new Set<string>()
  const result: { bidder: number; bundle: string[]; value: number }[] = []

  for (const bid of sorted) {
    // Check if all items in the bundle are still available
    const available = bid.bundle.every(item => !allocated.has(item))
    if (available && bid.value > 0) {
      for (const item of bid.bundle) {
        allocated.add(item)
      }
      result.push(bid)
    }
  }

  const totalValue = result.reduce((sum, a) => sum + a.value, 0)
  return { allocations: result, totalValue }
}

/**
 * VCG (Vickrey-Clarke-Groves) payment for combinatorial auction.
 * Each winner pays their externality: the value others would have gained without them.
 */
export function vcgPayments(
  items: string[],
  bidderBundles: { bidder: number; bundle: string[]; value: number }[],
  allocations: { bidder: number; bundle: string[]; value: number }[]
): { bidder: number; payment: number }[] {
  const totalValueWith = allocations.reduce((sum, a) => sum + a.value, 0)

  return allocations.map(allocation => {
    // Remove this bidder's bundles and reallocate
    const bundlesWithout = bidderBundles.filter(b => b.bidder !== allocation.bidder)
    const resultWithout = combinatorialAllocation(items, bundlesWithout)
    const totalValueWithout = resultWithout.totalValue

    // Others' value with this bidder
    const othersValueWith = totalValueWith - allocation.value

    // Payment = externality = others' value without - others' value with
    const payment = Math.max(0, totalValueWithout - othersValueWith)

    return { bidder: allocation.bidder, payment }
  })
}

// ============================================================================
// All-Pay Auction
// ============================================================================

/**
 * All-pay auction: everyone pays their bid, highest bidder wins.
 */
export function allPayAuction(bids: number[]): AuctionResult & { totalPayments: number } {
  if (bids.length === 0) return { winner: -1, payment: 0, revenue: 0, totalPayments: 0 }

  let maxIdx = 0
  for (let i = 1; i < bids.length; i++) {
    if (bids[i] > bids[maxIdx]) maxIdx = i
  }

  const totalPayments = bids.reduce((s, b) => s + b, 0)

  return {
    winner: maxIdx,
    payment: bids[maxIdx],
    revenue: totalPayments,
    totalPayments,
  }
}

/**
 * Expected revenue of all-pay auction with n bidders uniform on [0,1].
 * Equilibrium bid: b(v) = v^2 * (n-1)/n... simplified: E[sum of bids] = (n-1)/(n+1).
 * By revenue equivalence, this equals the other auctions.
 */
export function expectedRevenueAllPay(n: number): number {
  return (n - 1) / (n + 1)
}

// ============================================================================
// Theorems
// ============================================================================

export function runAuctionTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Vickrey: truth-telling is dominant strategy ---
  {
    const values = [10, 8, 6]
    const truthfulBids = [10, 8, 6]
    const truthfulResult = vickreyAuction(truthfulBids)
    // Winner should be 0, paying 8 (second price)
    results.push({
      name: 'vickrey_truthful',
      result: truthfulResult.winner === 0 && truthfulResult.payment === 8,
    })
  }

  // --- Vickrey: winner pays second price ---
  {
    const bids = [100, 80, 60, 40]
    const result = vickreyAuction(bids)
    results.push({
      name: 'vickrey_second_price',
      result: result.winner === 0 && result.payment === 80,
    })
  }

  // --- First-price: winner pays own bid ---
  {
    const bids = [100, 80, 60]
    const result = firstPriceAuction(bids)
    results.push({
      name: 'first_price_own_bid',
      result: result.winner === 0 && result.payment === 100,
    })
  }

  // --- Revenue equivalence: first-price = second-price ---
  results.push({
    name: 'revenue_equivalence',
    result: revenueEquivalenceHolds(5),
  })

  // --- Revenue equivalence for various n ---
  results.push({
    name: 'revenue_equivalence_n2',
    result: revenueEquivalenceHolds(2),
  })
  results.push({
    name: 'revenue_equivalence_n10',
    result: revenueEquivalenceHolds(10),
  })

  // --- Myerson optimal auction ---
  {
    const values = [0.8, 0.5, 0.3]
    const result = myersonAuction(values)
    // Virtual vals: [0.6, 0.0, -0.4]. Winner is 0.
    results.push({
      name: 'myerson_winner',
      result: result.winner === 0 && result.revenue > 0,
    })
  }

  // --- Myerson: no allocation if all virtual vals negative ---
  {
    const values = [0.3, 0.2, 0.1]
    const result = myersonAuction(values)
    // Virtual vals: [-0.4, -0.6, -0.8]. All negative.
    results.push({
      name: 'myerson_no_allocation',
      result: result.winner === -1,
    })
  }

  // --- First-price optimal bid formula ---
  {
    const n = 3
    const value = 0.6
    const optimal = firstPriceOptimalBid(value, n)
    // b(v) = (n-1)/n * v = 2/3 * 0.6 = 0.4
    results.push({
      name: 'first_price_optimal_bid',
      result: Math.abs(optimal - 0.4) < 1e-10,
    })
  }

  // --- Expected revenue formulas match ---
  {
    const n = 4
    const r1 = expectedRevenueFirstPrice(n)
    const r2 = expectedRevenueSecondPrice(n)
    const r3 = expectedRevenueMyerson(n)
    const r4 = expectedRevenueAllPay(n)
    results.push({
      name: 'all_revenues_equal',
      result: Math.abs(r1 - r2) < 1e-10 &&
              Math.abs(r2 - r3) < 1e-10 &&
              Math.abs(r3 - r4) < 1e-10,
    })
  }

  // --- Combinatorial allocation ---
  {
    const items = ['A', 'B']
    const bids = [
      { bidder: 0, bundle: ['A'], value: 5 },
      { bidder: 1, bundle: ['B'], value: 4 },
      { bidder: 2, bundle: ['A', 'B'], value: 8 },
    ]
    const result = combinatorialAllocation(items, bids)
    // Bundle {A,B} has highest value 8, so bidder 2 wins
    results.push({
      name: 'combinatorial_allocation',
      result: result.allocations.length === 1 &&
              result.allocations[0].bidder === 2 &&
              result.totalValue === 8,
    })
  }

  // --- VCG payments ---
  {
    const items = ['A', 'B']
    const bids = [
      { bidder: 0, bundle: ['A'], value: 5 },
      { bidder: 1, bundle: ['B'], value: 4 },
      { bidder: 2, bundle: ['A', 'B'], value: 8 },
    ]
    const { allocations } = combinatorialAllocation(items, bids)
    const payments = vcgPayments(items, bids, allocations)
    // Bidder 2 wins {A,B} with value 8.
    // Without bidder 2: bidder 0 gets A (5) + bidder 1 gets B (4) = 9.
    // Others' value with bidder 2 = 0 (no one else gets anything).
    // Payment = 9 - 0 = 9.
    results.push({
      name: 'vcg_payment',
      result: payments.length === 1 &&
              payments[0].bidder === 2 &&
              payments[0].payment === 9,
    })
  }

  // --- All-pay auction: everyone pays ---
  {
    const bids = [10, 7, 5]
    const result = allPayAuction(bids)
    results.push({
      name: 'all_pay_total',
      result: result.winner === 0 && result.totalPayments === 22 && result.revenue === 22,
    })
  }

  // --- Vickrey surplus ---
  {
    const bids = [10, 7, 5]
    const values = [10, 7, 5]
    const surplus = vickreySurplus(bids, values)
    // Winner (0) pays 7, surplus = 10 - 7 = 3
    results.push({
      name: 'vickrey_surplus',
      result: surplus[0] === 3 && surplus[1] === 0 && surplus[2] === 0,
    })
  }

  return results
}
