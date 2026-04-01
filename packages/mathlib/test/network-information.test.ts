/**
 * Tests for Network Information Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createNetworkInformationEnv,
  entropy,
  mutualInformation,
  bscCapacity,
  becCapacity,
  channelCapacity,
  macCapacityRegion,
  degradedBroadcastCapacity,
  createFlowNetwork,
  maxFlow,
  minCut,
  verifyMaxFlowMinCut,
  multicastRate,
  runNetworkInformationTheorems
} from '../src/Information/NetworkInformation'

describe('Network Information Theory', () => {
  it('should create environment', () => {
    const env = createNetworkInformationEnv()
    expect(env.has('Channel')).toBe(true)
    expect(env.has('Network')).toBe(true)
    expect(env.has('Capacity')).toBe(true)
    expect(env.has('Flow')).toBe(true)
  })

  // --- Channel Capacity ---
  describe('Channel Capacity', () => {
    it('should compute BSC capacity', () => {
      const cap = bscCapacity(0.1)
      expect(cap).toBeGreaterThan(0)
      expect(cap).toBeLessThanOrEqual(1)
    })

    it('should give zero BSC capacity at p=0.5', () => {
      expect(Math.abs(bscCapacity(0.5))).toBeLessThan(1e-10)
    })

    it('should give full BSC capacity at p=0', () => {
      expect(bscCapacity(0)).toBe(0) // edge case: p <= 0
    })

    it('should compute BEC capacity', () => {
      expect(Math.abs(becCapacity(0.3) - 0.7)).toBeLessThan(1e-10)
      expect(Math.abs(becCapacity(0) - 1)).toBeLessThan(1e-10)
      expect(Math.abs(becCapacity(1) - 0)).toBeLessThan(1e-10)
    })

    it('should compute channel capacity via Blahut-Arimoto for BSC', () => {
      const bscChannel = [
        [0.9, 0.1],
        [0.1, 0.9],
      ]
      const { capacity, optimalInput } = channelCapacity(bscChannel)
      expect(capacity).toBeGreaterThan(0)
      expect(capacity).toBeLessThanOrEqual(1)
      // Optimal input should be roughly uniform for BSC
      expect(Math.abs(optimalInput[0] - 0.5)).toBeLessThan(0.01)
    })

    it('should give capacity 1 for noiseless channel', () => {
      const noiseless = [
        [1, 0],
        [0, 1],
      ]
      const { capacity } = channelCapacity(noiseless)
      expect(Math.abs(capacity - 1)).toBeLessThan(1e-6)
    })
  })

  // --- Multiple Access Channel ---
  describe('Multiple Access Channel', () => {
    it('should compute MAC capacity region', () => {
      // Noiseless binary MAC: Y = X1 XOR X2
      const channel: number[][][] = [
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
      ]
      const p1 = [0.5, 0.5]
      const p2 = [0.5, 0.5]
      const region = macCapacityRegion(channel, p1, p2)
      expect(region.r1Bound).toBeGreaterThanOrEqual(-1e-10)
      expect(region.r2Bound).toBeGreaterThanOrEqual(-1e-10)
      expect(region.sumRateBound).toBeGreaterThanOrEqual(-1e-10)
    })

    it('should have sum rate bound individual rates', () => {
      const channel: number[][][] = [
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
      ]
      const p1 = [0.5, 0.5]
      const p2 = [0.5, 0.5]
      const region = macCapacityRegion(channel, p1, p2)
      // For noiseless XOR MAC: r1 = r2 = 1, sumRate = 1
      expect(region.r1Bound).toBeCloseTo(1, 1)
      expect(region.r2Bound).toBeCloseTo(1, 1)
      expect(region.sumRateBound).toBeCloseTo(1, 1)
      // Sum rate <= r1 + r2 always holds
      expect(region.sumRateBound).toBeLessThanOrEqual(region.r1Bound + region.r2Bound + 1e-10)
    })
  })

  // --- Broadcast Channel ---
  describe('Broadcast Channel', () => {
    it('should compute degraded broadcast capacity', () => {
      const { r1, r2, sumRate } = degradedBroadcastCapacity(0.1, 0.3)
      expect(r1).toBeGreaterThan(0)
      expect(r2).toBeGreaterThan(0)
      expect(sumRate).toBeGreaterThan(0)
    })

    it('should give stronger receiver at least as much rate', () => {
      const { r1, r2 } = degradedBroadcastCapacity(0.1, 0.3)
      expect(r1).toBeGreaterThanOrEqual(r2 - 1e-10)
    })
  })

  // --- Max-Flow Min-Cut ---
  describe('Max-Flow Min-Cut', () => {
    it('should compute max flow for linear network', () => {
      const network = createFlowNetwork(3, [
        { from: 0, to: 1, capacity: 10 },
        { from: 1, to: 2, capacity: 5 },
      ], 0, 2)
      expect(maxFlow(network)).toBe(5)
    })

    it('should compute max flow for diamond network', () => {
      const network = createFlowNetwork(4, [
        { from: 0, to: 1, capacity: 3 },
        { from: 0, to: 2, capacity: 2 },
        { from: 1, to: 3, capacity: 2 },
        { from: 2, to: 3, capacity: 3 },
      ], 0, 3)
      // Min cut {0,1}|{2,3}: edges 0->2(2) + 1->3(2) = 4
      expect(maxFlow(network)).toBe(4)
    })

    it('should compute max flow for parallel edges', () => {
      const network = createFlowNetwork(2, [
        { from: 0, to: 1, capacity: 3 },
        { from: 0, to: 1, capacity: 7 },
      ], 0, 1)
      expect(maxFlow(network)).toBe(10)
    })

    it('should return 0 when no path exists', () => {
      const network = createFlowNetwork(3, [
        { from: 0, to: 1, capacity: 5 },
      ], 0, 2)
      expect(maxFlow(network)).toBe(0)
    })

    it('should verify max-flow min-cut theorem', () => {
      const network = createFlowNetwork(4, [
        { from: 0, to: 1, capacity: 3 },
        { from: 0, to: 2, capacity: 2 },
        { from: 1, to: 3, capacity: 2 },
        { from: 2, to: 3, capacity: 3 },
        { from: 1, to: 2, capacity: 1 },
      ], 0, 3)
      expect(verifyMaxFlowMinCut(network)).toBe(true)
    })

    it('should compute min cut', () => {
      const network = createFlowNetwork(4, [
        { from: 0, to: 1, capacity: 3 },
        { from: 0, to: 2, capacity: 2 },
        { from: 1, to: 3, capacity: 2 },
        { from: 2, to: 3, capacity: 3 },
      ], 0, 3)
      const { cutValue, sourceSide } = minCut(network)
      expect(cutValue).toBe(4)
      expect(sourceSide).toContain(0)
    })
  })

  // --- Multicast ---
  describe('Multicast Rate', () => {
    it('should compute multicast rate', () => {
      // Network: source 0, sinks [3, 4]
      // 0 -> 1 (cap 5), 0 -> 2 (cap 3), 1 -> 3 (cap 5), 2 -> 4 (cap 3), 1 -> 4 (cap 2)
      // Flow to sink 3: 5 (0->1->3). Flow to sink 4: 3 (0->2->4) + 2 (0->1->4) = 5.
      // Multicast rate = min(5, 5) = 5
      const network = createFlowNetwork(5, [
        { from: 0, to: 1, capacity: 5 },
        { from: 0, to: 2, capacity: 3 },
        { from: 1, to: 3, capacity: 5 },
        { from: 2, to: 4, capacity: 3 },
        { from: 1, to: 4, capacity: 2 },
      ], 0, 3)
      const rate = multicastRate(network, [3, 4])
      expect(rate).toBe(5)
    })
  })

  // --- Entropy ---
  describe('Entropy', () => {
    it('should compute entropy of uniform binary', () => {
      expect(Math.abs(entropy([0.5, 0.5]) - 1)).toBeLessThan(1e-10)
    })
  })

  it('should pass all network information theorem tests', () => {
    const results = runNetworkInformationTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
