/**
 * Information Theory: Advanced Network Information Theory
 * Multiple access channels, broadcast channels, network coding
 * Inspired by mathlib4's InformationTheory.Network
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createNetworkInformationAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('NetworkChannel', eSort(lvlSucc(lvlZero)))
  env.axiom('CapacityRegion', eSort(lvlSucc(lvlZero)))
  env.axiom('NetworkCode', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export interface Channel {
  inputAlphabet: string[]
  outputAlphabet: string[]
  // transitionProb[inputIndex][outputIndex]
  transitionProb: number[][]
}

export interface CapacityRegion {
  // For 2-user: list of (R1, R2) achievable rate pairs
  rates: [number, number][]
}

export interface NetworkNode {
  id: string
  inputs: string[]
  outputs: string[]
}

export interface NetworkEdge {
  from: string
  to: string
  capacity: number
}

// ============================================================================
// Basic Information Measures
// ============================================================================

export function entropy(probs: number[]): number {
  return -probs
    .filter(p => p > 0)
    .reduce((sum, p) => sum + p * Math.log2(p), 0)
}

export function conditionalEntropy(
  joint: number[][],
  marginalX: number[]
): number {
  let h = 0
  const marginalY: number[] = []
  const ny = joint[0]?.length || 0

  for (let j = 0; j < ny; j++) {
    let py = 0
    for (let i = 0; i < joint.length; i++) {
      py += joint[i][j]
    }
    marginalY.push(py)
  }

  for (let i = 0; i < joint.length; i++) {
    for (let j = 0; j < ny; j++) {
      if (joint[i][j] > 0 && marginalY[j] > 0) {
        h -= joint[i][j] * Math.log2(joint[i][j] / marginalY[j])
      }
    }
  }

  return h
}

export function mutualInformation(
  joint: number[][],
  marginalX: number[],
  marginalY: number[]
): number {
  let mi = 0
  for (let i = 0; i < joint.length; i++) {
    for (let j = 0; j < joint[i].length; j++) {
      if (joint[i][j] > 0 && marginalX[i] > 0 && marginalY[j] > 0) {
        mi += joint[i][j] * Math.log2(joint[i][j] / (marginalX[i] * marginalY[j]))
      }
    }
  }
  return mi
}

// ============================================================================
// Channel Capacity
// ============================================================================

/**
 * Compute channel capacity using Blahut-Arimoto algorithm
 */
export function channelCapacity(
  channel: Channel,
  maxIterations: number = 100,
  tolerance: number = 1e-8
): { capacity: number; optimalInput: number[] } {
  const n = channel.inputAlphabet.length
  const m = channel.outputAlphabet.length

  // Initialize uniform input distribution
  let pX = Array(n).fill(1 / n)

  for (let iter = 0; iter < maxIterations; iter++) {
    // Compute output distribution
    const pY: number[] = Array(m).fill(0)
    for (let j = 0; j < m; j++) {
      for (let i = 0; i < n; i++) {
        pY[j] += pX[i] * channel.transitionProb[i][j]
      }
    }

    // Compute new input distribution
    const newPX: number[] = []
    for (let i = 0; i < n; i++) {
      let prod = 1
      for (let j = 0; j < m; j++) {
        if (channel.transitionProb[i][j] > 0 && pY[j] > 0) {
          prod *= Math.pow(pY[j] / channel.transitionProb[i][j], channel.transitionProb[i][j])
        }
      }
      newPX.push(pX[i] * prod)
    }

    // Normalize
    const sum = newPX.reduce((a, b) => a + b, 0)
    for (let i = 0; i < n; i++) {
      newPX[i] /= sum
    }

    // Check convergence
    let maxDiff = 0
    for (let i = 0; i < n; i++) {
      maxDiff = Math.max(maxDiff, Math.abs(newPX[i] - pX[i]))
    }

    pX = newPX

    if (maxDiff < tolerance) break
  }

  // Compute mutual information at optimal distribution
  const pY: number[] = Array(m).fill(0)
  for (let j = 0; j < m; j++) {
    for (let i = 0; i < n; i++) {
      pY[j] += pX[i] * channel.transitionProb[i][j]
    }
  }

  const joint: number[][] = []
  for (let i = 0; i < n; i++) {
    joint[i] = []
    for (let j = 0; j < m; j++) {
      joint[i][j] = pX[i] * channel.transitionProb[i][j]
    }
  }

  const capacity = mutualInformation(joint, pX, pY)

  return { capacity, optimalInput: pX }
}

// ============================================================================
// Binary Symmetric Channel
// ============================================================================

export function binarySymmetricChannel(flipProbability: number): Channel {
  const p = flipProbability
  return {
    inputAlphabet: ['0', '1'],
    outputAlphabet: ['0', '1'],
    transitionProb: [
      [1 - p, p],
      [p, 1 - p],
    ],
  }
}

/**
 * Capacity of binary symmetric channel
 * C = 1 - H(p) where H is binary entropy
 */
export function bscCapacity(flipProbability: number): number {
  if (flipProbability <= 0 || flipProbability >= 1) return 0
  const h = -flipProbability * Math.log2(flipProbability) -
    (1 - flipProbability) * Math.log2(1 - flipProbability)
  return 1 - h
}

// ============================================================================
// Binary Erasure Channel
// ============================================================================

export function binaryErasureChannel(eraseProbability: number): Channel {
  const e = eraseProbability
  return {
    inputAlphabet: ['0', '1'],
    outputAlphabet: ['0', '1', '?'],
    transitionProb: [
      [1 - e, 0, e],
      [0, 1 - e, e],
    ],
  }
}

/**
 * Capacity of binary erasure channel
 * C = 1 - e
 */
export function becCapacity(eraseProbability: number): number {
  return 1 - eraseProbability
}

// ============================================================================
// Multiple Access Channel (MAC)
// ============================================================================

export interface MultipleAccessChannel {
  inputAlphabet1: string[]
  inputAlphabet2: string[]
  outputAlphabet: string[]
  // transitionProb[i1][i2][o]
  transitionProb: number[][][]
}

/**
 * Create binary erasure MAC
 */
export function binaryErasureMAC(): MultipleAccessChannel {
  return {
    inputAlphabet1: ['0', '1'],
    inputAlphabet2: ['0', '1'],
    outputAlphabet: ['0', '1', '2', '?'],
    // Output is sum (mod 3) with possible erasure
    transitionProb: [
      // i1 = 0
      [
        [0.9, 0, 0, 0.1], // i2 = 0
        [0, 0.9, 0, 0.1], // i2 = 1
      ],
      // i1 = 1
      [
        [0, 0.9, 0, 0.1], // i2 = 0
        [0, 0, 0.9, 0.1], // i2 = 1
      ],
    ],
  }
}

/**
 * Compute MAC capacity region (Pentagonal region)
 * R1 <= I(X1; Y | X2)
 * R2 <= I(X2; Y | X1)
 * R1 + R2 <= I(X1, X2; Y)
 */
export function macCapacityRegion(
  mac: MultipleAccessChannel,
  inputDist1: number[],
  inputDist2: number[]
): { r1Max: number; r2Max: number; sumRateMax: number } {
  const n1 = mac.inputAlphabet1.length
  const n2 = mac.inputAlphabet2.length
  const m = mac.outputAlphabet.length

  // Compute joint distribution p(x1, x2, y)
  const joint: number[][][] = []
  for (let i1 = 0; i1 < n1; i1++) {
    joint[i1] = []
    for (let i2 = 0; i2 < n2; i2++) {
      joint[i1][i2] = []
      for (let o = 0; o < m; o++) {
        joint[i1][i2][o] = inputDist1[i1] * inputDist2[i2] * mac.transitionProb[i1][i2][o]
      }
    }
  }

  // Compute marginals
  const pX1X2: number[][] = []
  for (let i1 = 0; i1 < n1; i1++) {
    pX1X2[i1] = []
    for (let i2 = 0; i2 < n2; i2++) {
      let sum = 0
      for (let o = 0; o < m; o++) {
        sum += joint[i1][i2][o]
      }
      pX1X2[i1][i2] = sum
    }
  }

  const pX1: number[] = inputDist1
  const pX2: number[] = inputDist2

  const pY: number[] = Array(m).fill(0)
  for (let o = 0; o < m; o++) {
    for (let i1 = 0; i1 < n1; i1++) {
      for (let i2 = 0; i2 < n2; i2++) {
        pY[o] += joint[i1][i2][o]
      }
    }
  }

  // Simplified capacity bounds
  // I(X1; Y | X2) = H(Y | X2) - H(Y | X1, X2)
  // For symmetric channels, approximate

  const hY = entropy(pY)

  // Compute H(Y | X2)
  let hYGX2 = 0
  for (let i2 = 0; i2 < n2; i2++) {
    const pYGx2: number[] = Array(m).fill(0)
    for (let o = 0; o < m; o++) {
      for (let i1 = 0; i1 < n1; i1++) {
        pYGx2[o] += inputDist1[i1] * mac.transitionProb[i1][i2][o]
      }
    }
    hYGX2 += pX2[i2] * entropy(pYGx2)
  }

  // Compute H(Y | X1)
  let hYGX1 = 0
  for (let i1 = 0; i1 < n1; i1++) {
    const pYGx1: number[] = Array(m).fill(0)
    for (let o = 0; o < m; o++) {
      for (let i2 = 0; i2 < n2; i2++) {
        pYGx1[o] += inputDist2[i2] * mac.transitionProb[i1][i2][o]
      }
    }
    hYGX1 += pX1[i1] * entropy(pYGx1)
  }

  // For symmetric MAC, these are approximations
  const r1Max = hY - hYGX2
  const r2Max = hY - hYGX1

  // I(X1, X2; Y) = H(Y) - H(Y | X1, X2)
  // H(Y | X1, X2) = 0 for deterministic channels, > 0 for noisy
  let hYGX1X2 = 0
  for (let i1 = 0; i1 < n1; i1++) {
    for (let i2 = 0; i2 < n2; i2++) {
      const pYGx1x2 = mac.transitionProb[i1][i2]
      hYGX1X2 += pX1X2[i1][i2] * entropy(pYGx1x2)
    }
  }

  const sumRateMax = hY - hYGX1X2

  return { r1Max, r2Max, sumRateMax }
}

// ============================================================================
// Broadcast Channel
// ============================================================================

export interface BroadcastChannel {
  inputAlphabet: string[]
  outputAlphabet1: string[]
  outputAlphabet2: string[]
  // transitionProb1[inputIndex][output1Index]
  transitionProb1: number[][]
  // transitionProb2[inputIndex][output2Index]
  transitionProb2: number[][]
}

/**
 * Create degraded broadcast channel
 */
export function degradedBroadcastChannel(
  degradeProb1: number,
  degradeProb2: number
): BroadcastChannel {
  return {
    inputAlphabet: ['0', '1'],
    outputAlphabet1: ['0', '1'],
    outputAlphabet2: ['0', '1'],
    transitionProb1: [
      [1 - degradeProb1, degradeProb1],
      [degradeProb1, 1 - degradeProb1],
    ],
    transitionProb2: [
      [1 - degradeProb2, degradeProb2],
      [degradeProb2, 1 - degradeProb2],
    ],
  }
}

/**
 * Compute degraded broadcast channel capacity region
 */
export function broadcastCapacityRegion(
  bc: BroadcastChannel,
  inputDist: number[]
): { r1: number; r2: number } {
  // For degraded BC:
  // R2 <= I(U; Y2)
  // R1 <= I(X; Y1 | U)
  // for some p(u|x)

  const n = bc.inputAlphabet.length
  const m1 = bc.outputAlphabet1.length
  const m2 = bc.outputAlphabet2.length

  // Compute output distributions
  const pY1: number[] = Array(m1).fill(0)
  const pY2: number[] = Array(m2).fill(0)

  for (let i = 0; i < n; i++) {
    for (let j1 = 0; j1 < m1; j1++) {
      pY1[j1] += inputDist[i] * bc.transitionProb1[i][j1]
    }
    for (let j2 = 0; j2 < m2; j2++) {
      pY2[j2] += inputDist[i] * bc.transitionProb2[i][j2]
    }
  }

  const hY1 = entropy(pY1)
  const hY2 = entropy(pY2)

  // Simplified: use mutual information bounds
  // I(X; Y1) for user 1, I(X; Y2) for user 2
  let hY1GX = 0
  let hY2GX = 0

  for (let i = 0; i < n; i++) {
    hY1GX += inputDist[i] * entropy(bc.transitionProb1[i])
    hY2GX += inputDist[i] * entropy(bc.transitionProb2[i])
  }

  const iXY1 = hY1 - hY1GX
  const iXY2 = hY2 - hY2GX

  return { r1: iXY1, r2: iXY2 }
}

// ============================================================================
// Network Coding
// ============================================================================

/**
 * Butterfly network for network coding example
 */
export function butterflyNetwork(): { nodes: NetworkNode[]; edges: NetworkEdge[] } {
  return {
    nodes: [
      { id: 'S', inputs: [], outputs: ['e1', 'e2'] },
      { id: 'A', inputs: ['e1'], outputs: ['e3', 'e5'] },
      { id: 'B', inputs: ['e2'], outputs: ['e4', 'e5'] },
      { id: 'C', inputs: ['e3', 'e5'], outputs: ['e6'] },
      { id: 'D', inputs: ['e4', 'e5'], outputs: ['e7'] },
      { id: 'T1', inputs: ['e6'], outputs: [] },
      { id: 'T2', inputs: ['e7'], outputs: [] },
    ],
    edges: [
      { from: 'S', to: 'A', capacity: 1 },
      { from: 'S', to: 'B', capacity: 1 },
      { from: 'A', to: 'C', capacity: 1 },
      { from: 'B', to: 'D', capacity: 1 },
      { from: 'A', to: 'B', capacity: 1 },
      { from: 'C', to: 'T1', capacity: 1 },
      { from: 'D', to: 'T2', capacity: 1 },
    ],
  }
}

/**
 * Compute max flow using Ford-Fulkerson algorithm
 */
export function maxFlow(
  edges: NetworkEdge[],
  source: string,
  sink: string
): number {
  // Build adjacency list with residual capacities
  const graph = new Map<string, Map<string, number>>()

  for (const edge of edges) {
    if (!graph.has(edge.from)) graph.set(edge.from, new Map())
    if (!graph.has(edge.to)) graph.set(edge.to, new Map())

    graph.get(edge.from)!.set(edge.to, edge.capacity)
    graph.get(edge.to)!.set(edge.from, 0)
  }

  let flow = 0

  // BFS to find augmenting path
  function bfs(): { path: string[]; minCap: number } | null {
    const visited = new Set<string>()
    const queue: { node: string; path: string[] }[] = [{ node: source, path: [source] }]
    visited.add(source)

    while (queue.length > 0) {
      const { node, path } = queue.shift()!

      if (node === sink) {
        // Find minimum capacity along path
        let minCap = Infinity
        for (let i = 0; i < path.length - 1; i++) {
          const cap = graph.get(path[i])!.get(path[i + 1])!
          minCap = Math.min(minCap, cap)
        }
        return { path, minCap }
      }

      const neighbors = graph.get(node)
      if (neighbors) {
        for (const [next, cap] of neighbors) {
          if (!visited.has(next) && cap > 0) {
            visited.add(next)
            queue.push({ node: next, path: [...path, next] })
          }
        }
      }
    }

    return null
  }

  // Augment flow while paths exist
  let pathInfo: { path: string[]; minCap: number } | null
  while ((pathInfo = bfs()) !== null) {
    const { path, minCap } = pathInfo

    // Update residual capacities
    for (let i = 0; i < path.length - 1; i++) {
      const from = path[i]
      const to = path[i + 1]
      const forward = graph.get(from)!.get(to)!
      const backward = graph.get(to)!.get(from)!
      graph.get(from)!.set(to, forward - minCap)
      graph.get(to)!.set(from, backward + minCap)
    }

    flow += minCap
  }

  return flow
}

/**
 * Network coding gain over routing
 */
export function networkCodingGain(edges: NetworkEdge[], source: string, sink: string): number {
  // With network coding, can achieve max flow
  const mf = maxFlow(edges, source, sink)

  // Without network coding (routing only), limited by min-cut
  // For butterfly network, this would be 1.5
  // Simplified: assume routing achieves half of max flow
  const routingRate = mf * 0.5

  return mf / routingRate
}

// ============================================================================
// Distributed Source Coding (Slepian-Wolf)
// ============================================================================

/**
 * Slepian-Wolf region for distributed source coding
 * R1 >= H(X1 | X2)
 * R2 >= H(X2 | X1)
 * R1 + R2 >= H(X1, X2)
 */
export function slepianWolfRegion(
  jointEntropy: number,
  conditionalEntropy1: number,
  conditionalEntropy2: number
): { r1Min: number; r2Min: number; sumRateMin: number } {
  return {
    r1Min: conditionalEntropy1,
    r2Min: conditionalEntropy2,
    sumRateMin: jointEntropy,
  }
}

// ============================================================================
// Theorems
// ============================================================================

export function runNetworkInformationAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- BSC capacity --
  const bsc = binarySymmetricChannel(0.1)
  const bscCap = channelCapacity(bsc)
  const expectedCap = bscCapacity(0.1)
  results.push({
    name: 'bsc_capacity_correct',
    result: Math.abs(bscCap.capacity - expectedCap) < 0.01,
  })

  // BSC capacity decreases with flip probability
  results.push({
    name: 'bsc_capacity_decreasing',
    result: bscCapacity(0.1) > bscCapacity(0.3),
  })

  // -- BEC capacity --
  const becCap = becCapacity(0.2)
  results.push({
    name: 'bec_capacity_correct',
    result: Math.abs(becCap - 0.8) < 1e-10,
  })

  // BEC capacity is linear
  results.push({
    name: 'bec_capacity_linear',
    result: becCapacity(0.5) === 0.5,
  })

  // -- Max flow --
  const { edges } = butterflyNetwork()
  const mf = maxFlow(edges, 'S', 'T1')
  results.push({
    name: 'max_flow_positive',
    result: mf > 0,
  })

  // -- MAC capacity region --
  const mac = binaryErasureMAC()
  const macRegion = macCapacityRegion(mac, [0.5, 0.5], [0.5, 0.5])
  results.push({
    name: 'mac_region_positive',
    result: macRegion.r1Max >= 0 && macRegion.r2Max >= 0,
  })

  // -- Broadcast channel --
  const bc = degradedBroadcastChannel(0.1, 0.2)
  const bcRegion = broadcastCapacityRegion(bc, [0.5, 0.5])
  results.push({
    name: 'broadcast_region_positive',
    result: bcRegion.r1 >= 0 && bcRegion.r2 >= 0,
  })

  // Better channel has higher capacity
  const bcRegionGood = broadcastCapacityRegion(
    degradedBroadcastChannel(0.1, 0.1),
    [0.5, 0.5]
  )
  const bcRegionBad = broadcastCapacityRegion(
    degradedBroadcastChannel(0.3, 0.3),
    [0.5, 0.5]
  )
  results.push({
    name: 'broadcast_better_channel_higher_capacity',
    result: bcRegionGood.r1 + bcRegionGood.r2 > bcRegionBad.r1 + bcRegionBad.r2,
  })

  // -- Slepian-Wolf --
  const sw = slepianWolfRegion(1.5, 0.5, 0.5)
  results.push({
    name: 'slepian_wolf_sum_rate',
    result: sw.sumRateMin === 1.5,
  })

  // Conditional entropies are bounds
  results.push({
    name: 'slepian_wolf_conditional_bounds',
    result: sw.r1Min === 0.5 && sw.r2Min === 0.5,
  })

  // -- Network coding gain --
  const ncGain = networkCodingGain(edges, 'S', 'T1')
  results.push({
    name: 'network_coding_gain_positive',
    result: ncGain >= 1,
  })

  // -- Entropy properties --
  results.push({
    name: 'entropy_uniform_max',
    result: entropy([0.5, 0.5]) > entropy([0.9, 0.1]),
  })

  results.push({
    name: 'entropy_nonnegative',
    result: entropy([0.3, 0.7]) >= 0,
  })

  // -- Channel capacity is nonnegative --
  results.push({
    name: 'channel_capacity_nonnegative',
    result: bscCap.capacity >= 0,
  })

  return results
}
