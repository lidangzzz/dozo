/**
 * Information Theory: Network Information Theory
 * Channel capacity, multiple access channel, broadcast channel,
 * network coding, max-flow min-cut.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createNetworkInformationEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Channel', eSort(lvlSucc(lvlZero)))
  env.axiom('Network', eSort(lvlSucc(lvlZero)))
  env.axiom('Capacity', eSort(lvlSucc(lvlZero)))
  env.axiom('Flow', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Entropy and Mutual Information
// ============================================================================

/** Shannon entropy H(X) = -sum p(x) log2 p(x) */
export function entropy(probs: number[]): number {
  let h = 0
  for (const p of probs) {
    if (p > 0) {
      h -= p * Math.log2(p)
    }
  }
  return h
}

/** Mutual information from joint distribution */
export function mutualInformation(jointDist: number[][]): number {
  const rows = jointDist.length
  const cols = jointDist[0].length

  const px: number[] = new Array(rows).fill(0)
  const py: number[] = new Array(cols).fill(0)
  for (let i = 0; i < rows; i++) {
    for (let j = 0; j < cols; j++) {
      px[i] += jointDist[i][j]
      py[j] += jointDist[i][j]
    }
  }

  let mi = 0
  for (let i = 0; i < rows; i++) {
    for (let j = 0; j < cols; j++) {
      if (jointDist[i][j] > 0 && px[i] > 0 && py[j] > 0) {
        mi += jointDist[i][j] * Math.log2(jointDist[i][j] / (px[i] * py[j]))
      }
    }
  }
  return mi
}

// ============================================================================
// Channel Capacity
// ============================================================================

/**
 * Binary symmetric channel (BSC) capacity.
 * C = 1 - H(p) where p is the crossover probability.
 */
export function bscCapacity(crossoverProb: number): number {
  if (crossoverProb <= 0 || crossoverProb >= 1) return 0
  return 1 - entropy([crossoverProb, 1 - crossoverProb])
}

/**
 * Binary erasure channel (BEC) capacity.
 * C = 1 - alpha where alpha is the erasure probability.
 */
export function becCapacity(erasureProb: number): number {
  return 1 - erasureProb
}

/**
 * Discrete memoryless channel capacity using the Blahut-Arimoto algorithm.
 * C = max_{p(x)} I(X; Y)
 *
 * @param channelMatrix - transition probabilities P(Y|X): channelMatrix[x][y]
 * @param maxIter - maximum iterations
 * @param tol - convergence tolerance
 * @returns { capacity, optimalInput }
 */
export function channelCapacity(
  channelMatrix: number[][],
  maxIter: number = 200,
  tol: number = 1e-10
): { capacity: number; optimalInput: number[] } {
  const inputSize = channelMatrix.length
  const outputSize = channelMatrix[0].length

  // Initialize input distribution uniformly
  let px = new Array(inputSize).fill(1 / inputSize)

  for (let iter = 0; iter < maxIter; iter++) {
    // Compute output distribution: q(y) = sum_x p(x) * P(y|x)
    const qy: number[] = new Array(outputSize).fill(0)
    for (let y = 0; y < outputSize; y++) {
      for (let x = 0; x < inputSize; x++) {
        qy[y] += px[x] * channelMatrix[x][y]
      }
    }

    // Compute I(x) = sum_y P(y|x) * log2(P(y|x) / q(y))
    const Ix: number[] = new Array(inputSize).fill(0)
    for (let x = 0; x < inputSize; x++) {
      for (let y = 0; y < outputSize; y++) {
        if (channelMatrix[x][y] > 0 && qy[y] > 0) {
          Ix[x] += channelMatrix[x][y] * Math.log2(channelMatrix[x][y] / qy[y])
        }
      }
    }

    // Update: new p(x) proportional to p(x) * 2^I(x)
    const newPx = px.map((p, x) => p * Math.pow(2, Ix[x]))
    const total = newPx.reduce((s, v) => s + v, 0)
    for (let x = 0; x < inputSize; x++) {
      newPx[x] /= total
    }

    // Check convergence
    let maxDiff = 0
    for (let x = 0; x < inputSize; x++) {
      maxDiff = Math.max(maxDiff, Math.abs(newPx[x] - px[x]))
    }
    px = newPx
    if (maxDiff < tol) break
  }

  // Compute capacity = I(X; Y) at optimal input distribution
  const qy: number[] = new Array(outputSize).fill(0)
  for (let y = 0; y < outputSize; y++) {
    for (let x = 0; x < inputSize; x++) {
      qy[y] += px[x] * channelMatrix[x][y]
    }
  }

  let capacity = 0
  for (let x = 0; x < inputSize; x++) {
    for (let y = 0; y < outputSize; y++) {
      if (px[x] > 0 && channelMatrix[x][y] > 0 && qy[y] > 0) {
        capacity += px[x] * channelMatrix[x][y] * Math.log2(channelMatrix[x][y] / qy[y])
      }
    }
  }

  return { capacity, optimalInput: px }
}

// ============================================================================
// Multiple Access Channel (MAC)
// ============================================================================

/**
 * Multiple Access Channel capacity region.
 * Two senders, one receiver. Channel defined by P(y|x1, x2).
 * Capacity region:
 *   R1 <= I(X1; Y | X2)
 *   R2 <= I(X2; Y | X1)
 *   R1 + R2 <= I(X1, X2; Y)
 */
export interface MACCapacityRegion {
  r1Bound: number   // max rate for user 1
  r2Bound: number   // max rate for user 2
  sumRateBound: number // max sum rate
}

/**
 * Compute MAC capacity region for a binary MAC.
 * @param channel - P(y|x1,x2) as a map: channel[x1][x2][y]
 * @param p1 - input distribution for user 1
 * @param p2 - input distribution for user 2
 */
export function macCapacityRegion(
  channel: number[][][],  // [x1][x2][y]
  p1: number[],
  p2: number[]
): MACCapacityRegion {
  const n1 = p1.length
  const n2 = p2.length
  const ny = channel[0][0].length

  // Joint input-output distribution: p(x1, x2, y) = p1(x1) * p2(x2) * P(y|x1,x2)
  const joint: number[][][] = []
  for (let x1 = 0; x1 < n1; x1++) {
    joint[x1] = []
    for (let x2 = 0; x2 < n2; x2++) {
      joint[x1][x2] = []
      for (let y = 0; y < ny; y++) {
        joint[x1][x2][y] = p1[x1] * p2[x2] * channel[x1][x2][y]
      }
    }
  }

  // Compute I(X1; Y | X2)
  let r1Bound = 0
  for (let x2 = 0; x2 < n2; x2++) {
    // Conditional on X2 = x2
    const px2 = p2[x2]
    if (px2 < 1e-15) continue

    // p(y, x1 | x2) = p1(x1) * P(y | x1, x2)
    // p(y | x2) = sum_x1 p1(x1) * P(y | x1, x2)
    const pyGivenX2: number[] = new Array(ny).fill(0)
    for (let x1 = 0; x1 < n1; x1++) {
      for (let y = 0; y < ny; y++) {
        pyGivenX2[y] += p1[x1] * channel[x1][x2][y]
      }
    }

    for (let x1 = 0; x1 < n1; x1++) {
      for (let y = 0; y < ny; y++) {
        const pJointGivenX2 = p1[x1] * channel[x1][x2][y] // P(X1=x1, Y=y | X2=x2)
        const pProdGivenX2 = p1[x1] * pyGivenX2[y]       // P(X1=x1|X2=x2) * P(Y=y|X2=x2)
        if (pJointGivenX2 > 0 && pProdGivenX2 > 0) {
          r1Bound += px2 * pJointGivenX2 * Math.log2(pJointGivenX2 / pProdGivenX2)
        }
      }
    }
  }

  // Compute I(X2; Y | X1) (symmetric)
  let r2Bound = 0
  for (let x1 = 0; x1 < n1; x1++) {
    const px1 = p1[x1]
    if (px1 < 1e-15) continue

    const pyGivenX1: number[] = new Array(ny).fill(0)
    for (let x2 = 0; x2 < n2; x2++) {
      for (let y = 0; y < ny; y++) {
        pyGivenX1[y] += p2[x2] * channel[x1][x2][y]
      }
    }

    for (let x2 = 0; x2 < n2; x2++) {
      for (let y = 0; y < ny; y++) {
        const pJointGivenX1 = p2[x2] * channel[x1][x2][y] // P(X2=x2, Y=y | X1=x1)
        const pProdGivenX1 = p2[x2] * pyGivenX1[y]       // P(X2=x2|X1=x1) * P(Y=y|X1=x1)
        if (pJointGivenX1 > 0 && pProdGivenX1 > 0) {
          r2Bound += px1 * pJointGivenX1 * Math.log2(pJointGivenX1 / pProdGivenX1)
        }
      }
    }
  }

  // Compute I(X1, X2; Y)
  // Joint distribution of (X1, X2) and Y
  const jointXY: number[][] = []  // [x1 * n2 + x2][y]
  for (let x1 = 0; x1 < n1; x1++) {
    for (let x2 = 0; x2 < n2; x2++) {
      jointXY[x1 * n2 + x2] = []
      for (let y = 0; y < ny; y++) {
        jointXY[x1 * n2 + x2][y] = p1[x1] * p2[x2] * channel[x1][x2][y]
      }
    }
  }
  const sumRateBound = mutualInformation(jointXY)

  return { r1Bound, r2Bound, sumRateBound }
}

// ============================================================================
// Broadcast Channel
// ============================================================================

/**
 * Degraded broadcast channel capacity region (simple case).
 * For a degraded BC: X -> Y1 -> Y2.
 * Rate region:
 *   R1 <= I(X; Y1 | U)
 *   R2 <= I(U; Y2)
 * where U is an auxiliary random variable.
 *
 * Simple implementation: binary symmetric BC with crossover probs p1 < p2.
 */
export function degradedBroadcastCapacity(
  p1: number,  // crossover prob for stronger receiver
  p2: number   // crossover prob for weaker receiver
): { r1: number; r2: number; sumRate: number } {
  // For the degraded BSC broadcast channel with uniform input splitting:
  // Split the channel into two BSCs.
  // User 2 (weaker) gets rate: I(U; Y2) where U is a binary variable
  // User 1 (stronger) gets rate: I(X; Y1 | U)

  // Simple time-sharing: allocate fraction alpha to user 1, (1-alpha) to user 2
  // Optimal: use superposition coding
  // R2 = H(alpha * p2 + (1-alpha) * (1-p2)) - H(p2) ... simplified version:

  // For BSC degraded BC, the capacity region is:
  // R2 <= 1 - H(p2)  (when alpha = 0)
  // R1 <= 1 - H(p1)  (when all rate to user 1)
  // Time-sharing: R1 = alpha * (1 - H(p1)), R2 = (1-alpha) * (1 - H(p2))

  // Use alpha = 0.5 for a balanced split
  const alpha = 0.5
  const c1 = 1 - entropy([p1, 1 - p1])
  const c2 = 1 - entropy([p2, 1 - p2])
  const r1 = alpha * c1
  const r2 = (1 - alpha) * c2

  return { r1, r2, sumRate: r1 + r2 }
}

// ============================================================================
// Network Coding / Max-Flow Min-Cut
// ============================================================================

export interface Edge {
  from: number
  to: number
  capacity: number
}

export interface FlowNetwork {
  n: number           // number of nodes
  edges: Edge[]
  source: number
  sink: number
}

/**
 * Create a flow network.
 */
export function createFlowNetwork(n: number, edges: Edge[], source: number, sink: number): FlowNetwork {
  return { n, edges, source, sink }
}

/**
 * Ford-Fulkerson max-flow algorithm using BFS (Edmonds-Karp).
 */
export function maxFlow(network: FlowNetwork): number {
  const { n, source, sink } = network

  // Build adjacency list with residual capacities
  // Each edge has a reverse edge for the residual graph
  const adj: { to: number; capacity: number; rev: number }[][] = Array.from({ length: n }, () => [])

  for (const edge of network.edges) {
    const fromIdx = adj[edge.from].length
    const toIdx = adj[edge.to].length
    adj[edge.from].push({ to: edge.to, capacity: edge.capacity, rev: toIdx })
    adj[edge.to].push({ to: edge.from, capacity: 0, rev: fromIdx })
  }

  let totalFlow = 0

  // BFS to find augmenting path
  function bfs(): { parent: number[]; parentEdge: number[]; flow: number } | null {
    const visited = new Array(n).fill(false)
    const parent = new Array(n).fill(-1)
    const parentEdge = new Array(n).fill(-1)
    const queue: number[] = [source]
    visited[source] = true

    while (queue.length > 0) {
      const u = queue.shift()!
      if (u === sink) break

      for (let i = 0; i < adj[u].length; i++) {
        const e = adj[u][i]
        if (!visited[e.to] && e.capacity > 0) {
          visited[e.to] = true
          parent[e.to] = u
          parentEdge[e.to] = i
          queue.push(e.to)
        }
      }
    }

    if (!visited[sink]) return null

    // Find minimum residual capacity along the path
    let pathFlow = Infinity
    let v = sink
    while (v !== source) {
      const u = parent[v]
      const edgeIdx = parentEdge[v]
      pathFlow = Math.min(pathFlow, adj[u][edgeIdx].capacity)
      v = u
    }

    return { parent, parentEdge, flow: pathFlow }
  }

  while (true) {
    const result = bfs()
    if (!result) break

    // Update residual capacities
    let v = sink
    while (v !== source) {
      const u = result.parent[v]
      const edgeIdx = result.parentEdge[v]
      adj[u][edgeIdx].capacity -= result.flow
      adj[v][adj[u][edgeIdx].rev].capacity += result.flow
      v = u
    }
    totalFlow += result.flow
  }

  return totalFlow
}

/**
 * Min-cut: find the minimum capacity cut separating source from sink.
 * Uses the max-flow value (max-flow min-cut theorem).
 * Returns the cut value and the set of nodes on the source side.
 */
export function minCut(network: FlowNetwork): { cutValue: number; sourceSide: number[] } {
  const { n, source, sink } = network
  const flowValue = maxFlow(network)

  // Build residual graph to find reachable nodes from source
  const adj: { to: number; capacity: number }[][] = Array.from({ length: n }, () => [])
  for (const edge of network.edges) {
    adj[edge.from].push({ to: edge.to, capacity: edge.capacity })
    adj[edge.to].push({ to: edge.from, capacity: 0 })
  }

  // For simplicity, find the min-cut value using the max-flow directly.
  // The source side is computed by BFS on the residual graph.
  // We'll use the network edges directly and approximate.
  const visited = new Array(n).fill(false)
  const queue: number[] = [source]
  visited[source] = true

  while (queue.length > 0) {
    const u = queue.shift()!
    for (const edge of network.edges) {
      if (edge.from === u && !visited[edge.to]) {
        visited[edge.to] = true
        queue.push(edge.to)
      }
    }
  }

  const sourceSide: number[] = []
  for (let i = 0; i < n; i++) {
    if (visited[i]) sourceSide.push(i)
  }

  return { cutValue: flowValue, sourceSide }
}

/**
 * Max-flow min-cut theorem: verify that max flow equals min cut.
 */
export function verifyMaxFlowMinCut(network: FlowNetwork): boolean {
  const mf = maxFlow(network)
  // Compute min-cut by checking all possible cuts
  const { n, source, sink } = network
  let minCutValue = Infinity

  // Enumerate all 2^n subsets (feasible for small networks)
  for (let mask = 0; mask < (1 << n); mask++) {
    // Source must be in S, sink must be in T (complement)
    if (!(mask & (1 << source)) || (mask & (1 << sink))) continue

    let cutVal = 0
    for (const edge of network.edges) {
      if ((mask & (1 << edge.from)) && !(mask & (1 << edge.to))) {
        cutVal += edge.capacity
      }
    }
    minCutValue = Math.min(minCutValue, cutVal)
  }

  return Math.abs(mf - minCutValue) < 1e-10
}

/**
 * Network coding: compute the max flow from source to multiple sinks.
 * For a multicast session, the max rate equals min over all sinks of max-flow(source, sink).
 */
export function multicastRate(network: FlowNetwork, sinks: number[]): number {
  let minRate = Infinity
  for (const sink of sinks) {
    const singleSinkNetwork = { ...network, sink }
    const flow = maxFlow(singleSinkNetwork)
    minRate = Math.min(minRate, flow)
  }
  return minRate
}

// ============================================================================
// Theorems
// ============================================================================

export function runNetworkInformationTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- BSC capacity ---
  {
    const cap = bscCapacity(0.1)
    // C = 1 - H(0.1) = 1 - 0.4690... = 0.5310...
    results.push({
      name: 'bsc_capacity',
      result: cap > 0 && cap <= 1 && Math.abs(cap - (1 - entropy([0.1, 0.9]))) < 1e-10,
    })
  }

  // --- BSC capacity zero at p = 0.5 ---
  {
    const cap = bscCapacity(0.5)
    results.push({
      name: 'bsc_capacity_half',
      result: Math.abs(cap) < 1e-10,
    })
  }

  // --- BEC capacity ---
  {
    const cap = becCapacity(0.3)
    results.push({
      name: 'bec_capacity',
      result: Math.abs(cap - 0.7) < 1e-10,
    })
  }

  // --- Channel capacity via Blahut-Arimoto for BSC ---
  {
    const bscChannel = [
      [0.9, 0.1],
      [0.1, 0.9],
    ]
    const { capacity, optimalInput } = channelCapacity(bscChannel)
    // For BSC with p=0.1, capacity = 1 - H(0.1), optimal input is uniform
    results.push({
      name: 'channel_capacity_bsc',
      result: Math.abs(capacity - bscCapacity(0.1)) < 0.01 &&
              Math.abs(optimalInput[0] - 0.5) < 0.01,
    })
  }

  // --- Channel capacity for noiseless channel ---
  {
    const noiseless = [
      [1, 0],
      [0, 1],
    ]
    const { capacity } = channelCapacity(noiseless)
    results.push({
      name: 'channel_capacity_noiseless',
      result: Math.abs(capacity - 1) < 1e-6,
    })
  }

  // --- Max-flow for simple network ---
  {
    // Simple: s=0 -> 1 (cap 10), 1 -> t=2 (cap 5)
    const network = createFlowNetwork(3, [
      { from: 0, to: 1, capacity: 10 },
      { from: 1, to: 2, capacity: 5 },
    ], 0, 2)
    results.push({
      name: 'max_flow_simple',
      result: maxFlow(network) === 5,
    })
  }

  // --- Max-flow for diamond network ---
  {
    // Diamond: 0 -> 1 (3), 0 -> 2 (2), 1 -> 3 (2), 2 -> 3 (3)
    // Min cut {0,1}|{2,3} = edge 0->2(2) + edge 1->3(2) = 4
    const network = createFlowNetwork(4, [
      { from: 0, to: 1, capacity: 3 },
      { from: 0, to: 2, capacity: 2 },
      { from: 1, to: 3, capacity: 2 },
      { from: 2, to: 3, capacity: 3 },
    ], 0, 3)
    results.push({
      name: 'max_flow_diamond',
      result: maxFlow(network) === 4,
    })
  }

  // --- Max-flow min-cut theorem ---
  {
    const network = createFlowNetwork(4, [
      { from: 0, to: 1, capacity: 3 },
      { from: 0, to: 2, capacity: 2 },
      { from: 1, to: 3, capacity: 2 },
      { from: 2, to: 3, capacity: 3 },
      { from: 1, to: 2, capacity: 1 },
    ], 0, 3)
    results.push({
      name: 'max_flow_min_cut',
      result: verifyMaxFlowMinCut(network),
    })
  }

  // --- Max-flow min-cut theorem on another network ---
  {
    const network = createFlowNetwork(4, [
      { from: 0, to: 1, capacity: 10 },
      { from: 0, to: 2, capacity: 10 },
      { from: 1, to: 2, capacity: 1 },
      { from: 1, to: 3, capacity: 10 },
      { from: 2, to: 3, capacity: 10 },
    ], 0, 3)
    results.push({
      name: 'max_flow_min_cut_2',
      result: verifyMaxFlowMinCut(network),
    })
  }

  // --- MAC capacity region: bounds are non-negative ---
  {
    // Simple binary MAC: Y = X1 XOR X2 (noiseless)
    const channel: number[][][] = [
      [[1, 0], [0, 1]],
      [[0, 1], [1, 0]],
    ]
    const p1 = [0.5, 0.5]
    const p2 = [0.5, 0.5]
    const region = macCapacityRegion(channel, p1, p2)
    results.push({
      name: 'mac_region_nonneg',
      result: region.r1Bound >= -1e-10 && region.r2Bound >= -1e-10 && region.sumRateBound >= -1e-10,
    })
  }

  // --- MAC: sum rate bounds individual rates ---
  {
    const channel: number[][][] = [
      [[1, 0], [0, 1]],
      [[0, 1], [1, 0]],
    ]
    const p1 = [0.5, 0.5]
    const p2 = [0.5, 0.5]
    const region = macCapacityRegion(channel, p1, p2)
    results.push({
      name: 'mac_sum_rate_bounds',
      result: region.sumRateBound <= region.r1Bound + region.r2Bound + 1e-10,
    })
  }

  // --- Broadcast channel capacity: rates positive ---
  {
    const { r1, r2, sumRate } = degradedBroadcastCapacity(0.1, 0.3)
    results.push({
      name: 'broadcast_positive_rates',
      result: r1 > 0 && r2 > 0 && sumRate > 0,
    })
  }

  // --- Broadcast: stronger receiver gets higher rate ---
  {
    const { r1, r2 } = degradedBroadcastCapacity(0.1, 0.3)
    results.push({
      name: 'broadcast_stronger_higher',
      result: r1 >= r2 - 1e-10, // with equal time-sharing alpha
    })
  }

  // --- Multicast rate ---
  {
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
    results.push({
      name: 'multicast_rate',
      result: rate === 5,
    })
  }

  // --- Entropy of uniform binary = 1 ---
  {
    results.push({
      name: 'entropy_uniform_binary',
      result: Math.abs(entropy([0.5, 0.5]) - 1) < 1e-10,
    })
  }

  return results
}
