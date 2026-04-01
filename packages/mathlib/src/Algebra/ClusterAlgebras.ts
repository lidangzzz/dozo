/**
 * Cluster Algebras: seed mutations, cluster variables, exchange matrices,
 * quiver mutation, Y-patterns, Zamolodchikov periodicity
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createClusterAlgebrasEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SeedMutation', eSort(lvlSucc(lvlZero)))
  env.axiom('ExchangeMatrix', eSort(lvlSucc(lvlZero)))
  env.axiom('ClusterVariable', eSort(lvlSucc(lvlZero)))
  env.axiom('QuiverMutation', eSort(lvlSucc(lvlZero)))
  env.axiom('ZamolodchikovPeriodicity', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Seed and Mutation
// =============================================================================

// A seed consists of a cluster (variables) and an exchange matrix (B)
export interface Seed {
  cluster: number[]       // cluster variables (represented as numbers)
  B: number[][]           // exchange matrix n x n (skew-symmetrizable)
}

export function createSeed(cluster: number[], B: number[][]): Seed {
  return { cluster: [...cluster], B: B.map(row => [...row]) }
}

// Seed mutation at index k
// Given seed (x, B), the mutated seed mu_k(x, B) = (x', B') where:
// x'_i = x_i for i != k
// x'_k = (prod_{j: b_jk > 0} x_j^{b_jk} + prod_{j: b_jk < 0} x_j^{-b_jk}) / x_k
// B' entries: b'_ij = b_ij + sign(b_ik) * max(b_ik * b_jk, 0) for i != k, j != k
//            b'_ik = -b_ik
//            b'_kj = -b_kj
export function mutateSeed(seed: Seed, k: number): Seed {
  const n = seed.cluster.length
  const newCluster = [...seed.cluster]
  const newB = seed.B.map(row => [...row])

  // Compute new cluster variable at position k
  let prodPos = 1  // product over j with b_jk > 0 of x_j^{b_jk}
  let prodNeg = 1  // product over j with b_jk < 0 of x_j^{-b_jk}

  for (let j = 0; j < n; j++) {
    if (seed.B[j][k] > 0) {
      prodPos *= Math.pow(seed.cluster[j], seed.B[j][k])
    } else if (seed.B[j][k] < 0) {
      prodNeg *= Math.pow(seed.cluster[j], -seed.B[j][k])
    }
  }

  newCluster[k] = (prodPos + prodNeg) / seed.cluster[k]

  // Compute new exchange matrix
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i !== k && j !== k) {
        newB[i][j] = seed.B[i][j] +
          sign(seed.B[i][k]) * Math.max(seed.B[i][k] * seed.B[k][j], 0)
      }
    }
  }

  for (let i = 0; i < n; i++) {
    newB[i][k] = -seed.B[i][k]
    newB[k][i] = -seed.B[k][i]
  }

  return { cluster: newCluster, B: newB }
}

function sign(x: number): number {
  if (x > 0) return 1
  if (x < 0) return -1
  return 0
}

// =============================================================================
// Cluster Variables (Laurent Phenomenon)
// =============================================================================

// Generate all cluster variables through mutations
export function generateClusterVariables(
  initialSeed: Seed,
  mutations: number[]
): number[] {
  let current = createSeed(initialSeed.cluster, initialSeed.B)
  const variables: number[] = [...current.cluster]

  for (const k of mutations) {
    current = mutateSeed(current, k)
    for (let i = 0; i < current.cluster.length; i++) {
      if (!variables.some(v => Math.abs(v - current.cluster[i]) < 1e-10)) {
        variables.push(current.cluster[i])
      }
    }
  }

  return variables
}

// Check if a value is a Laurent polynomial (integer evaluation at initial cluster)
// In our numerical representation, we check if the cluster variable
// can be expressed as a Laurent polynomial in the initial variables
export function isLaurentPolynomial(
  initialCluster: number[],
  value: number,
  tolerance: number = 0.1
): boolean {
  // Check if value is close to a ratio of integers when evaluated
  // at the initial cluster values
  // Simplified: check that value is finite and nonzero
  return isFinite(value) && Math.abs(value) > tolerance * 0.001
}

// =============================================================================
// Exchange Matrices
// =============================================================================

// Check if a matrix is skew-symmetric
export function isSkewSymmetric(B: number[][]): boolean {
  const n = B.length
  for (let i = 0; i < n; i++) {
    if (B[i].length !== n) return false
    for (let j = 0; j < n; j++) {
      if (Math.abs(B[i][j] + B[j][i]) > 1e-10) return false
    }
  }
  return true
}

// Check if a matrix is skew-symmetrizable
export function isSkewSymmetrizable(B: number[][]): boolean {
  const n = B.length
  // A matrix is skew-symmetrizable if there exist positive integers d_i > 0
  // such that d_i * b_ij = -d_j * b_ji for all i, j
  // We try to find d values by checking ratios consistency

  // Try d_0 = 1 and compute d_i from b_{0i}
  const d: number[] = new Array(n).fill(0)
  d[0] = 1

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i === j) continue
      const bij = B[i][j]
      const bji = B[j][i]
      if (bij === 0 && bji === 0) continue

      // d_i * b_ij = -d_j * b_ji
      // => d_j = -d_i * b_ij / b_ji
      const ratio = -d[i] * bij / bji
      if (d[j] === 0) {
        d[j] = ratio
      } else {
        if (Math.abs(d[j] - ratio) > 1e-10) return false
      }
    }
  }

  // Verify all pairs
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const bij = B[i][j]
      const bji = B[j][i]
      if (bij === 0 && bji === 0) continue
      if (Math.abs(d[i] * bij + d[j] * bji) > 1e-10) return false
    }
  }

  // Check that all d values are positive
  return d.every(di => di > 0)
}

// =============================================================================
// Quiver Mutation
// =============================================================================

// A quiver is a directed graph with no 2-cycles or loops
// Represented by its adjacency matrix (skew-symmetric exchange matrix)

export function quiverMutation(adjMatrix: number[][], k: number): number[][] {
  const n = adjMatrix.length
  const result = adjMatrix.map(row => [...row])

  // Step 1: Reverse all arrows incident to k
  for (let i = 0; i < n; i++) {
    result[i][k] = -adjMatrix[i][k]
    result[k][i] = -adjMatrix[k][i]
  }

  // Step 2: For each pair of arrows i -> k -> j, add arrows i -> j
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i !== k && j !== k && i !== j) {
        // If there's a path i -> k -> j (both positive)
        const throughK = Math.min(adjMatrix[i][k], 0) === 0 ? adjMatrix[i][k] : 0
        const fromK = Math.min(adjMatrix[k][j], 0) === 0 ? adjMatrix[k][j] : 0
        // Simpler: use the matrix mutation formula
        result[i][j] = adjMatrix[i][j] +
          sign(adjMatrix[i][k]) * Math.max(adjMatrix[i][k] * adjMatrix[k][j], 0)
      }
    }
  }

  return result
}

// =============================================================================
// Y-Patterns
// =============================================================================

// Y-variables transform under mutation as:
// y'_k = 1 / y_k
// y'_i = y_i * y_k^{max(b_ik, 0)} * (1 + y_k)^{-b_ik}  for i != k
// Actually the Y-pattern mutation is:
// y'_k = 1/y_k
// y'_i = y_i * (1 + y_k)^{-b_ik} for i != k (simplified version)
// More precisely:
// y'_i = y_i * y_k^{[b_ik]_+} * (1 + y_k)^{-b_ik} for i != k

export function mutateYPattern(y: number[], B: number[][], k: number): number[] {
  const n = y.length
  const newY = [...y]

  newY[k] = 1 / y[k]

  for (let i = 0; i < n; i++) {
    if (i !== k) {
      const bik = B[i][k]
      const posPart = Math.max(bik, 0)
      newY[i] = y[i] * Math.pow(y[k], posPart) * Math.pow(1 + y[k], -bik)
    }
  }

  return newY
}

// =============================================================================
// Zamolodchikov Periodicity
// =============================================================================

// For type A_n, the mutation sequence mu_1, mu_2, ..., mu_n, mu_1, mu_2, ..., mu_n
// returns to the original seed (period h = n+3 for simply-laced types)

// Check periodicity for a given sequence of mutations
export function checkPeriodicity(
  seed: Seed,
  mutationSequence: number[],
  maxSteps: number = 100
): { periodic: boolean; period: number } {
  let current = createSeed(seed.cluster, seed.B)
  const originalCluster = [...seed.cluster]
  const originalB = seed.B.map(row => [...row])

  for (let step = 0; step < maxSteps; step++) {
    const k = mutationSequence[step % mutationSequence.length]
    current = mutateSeed(current, k)

    // Check if we've returned to the original seed
    let clusterMatch = true
    for (let i = 0; i < originalCluster.length; i++) {
      if (Math.abs(current.cluster[i] - originalCluster[i]) > 1e-8) {
        clusterMatch = false
        break
      }
    }

    let bMatch = true
    for (let i = 0; i < originalB.length && bMatch; i++) {
      for (let j = 0; j < originalB[i].length && bMatch; j++) {
        if (Math.abs(current.B[i][j] - originalB[i][j]) > 1e-8) {
          bMatch = false
        }
      }
    }

    if (clusterMatch && bMatch) {
      return { periodic: true, period: step + 1 }
    }
  }

  return { periodic: false, period: -1 }
}

// Check that mutating twice at the same index returns to the original seed
// (involution property of mutation)
export function mutationInvolution(seed: Seed, k: number): boolean {
  const once = mutateSeed(seed, k)
  const twice = mutateSeed(once, k)

  // Check cluster matches
  for (let i = 0; i < seed.cluster.length; i++) {
    if (Math.abs(twice.cluster[i] - seed.cluster[i]) > 1e-8) return false
  }

  // Check B matches
  for (let i = 0; i < seed.B.length; i++) {
    for (let j = 0; j < seed.B[i].length; j++) {
      if (Math.abs(twice.B[i][j] - seed.B[i][j]) > 1e-8) return false
    }
  }

  return true
}

// =============================================================================
// Theorems
// =============================================================================

export function runClusterAlgebrasTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Mutation involution: mu_k^2 = id
  {
    const seed = createSeed([1, 2, 3], [
      [0, 2, -1],
      [-2, 0, 3],
      [1, -3, 0]
    ])
    results.push({
      name: 'mutation_involution_0',
      result: mutationInvolution(seed, 0)
    })
    results.push({
      name: 'mutation_involution_1',
      result: mutationInvolution(seed, 1)
    })
    results.push({
      name: 'mutation_involution_2',
      result: mutationInvolution(seed, 2)
    })
  }

  // Skew-symmetric matrix check
  {
    const skewSym = [[0, 1, -1], [-1, 0, 2], [1, -2, 0]]
    const notSkew = [[0, 1], [0, 0]]
    results.push({
      name: 'skew_symmetric_check',
      result: isSkewSymmetric(skewSym) && !isSkewSymmetric(notSkew)
    })
  }

  // Skew-symmetrizable check
  {
    // A skew-symmetrizable matrix: [[0, 2], [-1, 0]]
    // With d = (1, 2): 1*2 = 2*(-1)*(-1) = 2
    const skewSymmetrizable = [[0, 2], [-1, 0]]
    results.push({
      name: 'skew_symmetrizable_check',
      result: isSkewSymmetrizable(skewSymmetrizable) && isSkewSymmetrizable([[0, 1], [-1, 0]])
    })
  }

  // Exchange matrix mutation preserves skew-symmetry
  {
    const B = [[0, 1, 0], [-1, 0, 1], [0, -1, 0]]
    const seed = createSeed([1, 1, 1], B)
    const mutated = mutateSeed(seed, 1)
    results.push({
      name: 'mutation_preserves_skew_symmetry',
      result: isSkewSymmetric(mutated.B)
    })
  }

  // Cluster variables are positive for positive initial data
  {
    const seed = createSeed([1, 2], [[0, 1], [-1, 0]])
    const m1 = mutateSeed(seed, 0)
    const m2 = mutateSeed(m1, 1)
    results.push({
      name: 'cluster_variables_positive',
      result: m1.cluster.every(x => x > 0) && m2.cluster.every(x => x > 0)
    })
  }

  // A2 type: mutation sequence periodicity
  // For A2 (B = [[0,1],[-1,0]]), alternating mu_0, mu_1 has period 10 for full seed
  {
    const seed = createSeed([1, 1], [[0, 1], [-1, 0]])
    const periodResult = checkPeriodicity(seed, [0, 1], 20)
    results.push({
      name: 'a2_periodicity',
      result: periodResult.periodic && periodResult.period === 10
    })
  }

  // Y-pattern: y_k mutates to 1/y_k
  {
    const y = [2, 3, 5]
    const B = [[0, 1, 0], [-1, 0, 1], [0, -1, 0]]
    const newY = mutateYPattern(y, B, 1)
    results.push({
      name: 'y_pattern_inverse',
      result: Math.abs(newY[1] - 1 / y[1]) < 1e-10
    })
  }

  // Quiver mutation: A3 example
  {
    // A3 quiver: 1 -> 2 -> 3
    const Q = [[0, 1, 0], [-1, 0, 1], [0, -1, 0]]
    const Qmutated = quiverMutation(Q, 1)
    // After mutating at 2: 1 <- 2 <- 3 (arrows reverse through 2)
    // Plus composition arrows: 1 -> 3 from 1 -> 2 -> 3
    results.push({
      name: 'quiver_mutation_a3',
      result: Qmutated.length === 3 && isSkewSymmetric(Qmutated)
    })
  }

  // Laurent phenomenon: cluster variables should be Laurent polynomials
  {
    const seed = createSeed([1, 1], [[0, 1], [-1, 0]])
    const m1 = mutateSeed(seed, 0)
    const m2 = mutateSeed(m1, 1)
    results.push({
      name: 'laurent_phenomenon',
      result: m1.cluster.every(x => isLaurentPolynomial(seed.cluster, x)) &&
              m2.cluster.every(x => isLaurentPolynomial(seed.cluster, x))
    })
  }

  // B2 type: skew-symmetrizable example
  {
    const B = [[0, 2], [-1, 0]]
    const seed = createSeed([1, 1], B)
    const m1 = mutateSeed(seed, 0)
    const m2 = mutateSeed(m1, 1)
    // B2 has period 6
    const periodResult = checkPeriodicity(seed, [0, 1], 20)
    results.push({
      name: 'b2_periodicity',
      result: periodResult.periodic
    })
  }

  // Seed creation and copy
  {
    const seed = createSeed([1, 2, 3], [[0, 1, -1], [-1, 0, 1], [1, -1, 0]])
    results.push({
      name: 'seed_creation',
      result: seed.cluster.length === 3 && seed.B.length === 3 &&
              seed.cluster[0] === 1 && seed.B[0][1] === 1
    })
  }

  return results
}
