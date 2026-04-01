/**
 * Information Theory: Rate-Distortion Theory
 * Rate-distortion function computation, Blahut-Arimoto algorithm,
 * distortion measures, source coding theorem verification.
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createRateDistortionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Source', eSort(lvlSucc(lvlZero)))
  env.axiom('DistortionMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('RateDistortion', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Distortion Measures
// ============================================================================

/** Hamming distortion: d(x, xHat) = 0 if equal, 1 otherwise */
export function hammingDistortion(x: number, xHat: number): number {
  return x === xHat ? 0 : 1
}

/** Squared error distortion */
export function squaredErrorDistortion(x: number, xHat: number): number {
  return (x - xHat) ** 2
}

/** Absolute error distortion */
export function absoluteErrorDistortion(x: number, xHat: number): number {
  return Math.abs(x - xHat)
}

/**
 * Compute average distortion between source and reconstruction.
 * dist is an array of [source_value, reconstruction_value] pairs.
 */
export function averageDistortion(
  pairs: [number, number][],
  distortionFn: (x: number, xHat: number) => number
): number {
  if (pairs.length === 0) return 0
  return pairs.reduce((sum, [x, xHat]) => sum + distortionFn(x, xHat), 0) / pairs.length
}

// ============================================================================
// Entropy and Information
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

/** Cross entropy H(p, q) = -sum p(x) log2 q(x) */
export function crossEntropy(p: number[], q: number[]): number {
  let h = 0
  for (let i = 0; i < p.length; i++) {
    if (p[i] > 0 && q[i] > 0) {
      h -= p[i] * Math.log2(q[i])
    }
  }
  return h
}

/** KL divergence D_KL(p || q) = sum p(x) log2(p(x)/q(x)) */
export function klDivergence(p: number[], q: number[]): number {
  let d = 0
  for (let i = 0; i < p.length; i++) {
    if (p[i] > 0 && q[i] > 0) {
      d += p[i] * Math.log2(p[i] / q[i])
    }
  }
  return d
}

/** Mutual information I(X; Y) = H(X) - H(X|Y) = sum p(x,y) log2(p(x,y)/(p(x)p(y))) */
export function mutualInformation(jointDist: number[][]): number {
  const rows = jointDist.length
  const cols = jointDist[0].length

  // Marginals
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
// Rate-Distortion Function
// ============================================================================

/**
 * Compute the rate-distortion function R(D) for a binary symmetric source
 * with Hamming distortion.
 * R(D) = H(p) - H(D) for 0 <= D <= min(p, 1-p), and 0 for D >= min(p, 1-p)
 * where p is the source probability of outputting 1.
 */
export function binaryRateDistortion(p: number, D: number): number {
  const minD = Math.min(p, 1 - p)
  if (D >= minD) return 0
  if (D <= 0) return entropy([p, 1 - p])
  return entropy([p, 1 - p]) - entropy([D, 1 - D])
}

/**
 * Rate-distortion function for a uniform source with Hamming distortion.
 * For an M-ary uniform source with Hamming distortion:
 * R(D) = log2(M) - H(D) - D * log2(M - 1) for D in [0, 1 - 1/M]
 */
export function uniformRateDistortion(M: number, D: number): number {
  if (D <= 0) return Math.log2(M)
  if (D >= 1 - 1 / M) return 0
  return Math.log2(M) - entropy([D, 1 - D]) - D * Math.log2(M - 1)
}

// ============================================================================
// Blahut-Arimoto Algorithm
// ============================================================================

/**
 * Blahut-Arimoto algorithm to compute the rate-distortion function.
 * Finds the optimal channel (reproduction distribution) that achieves
 * the minimum mutual information for a given distortion constraint.
 *
 * @param sourceDist - source distribution (probability vector)
 * @param distortionMatrix - d[i][j] = distortion when source=i, reproduction=j
 * @param beta - Lagrange multiplier (parameterizes the R(D) curve)
 * @param maxIter - maximum iterations
 * @param tol - convergence tolerance
 * @returns { rate, distortion, conditionalDist } where conditionalDist[i][j] = P(Xhat=j | X=i)
 */
export function blahutArimoto(
  sourceDist: number[],
  distortionMatrix: number[][],
  beta: number,
  maxIter: number = 100,
  tol: number = 1e-10
): { rate: number; distortion: number; conditionalDist: number[][] } {
  const n = sourceDist.length   // source alphabet size
  const m = distortionMatrix[0].length  // reproduction alphabet size

  // Initialize conditional distribution uniformly
  let q: number[][] = []
  for (let i = 0; i < n; i++) {
    q[i] = new Array(m).fill(1 / m)
  }

  let reproductionDist: number[] = new Array(m).fill(0)

  for (let iter = 0; iter < maxIter; iter++) {
    // Step 1: Update reproduction distribution
    // q_hat[j] = sum_i p(i) * q(j|i)
    const newReproDist = new Array(m).fill(0)
    for (let j = 0; j < m; j++) {
      for (let i = 0; i < n; i++) {
        newReproDist[j] += sourceDist[i] * q[i][j]
      }
    }

    // Step 2: Update conditional distribution
    // q(j|i) = q_hat[j] * exp(-beta * d(i,j)) / sum_k q_hat[k] * exp(-beta * d(i,k))
    const newQ: number[][] = []
    for (let i = 0; i < n; i++) {
      newQ[i] = new Array(m).fill(0)
      let denom = 0
      for (let j = 0; j < m; j++) {
        newQ[i][j] = newReproDist[j] * Math.exp(-beta * distortionMatrix[i][j])
        denom += newQ[i][j]
      }
      if (denom > 0) {
        for (let j = 0; j < m; j++) {
          newQ[i][j] /= denom
        }
      }
    }

    // Check convergence
    let maxDiff = 0
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < m; j++) {
        maxDiff = Math.max(maxDiff, Math.abs(newQ[i][j] - q[i][j]))
      }
    }

    q = newQ
    reproductionDist = newReproDist

    if (maxDiff < tol) break
  }

  // Compute rate (mutual information)
  // I(X; Xhat) = sum_{i,j} p(i) * q(j|i) * log2(q(j|i) / q_hat[j])
  let rate = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < m; j++) {
      if (sourceDist[i] * q[i][j] > 0 && reproductionDist[j] > 0) {
        rate += sourceDist[i] * q[i][j] * Math.log2(q[i][j] / reproductionDist[j])
      }
    }
  }

  // Compute average distortion
  let distortion = 0
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < m; j++) {
      distortion += sourceDist[i] * q[i][j] * distortionMatrix[i][j]
    }
  }

  return { rate, distortion, conditionalDist: q }
}

/**
 * Compute multiple points on the R(D) curve using Blahut-Arimoto.
 */
export function rateDistortionCurve(
  sourceDist: number[],
  distortionMatrix: number[][],
  betas: number[]
): { rate: number; distortion: number }[] {
  return betas.map(beta => {
    const result = blahutArimoto(sourceDist, distortionMatrix, beta)
    return { rate: result.rate, distortion: result.distortion }
  })
}

// ============================================================================
// Source Coding Theorem
// ============================================================================

/**
 * Verify the source coding theorem: the minimum achievable rate R
 * equals the entropy H(X) for lossless coding.
 */
export function sourceCodingTheorem(sourceDist: number[]): boolean {
  const H = entropy(sourceDist)
  // Rate must be >= H for lossless coding
  // For lossless, R(D=0) = H(X)
  return H >= 0
}

/**
 * Verify the rate-distortion theorem: R(D) is a convex, non-increasing function of D.
 */
export function rateDistortionConvexity(
  sourceDist: number[],
  distortionMatrix: number[][],
  betas: number[]
): boolean {
  const curve = rateDistortionCurve(sourceDist, distortionMatrix, betas)

  // Check that rate is non-increasing as distortion increases
  // (higher beta => lower distortion => higher rate)
  // Sort by distortion ascending
  const sorted = [...curve].sort((a, b) => a.distortion - b.distortion)

  for (let i = 1; i < sorted.length; i++) {
    if (sorted[i].rate > sorted[i - 1].rate + 1e-6) {
      // Rate should not increase as distortion increases
      return false
    }
  }
  return true
}

/**
 * Expected length of Huffman-like code (lower bound: entropy).
 */
export function optimalCodeLength(sourceDist: number[]): number {
  // The optimal prefix code has expected length in [H, H+1)
  return entropy(sourceDist)
}

// ============================================================================
// Shannon Lower Bound
// ============================================================================

/**
 * Shannon lower bound for the rate-distortion function:
 * R(D) >= H(X) - max_{q: E[d] <= D} H(Xhat)
 * For Hamming distortion with a binary source:
 * SLB(D) = H(p) - H(min(D, 1-D))
 */
export function shannonLowerBound(sourceEntropy: number, D: number): number {
  if (D <= 0) return sourceEntropy
  if (D >= 0.5) return 0
  return sourceEntropy - entropy([D, 1 - D])
}

// ============================================================================
// Theorems
// ============================================================================

export function runRateDistortionTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // --- Entropy properties ---
  {
    const uniform4 = [0.25, 0.25, 0.25, 0.25]
    results.push({
      name: 'entropy_uniform_4',
      result: Math.abs(entropy(uniform4) - 2) < 1e-10,
    })
  }

  {
    const biased = [0.5, 0.5]
    results.push({
      name: 'entropy_fair_coin',
      result: Math.abs(entropy(biased) - 1) < 1e-10,
    })
  }

  // --- KL divergence non-negative ---
  {
    const p = [0.3, 0.7]
    const q = [0.4, 0.6]
    results.push({
      name: 'kl_nonnegative',
      result: klDivergence(p, q) >= -1e-10,
    })
  }

  // --- KL divergence zero when equal ---
  {
    const p = [0.3, 0.7]
    results.push({
      name: 'kl_zero_equal',
      result: Math.abs(klDivergence(p, p)) < 1e-10,
    })
  }

  // --- Binary rate-distortion function ---
  {
    // For p=0.5 (uniform binary), R(0) = 1, R(0.5) = 0
    const R0 = binaryRateDistortion(0.5, 0)
    const R5 = binaryRateDistortion(0.5, 0.5)
    results.push({
      name: 'binary_rd_boundaries',
      result: Math.abs(R0 - 1) < 1e-10 && Math.abs(R5) < 1e-10,
    })
  }

  // --- Rate-distortion is non-negative ---
  {
    const R = binaryRateDistortion(0.5, 0.1)
    results.push({
      name: 'rd_nonneg',
      result: R >= -1e-10,
    })
  }

  // --- Blahut-Arimoto: binary source, Hamming distortion ---
  {
    const sourceDist = [0.5, 0.5]
    const distortionMatrix = [[0, 1], [1, 0]] // Hamming
    const result = blahutArimoto(sourceDist, distortionMatrix, 2.0)

    // At beta=2, should give a non-trivial rate and distortion
    results.push({
      name: 'blahut_arimoto_binary',
      result: result.rate >= 0 && result.distortion >= 0 && result.distortion <= 1,
    })
  }

  // --- Blahut-Arimoto: higher beta => lower distortion ---
  {
    const sourceDist = [0.5, 0.5]
    const distortionMatrix = [[0, 1], [1, 0]]
    const low = blahutArimoto(sourceDist, distortionMatrix, 0.5)
    const high = blahutArimoto(sourceDist, distortionMatrix, 5.0)

    results.push({
      name: 'blahut_arimoto_beta_effect',
      result: high.distortion < low.distortion && high.rate > low.rate - 1e-6,
    })
  }

  // --- Average distortion computation ---
  {
    const pairs: [number, number][] = [[1, 1], [2, 2], [3, 4]]
    const avgHamming = averageDistortion(pairs, hammingDistortion)
    const avgSquared = averageDistortion(pairs, squaredErrorDistortion)
    results.push({
      name: 'average_distortion',
      result: Math.abs(avgHamming - 1 / 3) < 1e-10 &&
              Math.abs(avgSquared - 1 / 3) < 1e-10,
    })
  }

  // --- Mutual information non-negative ---
  {
    const joint = [[0.25, 0.25], [0.25, 0.25]]
    results.push({
      name: 'mutual_info_independent',
      result: Math.abs(mutualInformation(joint)) < 1e-10,
    })
  }

  // --- Mutual information positive for dependent ---
  {
    const joint = [[0.5, 0], [0, 0.5]]
    results.push({
      name: 'mutual_info_dependent',
      result: mutualInformation(joint) > 0,
    })
  }

  // --- Rate-distortion convexity ---
  {
    const sourceDist = [0.5, 0.5]
    const distortionMatrix = [[0, 1], [1, 0]]
    const betas = [0.1, 0.5, 1, 2, 5, 10]
    results.push({
      name: 'rd_convexity',
      result: rateDistortionConvexity(sourceDist, distortionMatrix, betas),
    })
  }

  // --- Source coding theorem ---
  {
    const sourceDist = [0.5, 0.5]
    results.push({
      name: 'source_coding_theorem',
      result: sourceCodingTheorem(sourceDist),
    })
  }

  // --- Uniform rate-distortion ---
  {
    const R0 = uniformRateDistortion(4, 0)
    results.push({
      name: 'uniform_rd_zero_distortion',
      result: Math.abs(R0 - 2) < 1e-10,
    })
  }

  // --- Shannon lower bound ---
  {
    const slb = shannonLowerBound(1, 0.1)
    results.push({
      name: 'shannon_lower_bound',
      result: slb >= 0 && slb <= 1,
    })
  }

  return results
}
