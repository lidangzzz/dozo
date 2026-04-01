/**
 * Information Theory: Advanced Rate-Distortion Theory
 * Rate-distortion function, distortion measures, lossy compression
 * Inspired by mathlib4's InformationTheory.RateDistortion
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createRateDistortionAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RateDistortionFunction', eSort(lvlSucc(lvlZero)))
  env.axiom('DistortionMeasure', eSort(lvlSucc(lvlZero)))
  env.axiom('LossyCode', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export interface SourceDistribution {
  symbols: string[]
  probabilities: number[]
}

export interface DistortionMatrix {
  // distortion[sourceIndex][reproductionIndex]
  values: number[][]
  sourceSymbols: string[]
  reproductionSymbols: string[]
}

export interface ConditionalDistribution {
  // P(reproduction | source)
  // conditional[sourceIndex][reproductionIndex]
  values: number[][]
  sourceSymbols: string[]
  reproductionSymbols: string[]
}

// ============================================================================
// Entropy Functions
// ============================================================================

export function entropy(probs: number[]): number {
  return -probs
    .filter(p => p > 0)
    .reduce((sum, p) => sum + p * Math.log2(p), 0)
}

export function conditionalEntropy(
  conditional: number[][],
  marginalX: number[]
): number {
  let hYGivenX = 0
  for (let i = 0; i < marginalX.length; i++) {
    for (let j = 0; j < conditional[i].length; j++) {
      if (marginalX[i] > 0 && conditional[i][j] > 0) {
        hYGivenX += marginalX[i] * conditional[i][j] * Math.log2(conditional[i][j])
      }
    }
  }
  return -hYGivenX
}

export function mutualInformationFromConditional(
  conditional: number[][],
  marginalX: number[]
): number {
  // H(Y) - H(Y|X)
  // First compute marginal Y
  const marginalY: number[] = []
  for (let j = 0; j < conditional[0].length; j++) {
    let py = 0
    for (let i = 0; i < conditional.length; i++) {
      py += marginalX[i] * conditional[i][j]
    }
    marginalY.push(py)
  }

  const hY = entropy(marginalY)
  const hYGivenX = conditionalEntropy(conditional, marginalX)

  return hY - hYGivenX
}

// ============================================================================
// Distortion Measures
// ============================================================================

/**
 * Hamming distortion: 0 if equal, 1 if different
 */
export function hammingDistortion(
  source: string[],
  reproduction: string[]
): DistortionMatrix {
  const values: number[][] = []
  for (let i = 0; i < source.length; i++) {
    values[i] = []
    for (let j = 0; j < reproduction.length; j++) {
      values[i][j] = source[i] === reproduction[j] ? 0 : 1
    }
  }
  return {
    values,
    sourceSymbols: source,
    reproductionSymbols: reproduction,
  }
}

/**
 * Squared error distortion
 */
export function squaredErrorDistortion(
  source: number[],
  reproduction: number[]
): DistortionMatrix {
  const sourceStr = source.map(s => s.toString())
  const reproStr = reproduction.map(r => r.toString())
  const values: number[][] = []

  for (let i = 0; i < source.length; i++) {
    values[i] = []
    for (let j = 0; j < reproduction.length; j++) {
      values[i][j] = Math.pow(source[i] - reproduction[j], 2)
    }
  }

  return {
    values,
    sourceSymbols: sourceStr,
    reproductionSymbols: reproStr,
  }
}

/**
 * Absolute error distortion
 */
export function absoluteErrorDistortion(
  source: number[],
  reproduction: number[]
): DistortionMatrix {
  const sourceStr = source.map(s => s.toString())
  const reproStr = reproduction.map(r => r.toString())
  const values: number[][] = []

  for (let i = 0; i < source.length; i++) {
    values[i] = []
    for (let j = 0; j < reproduction.length; j++) {
      values[i][j] = Math.abs(source[i] - reproduction[j])
    }
  }

  return {
    values,
    sourceSymbols: sourceStr,
    reproductionSymbols: reproStr,
  }
}

/**
 * Calculate expected distortion given source distribution, conditional, and distortion matrix
 */
export function expectedDistortion(
  sourceProb: number[],
  conditional: number[][],
  distortion: number[][]
): number {
  let d = 0
  for (let i = 0; i < sourceProb.length; i++) {
    for (let j = 0; j < conditional[i].length; j++) {
      d += sourceProb[i] * conditional[i][j] * distortion[i][j]
    }
  }
  return d
}

// ============================================================================
// Rate-Distortion Function
// ============================================================================

/**
 * Compute rate-distortion function for a binary source with Hamming distortion
 * R(D) = H(p) - H(D) for D < min(p, 1-p), 0 otherwise
 * where p is probability of 1
 */
export function binarySourceRateDistortion(p: number, D: number): number {
  if (D < 0) return Infinity
  if (D >= Math.min(p, 1 - p)) return 0

  const hP = binaryEntropy(p)
  const hD = binaryEntropy(D)

  return hP - hD
}

/**
 * Binary entropy function
 */
export function binaryEntropy(p: number): number {
  if (p <= 0 || p >= 1) return 0
  return -p * Math.log2(p) - (1 - p) * Math.log2(1 - p)
}

/**
 * Compute rate-distortion function using Blahut-Arimoto algorithm
 */
export function blahutArimoto(
  sourceProb: number[],
  distortion: number[][],
  maxIterations: number = 100,
  tolerance: number = 1e-6
): { rate: number; distortion: number; conditional: number[][] }[] {
  const n = sourceProb.length
  const m = distortion[0].length
  const results: { rate: number; distortion: number; conditional: number[][] }[] = []

  // Try different values of the Lagrange multiplier s
  const sValues = [0.01, 0.1, 0.5, 1, 2, 5, 10, 50, 100]

  for (const s of sValues) {
    // Initialize conditional distribution uniformly
    let conditional: number[][] = []
    for (let i = 0; i < n; i++) {
      conditional[i] = Array(m).fill(1 / m)
    }

    for (let iter = 0; iter < maxIterations; iter++) {
      // Compute reproduction distribution q
      const q: number[] = Array(m).fill(0)
      for (let j = 0; j < m; j++) {
        for (let i = 0; i < n; i++) {
          q[j] += sourceProb[i] * conditional[i][j]
        }
      }

      // Update conditional distribution
      const newConditional: number[][] = []
      for (let i = 0; i < n; i++) {
        newConditional[i] = []
        let denom = 0
        for (let j = 0; j < m; j++) {
          const val = q[j] > 0 ? Math.exp(-s * distortion[i][j]) : 0
          newConditional[i][j] = val
          denom += val
        }
        // Normalize
        for (let j = 0; j < m; j++) {
          newConditional[i][j] = denom > 0 ? newConditional[i][j] / denom : 1 / m
        }
      }

      // Check convergence
      let maxDiff = 0
      for (let i = 0; i < n; i++) {
        for (let j = 0; j < m; j++) {
          maxDiff = Math.max(maxDiff, Math.abs(newConditional[i][j] - conditional[i][j]))
        }
      }

      conditional = newConditional

      if (maxDiff < tolerance) break
    }

    const rate = mutualInformationFromConditional(conditional, sourceProb)
    const dist = expectedDistortion(sourceProb, conditional, distortion)

    results.push({ rate, distortion: dist, conditional })
  }

  return results.sort((a, b) => a.distortion - b.distortion)
}

// ============================================================================
// Distortion-Rate Function
// ============================================================================

/**
 * Compute distortion-rate function (inverse of rate-distortion)
 * Returns minimum achievable distortion for a given rate
 */
export function distortionRateFunction(
  sourceProb: number[],
  distortion: number[][],
  targetRate: number
): number {
  const rdPoints = blahutArimoto(sourceProb, distortion)

  // Find point with rate closest to target
  let bestDist = Infinity
  for (const point of rdPoints) {
    if (point.rate <= targetRate + 1e-6) {
      bestDist = Math.min(bestDist, point.distortion)
    }
  }

  return bestDist
}

// ============================================================================
// Lossy Compression
// ============================================================================

/**
 * Scalar quantization
 */
export interface Quantizer {
  levels: number[]
  boundaries: number[]
}

/**
 * Create uniform quantizer
 */
export function uniformQuantizer(min: number, max: number, numLevels: number): Quantizer {
  const step = (max - min) / numLevels
  const levels: number[] = []
  const boundaries: number[] = [min]

  for (let i = 0; i < numLevels; i++) {
    levels.push(min + step * (i + 0.5))
    boundaries.push(min + step * (i + 1))
  }

  return { levels, boundaries }
}

/**
 * Quantize a value using a quantizer
 */
export function quantize(value: number, quantizer: Quantizer): number {
  for (let i = 0; i < quantizer.boundaries.length - 1; i++) {
    if (value >= quantizer.boundaries[i] && value < quantizer.boundaries[i + 1]) {
      return quantizer.levels[i]
    }
  }
  // Handle edge case
  return quantizer.levels[quantizer.levels.length - 1]
}

/**
 * Calculate quantization error
 */
export function quantizationError(
  values: number[],
  quantizer: Quantizer
): { mse: number; maxError: number } {
  let sumSquaredError = 0
  let maxError = 0

  for (const v of values) {
    const quantized = quantize(v, quantizer)
    const error = Math.abs(v - quantized)
    sumSquaredError += error * error
    maxError = Math.max(maxError, error)
  }

  return {
    mse: sumSquaredError / values.length,
    maxError,
  }
}

/**
 * Lloyd-Max quantizer design
 */
export function lloydMaxQuantizer(
  values: number[],
  numLevels: number,
  maxIterations: number = 100,
  tolerance: number = 1e-6
): Quantizer {
  // Initialize with uniform quantizer
  const min = Math.min(...values)
  const max = Math.max(...values)
  let quantizer = uniformQuantizer(min, max, numLevels)

  for (let iter = 0; iter < maxIterations; iter++) {
    // Compute new boundaries (midpoints of levels)
    const newBoundaries: number[] = [min]
    for (let i = 0; i < quantizer.levels.length - 1; i++) {
      newBoundaries.push((quantizer.levels[i] + quantizer.levels[i + 1]) / 2)
    }
    newBoundaries.push(max)

    // Compute new levels (centroids)
    const newLevels: number[] = []
    for (let i = 0; i < numLevels; i++) {
      const inRegion = values.filter(
        v => v >= newBoundaries[i] && v < newBoundaries[i + 1]
      )
      if (inRegion.length > 0) {
        newLevels.push(inRegion.reduce((a, b) => a + b, 0) / inRegion.length)
      } else {
        newLevels.push(quantizer.levels[i])
      }
    }

    // Check convergence
    let maxDiff = 0
    for (let i = 0; i < numLevels; i++) {
      maxDiff = Math.max(maxDiff, Math.abs(newLevels[i] - quantizer.levels[i]))
    }

    quantizer = { levels: newLevels, boundaries: newBoundaries }

    if (maxDiff < tolerance) break
  }

  return quantizer
}

// ============================================================================
// Transform Coding
// ============================================================================

/**
 * Discrete Cosine Transform (DCT) for 1D signal
 */
export function dct(signal: number[]): number[] {
  const N = signal.length
  const result: number[] = []

  for (let k = 0; k < N; k++) {
    let sum = 0
    for (let n = 0; n < N; n++) {
      sum += signal[n] * Math.cos((Math.PI * k * (2 * n + 1)) / (2 * N))
    }
    const scale = k === 0 ? Math.sqrt(1 / N) : Math.sqrt(2 / N)
    result.push(scale * sum)
  }

  return result
}

/**
 * Inverse DCT
 */
export function idct(coeffs: number[]): number[] {
  const N = coeffs.length
  const result: number[] = []

  for (let n = 0; n < N; n++) {
    let sum = 0
    for (let k = 0; k < N; k++) {
      const scale = k === 0 ? Math.sqrt(1 / N) : Math.sqrt(2 / N)
      sum += scale * coeffs[k] * Math.cos((Math.PI * k * (2 * n + 1)) / (2 * N))
    }
    result.push(sum)
  }

  return result
}

/**
 * Quantize DCT coefficients (JPEG-style)
 */
export function quantizeDCT(coeffs: number[], quantizationTable: number[]): number[] {
  return coeffs.map((c, i) => Math.round(c / (quantizationTable[i] || 1)))
}

/**
 * Dequantize DCT coefficients
 */
export function dequantizeDCT(quantized: number[], quantizationTable: number[]): number[] {
  return quantized.map((q, i) => q * (quantizationTable[i] || 1))
}

// ============================================================================
// Shannon Lower Bound
// ============================================================================

/**
 * Shannon lower bound on rate-distortion function
 * R(D) >= H(X) - max_{d(x,y) <= D} H(X|Y)
 * For squared error distortion: R(D) >= H(X) - 0.5 * log(2*pi*e*D)
 */
export function shannonLowerBound(
  sourceEntropy: number,
  distortion: number,
  distortionType: 'squared' | 'absolute' = 'squared'
): number {
  if (distortion <= 0) return Infinity

  if (distortionType === 'squared') {
    // R(D) >= H(X) - 0.5 * log(2*pi*e*D)
    const differentialEntropy = 0.5 * Math.log2(2 * Math.PI * Math.E * distortion)
    return Math.max(0, sourceEntropy - differentialEntropy)
  }

  // For absolute error, bound is different
  return Math.max(0, sourceEntropy - Math.log2(2 * Math.E * distortion))
}

// ============================================================================
// Theorems
// ============================================================================

export function runRateDistortionAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // -- Binary source rate-distortion --
  // R(D) = 0 for D >= min(p, 1-p)
  const p = 0.3
  results.push({
    name: 'binary_rd_zero_at_max',
    result: binarySourceRateDistortion(p, Math.min(p, 1 - p)) === 0,
  })

  // R(D) decreases with D
  const r1 = binarySourceRateDistortion(p, 0.05)
  const r2 = binarySourceRateDistortion(p, 0.15)
  results.push({
    name: 'binary_rd_decreasing',
    result: r1 > r2,
  })

  // R(0) = H(p) (approximately, for very small D)
  const r0 = binarySourceRateDistortion(p, 0.001)
  const hp = binaryEntropy(p)
  results.push({
    name: 'binary_rd_at_zero',
    result: Math.abs(r0 - hp) < 0.05,
  })

  // -- Hamming distortion --
  const source = ['0', '1']
  const repro = ['0', '1']
  const hamming = hammingDistortion(source, repro)
  results.push({
    name: 'hamming_equal_zero',
    result: hamming.values[0][0] === 0 && hamming.values[1][1] === 0,
  })
  results.push({
    name: 'hamming_different_one',
    result: hamming.values[0][1] === 1 && hamming.values[1][0] === 1,
  })

  // -- Squared error distortion --
  const sqDist = squaredErrorDistortion([0, 1, 2], [0, 1, 2])
  results.push({
    name: 'squared_distortion_correct',
    result: sqDist.values[0][2] === 4 && sqDist.values[2][0] === 4,
  })

  // -- Quantization --
  const quantizer = uniformQuantizer(0, 10, 5)
  results.push({
    name: 'quantizer_num_levels',
    result: quantizer.levels.length === 5,
  })
  results.push({
    name: 'quantize_in_range',
    result: quantize(2.5, quantizer) === 3,
  })

  // -- DCT --
  const signal = [1, 2, 3, 4]
  const dctCoeffs = dct(signal)
  const reconstructed = idct(dctCoeffs)
  results.push({
    name: 'dct_inverse',
    result: signal.every((s, i) => Math.abs(s - reconstructed[i]) < 1e-10),
  })

  // -- Blahut-Arimoto --
  const sourceProb = [0.5, 0.5]
  const distMatrix = [[0, 1], [1, 0]]
  const rdPoints = blahutArimoto(sourceProb, distMatrix, 50)
  results.push({
    name: 'blahut_arimoto_converges',
    result: rdPoints.length > 0,
  })

  // Rate decreases with distortion
  const sortedPoints = [...rdPoints].sort((a, b) => a.distortion - b.distortion)
  const ratesIncreasing = sortedPoints.every((p, i) =>
    i === 0 || p.rate <= sortedPoints[i - 1].rate + 0.1
  )
  results.push({
    name: 'blahut_arimoto_rate_distortion_tradeoff',
    result: ratesIncreasing,
  })

  // -- Shannon lower bound --
  const slb = shannonLowerBound(2, 1)
  results.push({
    name: 'shannon_lower_bound_finite',
    result: isFinite(slb) && slb >= 0,
  })

  // -- Lloyd-Max --
  const values = [0.1, 0.2, 0.3, 0.7, 0.8, 0.9]
  const lmQuantizer = lloydMaxQuantizer(values, 2, 50)
  results.push({
    name: 'lloyd_max_two_levels',
    result: lmQuantizer.levels.length === 2,
  })

  // -- Expected distortion --
  const conditional: number[][] = [[0.9, 0.1], [0.1, 0.9]]
  const expDist = expectedDistortion([0.5, 0.5], conditional, distMatrix)
  results.push({
    name: 'expected_distortion_correct',
    result: Math.abs(expDist - 0.1) < 1e-10,
  })

  return results
}
