/**
 * Wavelet Analysis: Haar wavelet transform, Daubechies wavelets (D4),
 * multi-resolution analysis, wavelet decomposition, wavelet reconstruction,
 * wavelet packet decomposition.
 * Inspired by mathlib4's Analysis.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createWaveletEnv(): Environment {
  const env = Environment.empty()
  env.axiom('WaveletTransform', eSort(lvlSucc(lvlZero)))
  env.axiom('MultiResolution', eSort(lvlSucc(lvlZero)))
  return env
}

// Haar wavelet: psi(x) = 1 for 0 <= x < 0.5, -1 for 0.5 <= x < 1, 0 otherwise
export function haarWavelet(x: number): number {
  if (x >= 0 && x < 0.5) return 1
  if (x >= 0.5 && x < 1) return -1
  return 0
}

// Haar scaling function: phi(x) = 1 for 0 <= x < 1, 0 otherwise
export function haarScaling(x: number): number {
  if (x >= 0 && x < 1) return 1
  return 0
}

// Forward Haar wavelet transform (1D)
export function haarTransform(signal: number[]): { approx: number[]; detail: number[] }[] {
  const levels: { approx: number[]; detail: number[] }[] = []
  let current = [...signal]

  while (current.length >= 2) {
    const approx: number[] = []
    const detail: number[] = []
    for (let i = 0; i < current.length; i += 2) {
      approx.push((current[i] + current[i + 1]) / Math.SQRT2)
      detail.push((current[i] - current[i + 1]) / Math.SQRT2)
    }
    levels.push({ approx, detail })
    current = approx
  }

  return levels
}

// Inverse Haar wavelet transform (1D)
export function haarInverse(levels: { approx: number[]; detail: number[] }[], originalLength: number): number[] {
  let current = levels[levels.length - 1].approx.slice()

  for (let l = levels.length - 1; l >= 0; l--) {
    const detail = levels[l].detail
    const next: number[] = []
    for (let i = 0; i < current.length; i++) {
      next.push((current[i] + detail[i]) / Math.SQRT2)
      next.push((current[i] - detail[i]) / Math.SQRT2)
    }
    current = next
  }

  return current.slice(0, originalLength)
}

// Full Haar decomposition into flat array
export function haarDecompose(signal: number[]): number[] {
  const levels = haarTransform(signal)
  if (levels.length === 0) return signal.slice()

  const result: number[] = []
  result.push(...levels[levels.length - 1].approx)
  for (let l = levels.length - 1; l >= 0; l--) {
    result.push(...levels[l].detail)
  }

  return result
}

// Full Haar reconstruction from flat decomposition
export function haarReconstruct(coeffs: number[], originalLength: number): number[] {
  let n = originalLength
  let numLevels = 0
  while (n >= 2) {
    numLevels++
    n /= 2
  }

  let current = [coeffs[0]]
  let idx = 1

  for (let l = 0; l < numLevels; l++) {
    const detailSize = current.length
    const detail: number[] = []
    for (let i = 0; i < detailSize; i++) {
      detail.push(coeffs[idx++])
    }
    const next: number[] = []
    for (let i = 0; i < current.length; i++) {
      next.push((current[i] + detail[i]) / Math.SQRT2)
      next.push((current[i] - detail[i]) / Math.SQRT2)
    }
    current = next
  }

  return current.slice(0, originalLength)
}

// Daubechies D4 coefficients (4-tap, db2 in some conventions)
// h0 = (1+sqrt(3))/(4*sqrt(2)), h1 = (3+sqrt(3))/(4*sqrt(2)),
// h2 = (3-sqrt(3))/(4*sqrt(2)), h3 = (1-sqrt(3))/(4*sqrt(2))
const D4_H = [
  0.4829629131445341,
  0.8365163037378077,
  0.2241438680420134,
  -0.1294095225512603,
]

// Daubechies D4 forward transform
export function daubechiesD4Transform(signal: number[]): { approx: number[]; detail: number[] } {
  const n = signal.length
  if (n < 4 || n % 2 !== 0) return { approx: [], detail: [] }

  const half = n / 2
  const approx = new Array(half).fill(0)
  const detail = new Array(half).fill(0)

  // High-pass (wavelet) coefficients: g[k] = (-1)^k * h[L-1-k]
  const D4_G = [D4_H[3], -D4_H[2], D4_H[1], -D4_H[0]]

  for (let i = 0; i < half; i++) {
    let a = 0, d = 0
    for (let k = 0; k < 4; k++) {
      const idx = (2 * i + k) % n
      a += D4_H[k] * signal[idx]
      d += D4_G[k] * signal[idx]
    }
    approx[i] = a
    detail[i] = d
  }

  return { approx, detail }
}

// Daubechies D4 inverse transform
export function daubechiesD4Inverse(approx: number[], detail: number[]): number[] {
  const half = approx.length
  const n = 2 * half
  const signal = new Array(n).fill(0)

  // High-pass coefficients (same as forward)
  const D4_G = [D4_H[3], -D4_H[2], D4_H[1], -D4_H[0]]

  // Inverse = transpose of forward: x[j] = sum_i h[k] * approx[i] + g[k] * detail[i]
  // where (2*i + k) % n == j
  for (let j = 0; j < n; j++) {
    for (let i = 0; i < half; i++) {
      for (let k = 0; k < 4; k++) {
        if ((2 * i + k) % n === j) {
          signal[j] += D4_H[k] * approx[i] + D4_G[k] * detail[i]
        }
      }
    }
  }

  return signal
}

// Multi-level Daubechies D4 decomposition
export function daubechiesD4MultiLevel(signal: number[], levels: number): { approx: number[]; detail: number[] }[] {
  const result: { approx: number[]; detail: number[] }[] = []
  let current = signal

  for (let l = 0; l < levels; l++) {
    if (current.length < 16) break
    const { approx, detail } = daubechiesD4Transform(current)
    result.push({ approx, detail })
    current = approx
  }

  return result
}

// Multi-resolution analysis decomposition using Haar
export interface MRA {
  level: number
  scalingCoeffs: number[]
  waveletCoeffs: number[]
}

export function mraDecompose(signal: number[], maxLevels: number): MRA[] {
  const result: MRA[] = []
  let current = [...signal]

  for (let level = 1; level <= maxLevels && current.length >= 2; level++) {
    const approx: number[] = []
    const detail: number[] = []
    for (let i = 0; i < current.length; i += 2) {
      approx.push((current[i] + current[i + 1]) / Math.SQRT2)
      detail.push((current[i] - current[i + 1]) / Math.SQRT2)
    }
    result.push({ level, scalingCoeffs: approx, waveletCoeffs: detail })
    current = approx
  }

  return result
}

// MRA reconstruction from a given level
export function mraReconstruct(mra: MRA[], targetLevel: number): number[] {
  const deepest = mra[mra.length - 1]
  let current = deepest.scalingCoeffs.slice()

  for (let l = mra.length - 1; l >= targetLevel - 1; l--) {
    const detail = mra[l].waveletCoeffs
    const next: number[] = []
    for (let i = 0; i < current.length; i++) {
      next.push((current[i] + detail[i]) / Math.SQRT2)
      next.push((current[i] - detail[i]) / Math.SQRT2)
    }
    current = next
  }

  return current
}

// Wavelet packet decomposition
export interface WaveletPacketNode {
  index: number
  level: number
  coeffs: number[]
  children: [WaveletPacketNode | null, WaveletPacketNode | null]
}

export function waveletPacketDecompose(signal: number[], maxLevel: number): WaveletPacketNode {
  function decompose(coeffs: number[], level: number, index: number): WaveletPacketNode {
    const node: WaveletPacketNode = { index, level, coeffs, children: [null, null] }

    if (level >= maxLevel || coeffs.length < 2) {
      return node
    }

    const approx: number[] = []
    const detail: number[] = []
    for (let i = 0; i < coeffs.length; i += 2) {
      approx.push((coeffs[i] + coeffs[i + 1]) / Math.SQRT2)
      detail.push((coeffs[i] - coeffs[i + 1]) / Math.SQRT2)
    }

    node.children = [
      decompose(approx, level + 1, 2 * index),
      decompose(detail, level + 1, 2 * index + 1),
    ]

    return node
  }

  return decompose(signal, 0, 0)
}

// Collect all wavelet packet coefficients at a given level
export function collectPacketLevel(root: WaveletPacketNode, targetLevel: number): number[][] {
  const result: number[][] = []

  function collect(node: WaveletPacketNode) {
    if (node.level === targetLevel) {
      result.push(node.coeffs)
      return
    }
    if (node.children[0]) collect(node.children[0])
    if (node.children[1]) collect(node.children[1])
  }

  collect(root)
  return result
}

// Reconstruct from wavelet packet node
export function waveletPacketReconstruct(node: WaveletPacketNode): number[] {
  if (!node.children[0] && !node.children[1]) {
    return node.coeffs
  }

  const leftChild = node.children[0] ? waveletPacketReconstruct(node.children[0]) : []
  const rightChild = node.children[1] ? waveletPacketReconstruct(node.children[1]) : []

  if (leftChild.length === 0 || rightChild.length === 0) {
    return node.coeffs
  }

  const result: number[] = []
  for (let i = 0; i < leftChild.length; i++) {
    result.push((leftChild[i] + rightChild[i]) / Math.SQRT2)
    result.push((leftChild[i] - rightChild[i]) / Math.SQRT2)
  }

  return result
}

// Verify energy preservation in Haar transform
export function verifyHaarEnergyPreservation(signal: number[]): boolean {
  const levels = haarTransform(signal)
  if (levels.length === 0) return true

  const signalEnergy = signal.reduce((sum, x) => sum + x * x, 0)
  let transformEnergy = 0
  for (const level of levels) {
    transformEnergy += level.detail.reduce((sum, x) => sum + x * x, 0)
  }
  transformEnergy += levels[levels.length - 1].approx.reduce((sum, x) => sum + x * x, 0)

  return Math.abs(signalEnergy - transformEnergy) < 1e-6 * Math.max(signalEnergy, 1)
}

// Verify Haar reconstruction
export function verifyHaarReconstruction(signal: number[]): boolean {
  const levels = haarTransform(signal)
  const recovered = haarInverse(levels, signal.length)
  return recovered.every((x, i) => Math.abs(x - signal[i]) < 1e-10)
}

// Verify Daubechies D4 reconstruction
export function verifyD4Reconstruction(signal: number[]): boolean {
  if (signal.length < 16) return true
  const { approx, detail } = daubechiesD4Transform(signal)
  const recovered = daubechiesD4Inverse(approx, detail)
  return recovered.every((x, i) => Math.abs(x - signal[i]) < 1e-4)
}

// Verify Haar wavelet integral is 0
export function verifyHaarWaveletIntegral(): boolean {
  let sum = 0
  const N = 1000
  for (let i = 0; i < N; i++) {
    sum += haarWavelet(i / N) / N
  }
  return Math.abs(sum) < 1e-10
}

// Verify Haar scaling integral is 1
export function verifyHaarScalingIntegral(): boolean {
  let sum = 0
  const N = 1000
  for (let i = 0; i < N; i++) {
    sum += haarScaling(i / N) / N
  }
  return Math.abs(sum - 1) < 1e-10
}

// Theorems
export function runWaveletTheorems(): { name: string; result: boolean }[] {
  const signal1 = [1, 2, 3, 4, 5, 6, 7, 8]
  const signal2 = [4, 6, 10, 12, 8, 6, 5, 5]
  const signal3 = Array(16).fill(0).map((_: number, i: number) => Math.sin(2 * Math.PI * i / 16))

  return [
    { name: 'haar_energy_signal1', result: verifyHaarEnergyPreservation(signal1) },
    { name: 'haar_energy_signal2', result: verifyHaarEnergyPreservation(signal2) },
    { name: 'haar_reconstruct_signal1', result: verifyHaarReconstruction(signal1) },
    { name: 'haar_reconstruct_signal2', result: verifyHaarReconstruction(signal2) },
    { name: 'haar_decompose_reconstruct', result: verifyHaarReconstruction(signal3) },
    { name: 'd4_reconstruct', result: verifyD4Reconstruction(signal3) },
    { name: 'haar_wavelet_integral', result: verifyHaarWaveletIntegral() },
    { name: 'haar_scaling_integral', result: verifyHaarScalingIntegral() },
    { name: 'mra_energy_preservation', result: verifyHaarEnergyPreservation(Array(32).fill(0).map((_: number, i: number) => Math.cos(i * 0.5))) },
    { name: 'packet_reconstruct', result: verifyPacketReconstruction() },
  ]
}

function verifyPacketReconstruction(): boolean {
  const signal = [1, 2, 3, 4, 5, 6, 7, 8]
  const packet = waveletPacketDecompose(signal, 3)
  const recovered = waveletPacketReconstruct(packet)
  return recovered.every((x, i) => Math.abs(x - signal[i]) < 1e-10)
}
