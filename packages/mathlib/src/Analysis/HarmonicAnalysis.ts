/**
 * Harmonic Analysis: Spherical harmonics, wavelets, Fourier series on groups
 * Inspired by mathlib4's Analysis.Fourier.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createHarmonicAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SphericalHarmonic', eSort(lvlSucc(lvlZero)))
  env.axiom('Wavelet', eSort(lvlSucc(lvlZero)))
  env.axiom('FourierTransform', eSort(lvlSucc(lvlZero)))
  return env
}

// Associated Legendre polynomial P_l^m(x)
export function associatedLegendre(l: number, m: number, x: number): number {
  // Use recurrence: P_m^m = (-1)^m (2m-1)!! (1-x^2)^{m/2}
  if (m === 0 && l === 0) return 1
  if (l < Math.abs(m)) return 0

  let pmm = 1.0
  if (m > 0) {
    const somx2 = Math.sqrt((1 - x) * (1 + x))
    let fact = 1.0
    for (let i = 1; i <= m; i++) {
      pmm *= -fact * somx2
      fact += 2.0
    }
  }

  if (l === m) return pmm

  let pmmp1 = x * (2 * m + 1) * pmm
  if (l === m + 1) return pmmp1

  let pll = 0.0
  for (let ll = m + 2; ll <= l; ll++) {
    pll = (x * (2 * ll - 1) * pmmp1 - (ll + m - 1) * pmm) / (ll - m)
    pmm = pmmp1
    pmmp1 = pll
  }

  return pll
}

// Real spherical harmonic Y_l^m(theta, phi)
export function sphericalHarmonic(l: number, m: number, theta: number, phi: number): number {
  const absM = Math.abs(m)
  const plm = associatedLegendre(l, absM, Math.cos(theta))

  // Normalization
  let norm = Math.sqrt((2 * l + 1) / (4 * Math.PI))
  for (let i = l - absM + 1; i <= l + absM; i++) {
    norm /= Math.sqrt(i)
  }

  if (m > 0) {
    return norm * Math.SQRT2 * plm * Math.cos(m * phi)
  } else if (m < 0) {
    return norm * Math.SQRT2 * plm * Math.sin(absM * phi)
  }
  return norm * plm
}

// Spherical harmonic normalization: integral |Y_l^m|^2 dOmega = 1
export function sphericalHarmonicNormalization(l: number, m: number): number {
  const nSamples = 100
  let integral = 0
  const dTheta = Math.PI / nSamples
  const dPhi = 2 * Math.PI / nSamples

  for (let i = 0; i < nSamples; i++) {
    const theta = (i + 0.5) * dTheta
    for (let j = 0; j < nSamples; j++) {
      const phi = (j + 0.5) * dPhi
      const Y = sphericalHarmonic(l, m, theta, phi)
      integral += Y * Y * Math.sin(theta) * dTheta * dPhi
    }
  }
  return integral
}

// Orthogonality of spherical harmonics
export function sphericalHarmonicOrthogonality(
  l1: number, m1: number, l2: number, m2: number
): boolean {
  const nSamples = 50
  let integral = 0
  const dTheta = Math.PI / nSamples
  const dPhi = 2 * Math.PI / nSamples

  for (let i = 0; i < nSamples; i++) {
    const theta = (i + 0.5) * dTheta
    for (let j = 0; j < nSamples; j++) {
      const phi = (j + 0.5) * dPhi
      const Y1 = sphericalHarmonic(l1, m1, theta, phi)
      const Y2 = sphericalHarmonic(l2, m2, theta, phi)
      integral += Y1 * Y2 * Math.sin(theta) * dTheta * dPhi
    }
  }

  if (l1 === l2 && m1 === m2) {
    return Math.abs(integral - 1) < 0.05
  }
  return Math.abs(integral) < 0.05
}

// Haar wavelet
export function haarWavelet(t: number): number {
  if (t >= 0 && t < 0.5) return 1
  if (t >= 0.5 && t < 1) return -1
  return 0
}

export function haarScaling(t: number): number {
  if (t >= 0 && t < 1) return 1
  return 0
}

// Haar wavelet transform
export function haarTransform(signal: number[]): number[] {
  let n = signal.length
  let result = [...signal]

  while (n > 1) {
    n = n / 2
    const temp: number[] = new Array(signal.length).fill(0)
    for (let i = 0; i < n; i++) {
      temp[i] = (result[2 * i] + result[2 * i + 1]) / Math.SQRT2
      temp[n + i] = (result[2 * i] - result[2 * i + 1]) / Math.SQRT2
    }
    for (let i = 0; i < 2 * n; i++) {
      result[i] = temp[i]
    }
  }

  return result
}

// Inverse Haar wavelet transform
export function inverseHaarTransform(coeffs: number[]): number[] {
  let n = 1
  let result = [...coeffs]

  while (n < coeffs.length) {
    const temp: number[] = new Array(coeffs.length).fill(0)
    for (let i = 0; i < n; i++) {
      temp[2 * i] = (result[i] + result[n + i]) / Math.SQRT2
      temp[2 * i + 1] = (result[i] - result[n + i]) / Math.SQRT2
    }
    for (let i = 0; i < 2 * n; i++) {
      result[i] = temp[i]
    }
    n = 2 * n
  }

  return result
}

// Parseval's theorem for wavelets: energy is preserved
export function waveletParseval(signal: number[]): boolean {
  const coeffs = haarTransform(signal)
  const signalEnergy = signal.reduce((s, x) => s + x * x, 0)
  const coeffEnergy = coeffs.reduce((s, x) => s + x * x, 0)
  return Math.abs(signalEnergy - coeffEnergy) < 1e-8 * Math.max(signalEnergy, 1)
}

// Discrete cosine transform (DCT-II)
export function dct(x: number[]): number[] {
  const N = x.length
  const result: number[] = new Array(N).fill(0)

  for (let k = 0; k < N; k++) {
    let sum = 0
    for (let n = 0; n < N; n++) {
      sum += x[n] * Math.cos(Math.PI * (2 * n + 1) * k / (2 * N))
    }
    result[k] = sum
  }

  return result
}

// Inverse DCT (DCT-III)
export function idct(X: number[]): number[] {
  const N = X.length
  const result: number[] = new Array(N).fill(0)

  for (let n = 0; n < N; n++) {
    let sum = X[0] / 2
    for (let k = 1; k < N; k++) {
      sum += X[k] * Math.cos(Math.PI * (2 * n + 1) * k / (2 * N))
    }
    result[n] = sum / N * 2
  }

  return result
}

// DCT roundtrip
export function dctRoundtrip(signal: number[]): boolean {
  const coeffs = dct(signal)
  const recovered = idct(coeffs)
  return recovered.every((x, i) => Math.abs(x - signal[i]) < 0.01)
}

// Theorems
export function runHarmonicAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Spherical harmonic Y_0^0 is constant
  const Y00 = sphericalHarmonic(0, 0, Math.PI / 4, Math.PI / 4)
  results.push({
    name: 'Y00_constant',
    result: Math.abs(Y00 - 1 / (2 * Math.sqrt(Math.PI))) < 1e-8
  })

  // Spherical harmonic normalization Y_1^0
  const norm10 = sphericalHarmonicNormalization(1, 0)
  results.push({
    name: 'Y10_normalization',
    result: Math.abs(norm10 - 1) < 0.05
  })

  // Orthogonality Y_0^0 and Y_1^0
  results.push({
    name: 'orthogonality_00_10',
    result: sphericalHarmonicOrthogonality(0, 0, 1, 0)
  })

  // Orthogonality Y_1^0 and Y_1^1
  results.push({
    name: 'orthogonality_10_11',
    result: sphericalHarmonicOrthogonality(1, 0, 1, 1)
  })

  // Haar wavelet is zero mean
  let haarSum = 0
  for (let i = 0; i < 100; i++) {
    haarSum += haarWavelet(i / 100)
  }
  results.push({
    name: 'haar_zero_mean',
    result: Math.abs(haarSum / 100) < 0.01
  })

  // Haar wavelet orthogonality: psi(t) and psi(2t-1) are orthogonal
  // psi(t) is nonzero on [0,1], psi(2t-1) is nonzero on [0.5, 1]
  let haarOrth = 0
  for (let i = 0; i < 200; i++) {
    const t = i / 200
    // Scale 0 wavelet on [0,1] and scale 1 wavelet on [0, 0.5]
    haarOrth += haarWavelet(t) * haarWavelet(2 * t) / 200
  }
  results.push({
    name: 'haar_orthogonality',
    result: Math.abs(haarOrth) < 0.01
  })

  // Haar transform roundtrip
  const signal1 = [1, 2, 3, 4, 5, 6, 7, 8]
  const coeffs1 = haarTransform(signal1)
  const recovered1 = inverseHaarTransform(coeffs1)
  results.push({
    name: 'haar_roundtrip',
    result: recovered1.every((x, i) => Math.abs(x - signal1[i]) < 1e-8)
  })

  // Wavelet Parseval's theorem
  results.push({
    name: 'wavelet_parseval',
    result: waveletParseval([1, 2, 3, 4, 5, 6, 7, 8])
  })

  // DCT roundtrip
  results.push({
    name: 'dct_roundtrip',
    result: dctRoundtrip([1, 2, 3, 4])
  })

  // Haar scaling function has integral 1
  let scalingIntegral = 0
  for (let i = 0; i < 100; i++) {
    scalingIntegral += haarScaling(i / 100) / 100
  }
  results.push({
    name: 'scaling_integral',
    result: Math.abs(scalingIntegral - 1) < 0.01
  })

  return results
}
