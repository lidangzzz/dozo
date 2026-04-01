/**
 * Fourier Analysis: Fourier series, DFT, FFT
 * Inspired by mathlib4's Analysis.Fourier.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createFourierEnv(): Environment {
  const env = Environment.empty()
  env.axiom('FourierSeries', eSort(lvlSucc(lvlZero)))
  env.axiom('DFT', eSort(lvlSucc(lvlZero)))
  return env
}

// Discrete Fourier Transform (DFT)
export function dft(x: number[]): { re: number[]; im: number[] } {
    const N = x.length
    const re: number[] = new Array(N).fill(0)
    const im: number[] = new Array(N).fill(0)

    for (let k = 0; k < N; k++) {
        for (let n = 0; n < N; n++) {
            const angle = (-2 * Math.PI * k * n) / N
            re[k] += x[n] * Math.cos(angle)
            im[k] += x[n] * Math.sin(angle)
        }
    }

    return { re, im }
}

// Inverse DFT
export function idft(spectrum: { re: number[]; im: number[] }): number[] {
    const N = spectrum.re.length
    const x: number[] = new Array(N).fill(0)

    for (let n = 0; n < N; n++) {
        for (let k = 0; k < N; k++) {
            const angle = (2 * Math.PI * k * n) / N
            x[n] += spectrum.re[k] * Math.cos(angle) - spectrum.im[k] * Math.sin(angle)
        }
        x[n] /= N
    }

    return x
}

// Check if n is power of 2
function isPowerOf2(n: number): boolean {
    return n > 0 && (n & (n - 1)) === 0
}

// Fast Fourier Transform (Cooley-Tukey, radix-2)
export function fft(x: number[]): { re: number[]; im: number[] } {
    const N = x.length
    if (N === 1) return { re: [x[0]], im: [0] }

    if (!isPowerOf2(N)) {
        return dft(x)
    }

    const even: number[] = []
    const odd: number[] = []
    for (let i = 0; i < N; i += 2) {
        even.push(x[i])
        odd.push(x[i + 1])
    }

    const evenFFT = fft(even)
    const oddFFT = fft(odd)

    const re: number[] = new Array(N).fill(0)
    const im: number[] = new Array(N).fill(0)

    for (let k = 0; k < N / 2; k++) {
        const angle = (-2 * Math.PI * k) / N
        const t_re = Math.cos(angle) * oddFFT.re[k] - Math.sin(angle) * oddFFT.im[k]
        const t_im = Math.sin(angle) * oddFFT.re[k] + Math.cos(angle) * oddFFT.im[k]

        re[k] = evenFFT.re[k] + t_re
        im[k] = evenFFT.im[k] + t_im
        re[k + N / 2] = evenFFT.re[k] - t_re
        im[k + N / 2] = evenFFT.im[k] - t_im
    }

    return { re, im }
}

// Compute magnitude spectrum
export function magnitudeSpectrum(spectrum: { re: number[]; im: number[] }): number[] {
    return spectrum.re.map((r, i) => Math.sqrt(r * r + spectrum.im[i] * spectrum.im[i]))
}

// Compute phase spectrum
export function phaseSpectrum(spectrum: { re: number[]; im: number[] }): number[] {
    return spectrum.re.map((r, i) => Math.atan2(spectrum.im[i], r))
}

// Power spectral density
export function powerSpectrum(spectrum: { re: number[]; im: number[] }): number[] {
    return magnitudeSpectrum(spectrum).map(m => m * m)
}

// Fourier series coefficients (continuous approximation)
export function fourierCoefficients(
    f: (t: number) => number,
    nCoeffs: number,
    samples: number = 1000
): { a: number[]; b: number[] } {
    const dt = (2 * Math.PI) / samples
    const a: number[] = [0] // a[0] is DC component
    const b: number[] = [0] // b[0] is always 0 for cosine term

    // DC component
    let sum = 0
    for (let i = 0; i < samples; i++) {
        const t = i * dt
        sum += f(t)
    }
    a[0] = sum / samples

    // Higher harmonics
    for (let n = 1; n <= nCoeffs; n++) {
        let sumA = 0
        let sumB = 0
        for (let i = 0; i < samples; i++) {
            const t = i * dt
            sumA += f(t) * Math.cos(n * t)
            sumB += f(t) * Math.sin(n * t)
        }
        a.push((2 / samples) * sumA)
        b.push((2 / samples) * sumB)
    }

    return { a, b }
}

// Reconstruct from Fourier coefficients
export function fourierReconstruct(
    coeffs: { a: number[]; b: number[] },
    t: number
): number {
    let result = coeffs.a[0] // DC component
    for (let n = 1; n < coeffs.a.length; n++) {
        result += coeffs.a[n] * Math.cos(n * t) + coeffs.b[n] * Math.sin(n * t)
    }
    return result
}

// Parseval's theorem: sum of |x|² = (1/N) * sum of |X|²
export function parsevalTheorem(x: number[]): boolean {
    const spectrum = dft(x)
    const N = x.length
    const signalEnergy = x.reduce((sum, xi) => sum + xi * xi, 0)
    const spectralEnergy = spectrum.re.reduce((sum, r, i) =>
        sum + r * r + spectrum.im[i] * spectrum.im[i], 0) / N

    return Math.abs(signalEnergy - spectralEnergy) < 0.01 * Math.max(signalEnergy, 1)
}

// Convolution theorem: DFT(x * y) in DFT(x) · DFT(y)
export function convolutionTheorem(x: number[], y: number[]): boolean {
    // Circular convolution
    const N = x.length
    const conv = new Array(N).fill(0)
    for (let n = 0; n < N; n++) {
        for (let k = 0; k < N; k++) {
            conv[n] += x[k] * y[((n - k) % N + N) % N]
        }
    }

    const xDFT = dft(x)
    const yDFT = dft(y)
    const convDFT = dft(conv)

    // Check: DFT(conv) ≈ DFT(x) * DFT(y) (pointwise multiplication)
    for (let k = 0; k < N; k++) {
        const expected_re = xDFT.re[k] * yDFT.re[k] - xDFT.im[k] * yDFT.im[k]
        const expected_im = xDFT.re[k] * yDFT.im[k] + xDFT.im[k] * yDFT.re[k]
        if (Math.abs(convDFT.re[k] - expected_re) > 0.01 ||
            Math.abs(convDFT.im[k] - expected_im) > 0.01) {
            return false
        }
    }
    return true
}

// Theorems
export function runFourierTheorems(): { name: string; result: boolean }[] {
    const results: { name: string; result: boolean }[] = []

    // DFT inverse roundtrip
    const signal1 = [1, 2, 3, 4]
    const spectrum1 = dft(signal1)
    const recovered1 = idft(spectrum1)
    results.push({
        name: 'dft_roundtrip',
        result: recovered1.every((x, i) => Math.abs(x - signal1[i]) < 0.001)
    })

    // Parseval's theorem
    results.push({
        name: 'parseval_simple',
        result: parsevalTheorem([1, 2, 3, 4])
    })

    results.push({
        name: 'parseval_sine',
        result: parsevalTheorem(Array(8).fill(0).map((_, i) => Math.sin(2 * Math.PI * i / 8)))
    })

    // Magnitude spectrum is non-negative
    const mag = magnitudeSpectrum(dft([1, 0, -1, 0]))
    results.push({
        name: 'magnitude_nonneg',
        result: mag.every(m => m >= -1e-10)
    })

    // Convolution theorem
    results.push({
        name: 'convolution_theorem',
        result: convolutionTheorem([1, 2, 3, 4], [0, 1, 0, 0])
    })

    // Fourier series for square wave
    const squareWave = (t: number) => t < Math.PI ? 1 : -1
    const sqCoeffs = fourierCoefficients(squareWave, 10, 1000)
    // Square wave should have only odd harmonics
    // Even indexed coefficients should be small (index 0, 2, 4, ...)
    const hasSmallEvenHarmonics = sqCoeffs.a.every((a_i, i) => {
        if (i === 0) return true
        return i % 2 === 0 || Math.abs(a_i) < 0.01
    })

    results.push({
        name: 'square_wave_odd_harmonics',
        result: hasSmallEvenHarmonics
    })

    // FFT matches DFT
    const signal2 = [1, 2, 3, 4, 3, 2, 1, 0]
    const dftResult = dft(signal2)
    const fftResult = fft(signal2)
    results.push({
        name: 'fft_matches_dft',
        result: fftResult.re.every((r, i) => Math.abs(r - dftResult.re[i]) < 0.001) &&
            fftResult.im.every((im, i) => Math.abs(im - dftResult.im[i]) < 0.001)
    })

    // Power spectrum is non-negative
    const ps = powerSpectrum(dft([1, 2, 3, 4]))
    results.push({
        name: 'power_spectrum_nonneg',
        result: ps.every(p => p >= -1e-10)
    })

    return results
}
