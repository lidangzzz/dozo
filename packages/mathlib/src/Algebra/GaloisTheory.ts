/**
 * Galois Theory: Field extensions, polynomial operations, constructibility
 * Inspired by mathlib4's FieldTheory.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createGaloisTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('FieldExtension', eSort(lvlSucc(lvlZero)))
  env.axiom('GaloisGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('SplittingField', eSort(lvlSucc(lvlZero)))
  return env
}

// Polynomial operations (coefficients: index = degree, lowest degree first)
export function polyEval(coeffs: number[], x: number): number {
  let result = 0
  let power = 1
  for (let i = 0; i < coeffs.length; i++) {
    result += coeffs[i] * power
    power *= x
  }
  return result
}

export function polyDegree(coeffs: number[]): number {
  for (let i = coeffs.length - 1; i >= 0; i--) {
    if (Math.abs(coeffs[i]) > 1e-10) return i
  }
  return -1 // zero polynomial
}

export function polyAdd(a: number[], b: number[]): number[] {
  const len = Math.max(a.length, b.length)
  const result: number[] = new Array(len).fill(0)
  for (let i = 0; i < len; i++) {
    result[i] = (a[i] || 0) + (b[i] || 0)
  }
  return result
}

export function polySub(a: number[], b: number[]): number[] {
  const len = Math.max(a.length, b.length)
  const result: number[] = new Array(len).fill(0)
  for (let i = 0; i < len; i++) {
    result[i] = (a[i] || 0) - (b[i] || 0)
  }
  return result
}

export function polyMul(a: number[], b: number[]): number[] {
  const result: number[] = new Array(a.length + b.length - 1).fill(0)
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) {
      result[i + j] += a[i] * b[j]
    }
  }
  return result
}

export function polyScale(c: number, p: number[]): number[] {
  return p.map(coef => c * coef)
}

// Polynomial derivative
export function polyDerivative(coeffs: number[]): number[] {
  if (coeffs.length <= 1) return [0]
  const result: number[] = []
  for (let i = 1; i < coeffs.length; i++) {
    result.push(i * coeffs[i])
  }
  return result
}

// Polynomial division: returns { quotient, remainder }
export function polyDiv(dividend: number[], divisor: number[]): { quotient: number[]; remainder: number[] } {
  const divisorDeg = polyDegree(divisor)
  if (divisorDeg < 0) throw new Error('Division by zero polynomial')

  let rem = [...dividend]
  const quotLen = Math.max(0, rem.length - divisor.length + 1)
  const quotient: number[] = new Array(quotLen).fill(0)

  while (true) {
    const remDeg = polyDegree(rem)
    if (remDeg < divisorDeg || remDeg < 0) break

    const shift = remDeg - divisorDeg
    const coeff = rem[remDeg] / divisor[divisorDeg]
    quotient[shift] = coeff

    for (let i = 0; i <= divisorDeg; i++) {
      rem[shift + i] -= coeff * divisor[i]
    }

    // Trim trailing zeros
    while (rem.length > 1 && Math.abs(rem[rem.length - 1]) < 1e-12) {
      rem.pop()
    }
  }

  return { quotient, remainder: rem }
}

// Polynomial GCD (Euclidean algorithm)
export function polyGCD(a: number[], b: number[]): number[] {
  // Make monic-like: work with numeric coefficients
  let x = normalizePoly(a)
  let y = normalizePoly(b)

  while (polyDegree(y) >= 0) {
    const { remainder } = polyDiv(x, y)
    x = y
    y = normalizePoly(remainder)
  }

  return x
}

// Normalize polynomial (remove trailing near-zero coefficients)
function normalizePoly(p: number[]): number[] {
  const result = [...p]
  while (result.length > 1 && Math.abs(result[result.length - 1]) < 1e-10) {
    result.pop()
  }
  return result
}

// Make polynomial monic (leading coefficient = 1)
export function polyMakeMonic(p: number[]): number[] {
  const deg = polyDegree(p)
  if (deg < 0) return [0]
  const lc = p[deg]
  return p.map(c => c / lc)
}

// Find real roots numerically (using Newton's method + rational root theorem for integer polynomials)
export function findRealRoots(coeffs: number[], tol: number = 1e-8): number[] {
  const deg = polyDegree(coeffs)
  if (deg <= 0) return []
  if (deg === 1) return [-coeffs[0] / coeffs[1]]
  if (deg === 2) {
    const a = coeffs[2], b = coeffs[1], c = coeffs[0]
    const disc = b * b - 4 * a * c
    if (disc < -tol) return []
    if (Math.abs(disc) < tol) return [-b / (2 * a)]
    const sqrtDisc = Math.sqrt(Math.max(0, disc))
    return [(-b - sqrtDisc) / (2 * a), (-b + sqrtDisc) / (2 * a)]
  }

  // Try rational root theorem first for integer polynomials
  const allInteger = coeffs.every(c => Math.abs(c - Math.round(c)) < 1e-10)
  const roots: number[] = []

  if (allInteger) {
    const intCoeffs = coeffs.map(c => Math.round(c))
    const lc = Math.abs(intCoeffs[polyDegree(intCoeffs)])
    const cc = Math.abs(intCoeffs[0])
    if (cc !== 0 && lc !== 0) {
      const factorsN = divisors(Math.abs(cc))
      const factorsD = divisors(Math.abs(lc))
      for (const p of factorsN) {
        for (const q of factorsD) {
          for (const sign of [1, -1]) {
            const r = sign * p / q
            if (Math.abs(polyEval(coeffs, r)) < tol) {
              if (!roots.some(root => Math.abs(root - r) < tol)) {
                roots.push(r)
              }
            }
          }
        }
      }
    }
  }

  // Also use numerical root finding via companion matrix eigenvalues
  const companionRoots = companionEigenvalues(coeffs)
  for (const r of companionRoots) {
    if (Math.abs(r.imaginary) < 0.01) { // Real root
      const realRoot = r.real
      if (!roots.some(root => Math.abs(root - realRoot) < tol)) {
        roots.push(realRoot)
      }
    }
  }

  return roots.sort((a, b) => a - b)
}

// Divisors of n
function divisors(n: number): number[] {
  if (n === 0) return [0]
  const result: number[] = []
  for (let i = 1; i <= Math.sqrt(n); i++) {
    if (n % i === 0) {
      result.push(i)
      if (i !== n / i) result.push(n / i)
    }
  }
  return result.sort((a, b) => a - b)
}

// Companion matrix eigenvalues (for root finding)
function companionEigenvalues(coeffs: number[]): { real: number; imaginary: number }[] {
  const deg = polyDegree(coeffs)
  if (deg <= 0) return []
  if (deg === 1) return [{ real: -coeffs[0] / coeffs[1], imaginary: 0 }]
  if (deg === 2) {
    const a = coeffs[2], b = coeffs[1], c = coeffs[0]
    const disc = b * b - 4 * a * c
    if (disc >= 0) {
      const sqrtDisc = Math.sqrt(disc)
      return [
        { real: (-b - sqrtDisc) / (2 * a), imaginary: 0 },
        { real: (-b + sqrtDisc) / (2 * a), imaginary: 0 }
      ]
    } else {
      const sqrtDisc = Math.sqrt(-disc)
      return [
        { real: -b / (2 * a), imaginary: -sqrtDisc / (2 * a) },
        { real: -b / (2 * a), imaginary: sqrtDisc / (2 * a) }
      ]
    }
  }

  // For degree >= 3, use numerical eigenvalue estimation
  // Simple approach: evaluate at many points and find sign changes
  const roots: { real: number; imaginary: number }[] = []
  const lc = coeffs[deg]

  // Use Durand-Kerner method
  // Initialize with points on a circle
  const radius = 1 + Math.max(...coeffs.map(Math.abs)) / Math.abs(lc)
  let z: { re: number; im: number }[] = []
  for (let k = 0; k < deg; k++) {
    const angle = 2 * Math.PI * k / deg + 0.1
    z.push({ re: radius * Math.cos(angle), im: radius * Math.sin(angle) })
  }

  const evalComplex = (z: { re: number; im: number }): { re: number; im: number } => {
    let sumRe = 0, sumIm = 0
    let zPowRe = 1, zPowIm = 0
    for (let i = 0; i < coeffs.length; i++) {
      sumRe += coeffs[i] * zPowRe
      sumIm += coeffs[i] * zPowIm
      const newRe = zPowRe * z.re - zPowIm * z.im
      const newIm = zPowRe * z.im + zPowIm * z.re
      zPowRe = newRe
      zPowIm = newIm
    }
    return { re: sumRe, im: sumIm }
  }

  for (let iter = 0; iter < 100; iter++) {
    const newZ: { re: number; im: number }[] = []
    for (let k = 0; k < deg; k++) {
      const fz = evalComplex(z[k])
      let denomRe = 1, denomIm = 0
      for (let j = 0; j < deg; j++) {
        if (j === k) continue
        const diffRe = z[k].re - z[j].re
        const diffIm = z[k].im - z[j].im
        const mag2 = diffRe * diffRe + diffIm * diffIm
        if (mag2 < 1e-30) continue
        const invRe = diffRe / mag2
        const invIm = -diffIm / mag2
        const newDenomRe = denomRe * invRe - denomIm * invIm
        const newDenomIm = denomRe * invIm + denomIm * invRe
        denomRe = newDenomRe
        denomIm = newDenomIm
      }
      const mag2 = denomRe * denomRe + denomIm * denomIm
      if (mag2 < 1e-30) { newZ.push(z[k]); continue }
      newZ.push({
        re: z[k].re - (fz.re * denomRe + fz.im * denomIm) / mag2,
        im: z[k].im - (fz.im * denomRe - fz.re * denomIm) / mag2
      })
    }
    z = newZ
  }

  return z.map(zi => ({ real: zi.re, imaginary: zi.im }))
}

// Discriminant of a polynomial
export function discriminant(coeffs: number[]): number {
  const deg = polyDegree(coeffs)
  if (deg === 1) return 1
  if (deg === 2) {
    const a = coeffs[2], b = coeffs[1], c = coeffs[0]
    return b * b - 4 * a * c
  }
  // For higher degree, use resultant of f and f'
  // Simplified: product of (r_i - r_j)^2 for all roots
  const roots = findRealRoots(coeffs)
  if (roots.length < deg) return NaN // Complex roots present
  let disc = 1
  for (let i = 0; i < roots.length; i++) {
    for (let j = i + 1; j < roots.length; j++) {
      disc *= (roots[i] - roots[j]) ** 2
    }
  }
  return disc * Math.pow(coeffs[deg], 2 * deg - 2)
}

// Check if a polynomial has distinct roots (separable)
export function isSeparable(coeffs: number[]): boolean {
  const deriv = polyDerivative(coeffs)
  const gcd = polyGCD(coeffs, deriv)
  return polyDegree(gcd) === 0
}

// Fermat prime check
function isPrime(n: number): boolean {
  if (n < 2) return false
  if (n === 2) return true
  if (n % 2 === 0) return false
  for (let i = 3; i * i <= n; i += 2) {
    if (n % i === 0) return false
  }
  return true
}

function isFermatPrime(n: number): boolean {
  // Fermat primes are of the form 2^(2^k) + 1
  // Known Fermat primes: 3, 5, 17, 257, 65537
  const knownFermatPrimes = [3, 5, 17, 257, 65537]
  return knownFermatPrimes.includes(n)
}

// Check if a regular n-gon is constructible with compass and straightedge
export function isConstructible(n: number): boolean {
  // n = 2^k * product of distinct Fermat primes
  if (n < 3) return false
  let m = n
  // Remove factors of 2
  while (m % 2 === 0) m /= 2
  // Check remaining factors are distinct Fermat primes
  for (const fp of [3, 5, 17, 257, 65537]) {
    if (m % fp === 0) {
      m /= fp
      if (m % fp === 0) return false // Repeated factor
    }
  }
  return m === 1
}

// Euler's totient function
export function eulerTotient(n: number): number {
  let result = n
  for (let p = 2; p * p <= n; p++) {
    if (n % p === 0) {
      while (n % p === 0) n /= p
      result -= result / p
    }
  }
  if (n > 1) result -= result / n
  return Math.round(result)
}

// Theorems
export function runGaloisTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Polynomial evaluation
  results.push({
    name: 'poly_eval',
    result: Math.abs(polyEval([1, 2, 3], 2) - 17) < 1e-10 // 1 + 2*2 + 3*4 = 17
  })

  // Polynomial addition
  const sumPoly = polyAdd([1, 2, 3], [4, 5])
  results.push({
    name: 'poly_add',
    result: Math.abs(sumPoly[0] - 5) < 1e-10 &&
      Math.abs(sumPoly[1] - 7) < 1e-10 &&
      Math.abs(sumPoly[2] - 3) < 1e-10
  })

  // Polynomial multiplication: (1+x)(1-x) = 1-x^2
  const prodPoly = polyMul([1, 1], [1, -1])
  results.push({
    name: 'poly_mul',
    result: Math.abs(prodPoly[0] - 1) < 1e-10 &&
      Math.abs(prodPoly[1]) < 1e-10 &&
      Math.abs(prodPoly[2] - (-1)) < 1e-10
  })

  // Polynomial derivative: d/dx(3x^2 + 2x + 1) = 6x + 2
  const deriv = polyDerivative([1, 2, 3])
  results.push({
    name: 'poly_derivative',
    result: Math.abs(deriv[0] - 2) < 1e-10 && Math.abs(deriv[1] - 6) < 1e-10
  })

  // Polynomial division
  const { quotient, remainder } = polyDiv([1, 1, 1, 1], [1, 1]) // (1+x+x^2+x^3)/(1+x) = 1+x^2
  results.push({
    name: 'poly_div',
    result: Math.abs(quotient[0] - 1) < 1e-8 &&
      Math.abs(quotient[1]) < 1e-8 &&
      Math.abs(quotient[2] - 1) < 1e-8
  })

  // Root finding: x^2 - 5x + 6 = (x-2)(x-3)
  const roots1 = findRealRoots([6, -5, 1])
  results.push({
    name: 'roots_quadratic',
    result: roots1.length === 2 &&
      Math.abs(roots1[0] - 2) < 1e-6 &&
      Math.abs(roots1[1] - 3) < 1e-6
  })

  // Root finding: x^2 - 2 = 0
  const roots2 = findRealRoots([-2, 0, 1])
  results.push({
    name: 'roots_sqrt2',
    result: roots2.length === 2 &&
      Math.abs(roots2[0] + Math.SQRT2) < 1e-6 &&
      Math.abs(roots2[1] - Math.SQRT2) < 1e-6
  })

  // Quadratic discriminant
  const disc = discriminant([1, -3, 1]) // x^2 - 3x + 1
  results.push({
    name: 'discriminant_quadratic',
    result: Math.abs(disc - 5) < 1e-8 // (-3)^2 - 4*1*1 = 5
  })

  // Separable polynomial (distinct roots)
  results.push({
    name: 'separable_quadratic',
    result: isSeparable([1, -3, 1]) // x^2 - 3x + 1 has distinct roots
  })

  // Non-separable: (x-1)^2 = x^2 - 2x + 1
  results.push({
    name: 'non_separable_double_root',
    result: !isSeparable([1, -2, 1])
  })

  // Constructibility: regular 17-gon is constructible (Gauss)
  results.push({
    name: 'constructible_17',
    result: isConstructible(17)
  })

  // Regular 7-gon is NOT constructible
  results.push({
    name: 'not_constructible_7',
    result: !isConstructible(7)
  })

  // Regular triangle is constructible
  results.push({
    name: 'constructible_3',
    result: isConstructible(3)
  })

  // Regular 15-gon is constructible (3 * 5, both Fermat primes)
  results.push({
    name: 'constructible_15',
    result: isConstructible(15)
  })

  // Regular 5-gon is constructible
  results.push({
    name: 'constructible_5',
    result: isConstructible(5)
  })

  // Euler totient
  results.push({
    name: 'euler_totient',
    result: eulerTotient(1) === 1 &&
      eulerTotient(6) === 2 &&
      eulerTotient(10) === 4 &&
      eulerTotient(7) === 6
  })

  // Polynomial degree
  results.push({
    name: 'poly_degree',
    result: polyDegree([0]) === -1 &&
      polyDegree([1, 2]) === 1 &&
      polyDegree([1, 0, 1]) === 2
  })

  // GCD of polynomials
  // gcd(x^2 - 1, x - 1) = x - 1
  const gcd1 = polyGCD([-1, 0, 1], [-1, 1]) // gcd(x^2-1, x-1)
  results.push({
    name: 'poly_gcd',
    result: polyDegree(gcd1) === 1 && Math.abs(polyEval(normalizePoly(gcd1), 1)) < 1e-8
  })

  return results
}
