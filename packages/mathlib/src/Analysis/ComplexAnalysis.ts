/**
 * Complex Analysis: Cauchy-Riemann, contour integrals, residues, etc.
 * Inspired by mathlib4's Analysis.Complex.*
 */

import {
  Environment,
  eSort,
  ePi,
  eLam,
  eApp,
  eConst,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createComplexAnalysisEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Complex', eSort(lvlSucc(lvlZero)))
  env.axiom('Holomorphic', ePi(ePi(eConst('Complex'), eConst('Complex')), eSort(lvlZero)))
  env.axiom('ContourIntegral', ePi(ePi(eConst('Complex'), eConst('Complex')), eConst('Complex')))
  return env
}

// ---------------------------------------------------------------------------
// Complex number runtime type (local, self-contained)
// ---------------------------------------------------------------------------

export interface Complex {
  re: number
  im: number
}

export const CZero: Complex = { re: 0, im: 0 }
export const COne: Complex  = { re: 1, im: 0 }
export const CI: Complex    = { re: 0, im: 1 }

export function cmk(re: number, im: number): Complex {
  return { re, im }
}

export function cofReal(r: number): Complex {
  return { re: r, im: 0 }
}

export function cadd(a: Complex, b: Complex): Complex {
  return { re: a.re + b.re, im: a.im + b.im }
}

export function csub(a: Complex, b: Complex): Complex {
  return { re: a.re - b.re, im: a.im - b.im }
}

export function cmul(a: Complex, b: Complex): Complex {
  return {
    re: a.re * b.re - a.im * b.im,
    im: a.re * b.im + a.im * b.re,
  }
}

export function cneg(z: Complex): Complex {
  return { re: -z.re, im: -z.im }
}

export function cconj(z: Complex): Complex {
  return { re: z.re, im: -z.im }
}

export function cabs(z: Complex): number {
  return Math.sqrt(z.re * z.re + z.im * z.im)
}

export function cabsSq(z: Complex): number {
  return z.re * z.re + z.im * z.im
}

export function carg(z: Complex): number {
  return Math.atan2(z.im, z.re)
}

export function cinv(z: Complex): Complex {
  const d = cabsSq(z)
  return { re: z.re / d, im: -z.im / d }
}

export function cdiv(a: Complex, b: Complex): Complex {
  return cmul(a, cinv(b))
}

export function cexp(z: Complex): Complex {
  const er = Math.exp(z.re)
  return { re: er * Math.cos(z.im), im: er * Math.sin(z.im) }
}

export function clog(z: Complex): Complex {
  return { re: Math.log(cabs(z)), im: carg(z) }
}

export function cpow(base: Complex, exp: Complex): Complex {
  return cexp(cmul(exp, clog(base)))
}

export function csin(z: Complex): Complex {
  const er = Math.exp(z.im)
  const em = Math.exp(-z.im)
  return {
    re: Math.sin(z.re) * (er + em) / 2,
    im: Math.cos(z.re) * (er - em) / 2,
  }
}

export function ccos(z: Complex): Complex {
  const er = Math.exp(z.im)
  const em = Math.exp(-z.im)
  return {
    re: Math.cos(z.re) * (er + em) / 2,
    im: -Math.sin(z.re) * (er - em) / 2,
  }
}

export function cscale(s: number, z: Complex): Complex {
  return { re: s * z.re, im: s * z.im }
}

export function ceq(a: Complex, b: Complex): boolean {
  return a.re === b.re && a.im === b.im
}

// ---------------------------------------------------------------------------
// Complex function type
// ---------------------------------------------------------------------------

export type ComplexFn = (z: Complex) => Complex

// ---------------------------------------------------------------------------
// Cauchy-Riemann equations (finite difference check)
// ---------------------------------------------------------------------------

/**
 * Check the Cauchy-Riemann equations at a point using finite differences.
 * For f = u + iv, we need du/dx = dv/dy and du/dy = -dv/dx.
 */
export function cauchyRiemann(
  f: ComplexFn,
  z: Complex,
  h: number = 1e-6,
): boolean {
  const f0 = f(z)
  const fpx = f(cadd(z, cmk(h, 0)))
  const fmx = f(csub(z, cmk(h, 0)))
  const fpy = f(cadd(z, cmk(0, h)))
  const fmy = f(csub(z, cmk(0, h)))

  // du/dx
  const dudx = (fpx.re - fmx.re) / (2 * h)
  // dv/dx
  const dvdx = (fpx.im - fmx.im) / (2 * h)
  // du/dy
  const dudy = (fpy.re - fmy.re) / (2 * h)
  // dv/dy
  const dvdy = (fpy.im - fmy.im) / (2 * h)

  const eps = 1e-4
  return Math.abs(dudx - dvdy) < eps && Math.abs(dudy + dvdx) < eps
}

// ---------------------------------------------------------------------------
// Complex derivative (numerical)
// ---------------------------------------------------------------------------

/**
 * Numerical complex derivative f'(z) using central differences.
 */
export function complexDerivative(f: ComplexFn, z: Complex, h: number = 1e-8): Complex {
  const fp = f(cadd(z, cmk(h, 0)))
  const fm = f(csub(z, cmk(h, 0)))
  return cscale(1 / (2 * h), csub(fp, fm))
}

// ---------------------------------------------------------------------------
// Contour integral (numerical, trapezoidal rule)
// ---------------------------------------------------------------------------

/**
 * Numerical contour integral of f along a parameterized path gamma: [a,b] -> C.
 */
export function contourIntegral(
  f: ComplexFn,
  gamma: (t: number) => Complex,
  gammaPrime: (t: number) => Complex,
  a: number,
  b: number,
  n: number = 10000,
): Complex {
  const dt = (b - a) / n
  let sum: Complex = CZero
  for (let k = 0; k <= n; k++) {
    const t = a + k * dt
    const w = (k === 0 || k === n) ? 1 : 2
    sum = cadd(sum, cscale(w, cmul(f(gamma(t)), gammaPrime(t))))
  }
  return cscale(dt / 2, sum)
}

// ---------------------------------------------------------------------------
// Cauchy integral formula
// ---------------------------------------------------------------------------

/**
 * Cauchy integral formula: f(a) = (1/2πi) ∮ f(z)/(z-a) dz
 * Integrate along a circle of radius r centered at a.
 */
export function cauchyIntegralFormula(
  f: ComplexFn,
  a: Complex,
  r: number = 1.0,
  n: number = 10000,
): Complex {
  const gamma = (t: number): Complex => cadd(a, cscale(r, cmk(Math.cos(t), Math.sin(t))))
  const gammaPrime = (_t: number): Complex => cscale(r, cmk(-Math.sin(_t), Math.cos(_t))) // actually: scale by r
  // Note: for a unit circle gamma(t) = a + r*e^{it}, gamma'(t) = r*i*e^{it}
  // but we parameterise directly: gamma(t) = a + r*(cos t + i sin t)
  // gamma'(t) = r*(-sin t + i cos t)

  const integrand = (z: Complex): Complex => cdiv(f(z), csub(z, a))
  const raw = contourIntegral(integrand, gamma, gammaPrime, 0, 2 * Math.PI, n)
  // Divide by 2πi
  return cdiv(raw, cscale(2 * Math.PI, CI))
}

// ---------------------------------------------------------------------------
// Laurent coefficients (numerical)
// ---------------------------------------------------------------------------

/**
 * Compute Laurent series coefficients a_n via contour integral:
 *   a_n = (1/2πi) ∮ f(z) / (z - a)^{n+1} dz
 */
export function laurentCoefficients(
  f: ComplexFn,
  a: Complex,
  r: number = 0.5,
  order: number = 5,
  n: number = 10000,
): Complex[] {
  const coeffs: Complex[] = []
  const gamma = (t: number): Complex => cadd(a, cscale(r, cmk(Math.cos(t), Math.sin(t))))
  const gammaPrime = (t: number): Complex =>
    cscale(r, cmk(-Math.sin(t), Math.cos(t)))

  for (let k = -order; k <= order; k++) {
    const intg = (z: Complex): Complex => {
      const zp = csub(z, a)
      return cdiv(f(z), cmul(zp, cpow(zp, cofReal(k))))
    }
    // Actually we want f(z)/(z-a)^{n+1}. Let n = k.
    // a_n = (1/2πi) ∮ f(z) * (z - a)^{-(n+1)} dz
    const integrand = (z: Complex): Complex => {
      const zp = csub(z, a)
      return cdiv(f(z), cpow(zp, cofReal(k + 1)))
    }
    const raw = contourIntegral(integrand, gamma, gammaPrime, 0, 2 * Math.PI, n)
    coeffs.push(cdiv(raw, cscale(2 * Math.PI, CI)))
  }
  return coeffs
}

// ---------------------------------------------------------------------------
// Residue at a point (numerical)
// ---------------------------------------------------------------------------

/**
 * Compute the residue of f at z=a numerically.
 * This is the coefficient a_{-1} in the Laurent expansion around a.
 * We use a small contour integral: Res(f, a) = (1/2πi) ∮ f(z) dz around a.
 */
export function residue(
  f: ComplexFn,
  a: Complex,
  r: number = 0.01,
  n: number = 10000,
): Complex {
  const gamma = (t: number): Complex => cadd(a, cscale(r, cmk(Math.cos(t), Math.sin(t))))
  const gammaPrime = (t: number): Complex =>
    cscale(r, cmk(-Math.sin(t), Math.cos(t)))
  const raw = contourIntegral(f, gamma, gammaPrime, 0, 2 * Math.PI, n)
  return cdiv(raw, cscale(2 * Math.PI, CI))
}

// ---------------------------------------------------------------------------
// Argument principle
// ---------------------------------------------------------------------------

/**
 * Argument principle: (1/2πi) ∮ f'(z)/f(z) dz = Z - P
 * where Z = number of zeros, P = number of poles inside the contour.
 * Returns the winding number = Z - P.
 */
export function argumentPrinciple(
  f: ComplexFn,
  fPrime: ComplexFn,
  center: Complex,
  radius: number,
  n: number = 10000,
): number {
  const gamma = (t: number): Complex =>
    cadd(center, cscale(radius, cmk(Math.cos(t), Math.sin(t))))
  const gammaPrime = (t: number): Complex =>
    cscale(radius, cmk(-Math.sin(t), Math.cos(t)))

  const integrand = (z: Complex): Complex => cdiv(fPrime(z), f(z))
  const raw = contourIntegral(integrand, gamma, gammaPrime, 0, 2 * Math.PI, n)
  const result = cdiv(raw, cscale(2 * Math.PI, CI))
  // The result should be real (an integer count)
  return Math.round(result.re)
}

// ---------------------------------------------------------------------------
// Rouché's theorem
// ---------------------------------------------------------------------------

/**
 * Verify Rouché's theorem: if |f(z) - g(z)| < |f(z)| on the contour,
 * then f and g have the same number of zeros inside.
 * Returns true if the condition holds on the given circular contour.
 */
export function roucheTheorem(
  f: ComplexFn,
  g: ComplexFn,
  center: Complex,
  radius: number,
  samplePoints: number = 1000,
): boolean {
  for (let i = 0; i < samplePoints; i++) {
    const t = (2 * Math.PI * i) / samplePoints
    const z = cadd(center, cscale(radius, cmk(Math.cos(t), Math.sin(t))))
    const fz = f(z)
    const gz = g(z)
    const diff = cabs(csub(fz, gz))
    const absFz = cabs(fz)
    if (absFz < 1e-12) return false
    if (diff >= absFz) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Conformal map (angle preservation)
// ---------------------------------------------------------------------------

/**
 * Verify that a holomorphic map preserves angles (conformal).
 * Check that the angle between two curves through z0 is preserved by f.
 */
export function conformalMap(
  f: ComplexFn,
  z0: Complex,
  eps: number = 1e-6,
): boolean {
  // Create two "curves" through z0 with different directions
  const angle1 = 0.3
  const angle2 = 1.2
  const v1 = cmk(Math.cos(angle1), Math.sin(angle1))
  const v2 = cmk(Math.cos(angle2), Math.sin(angle2))

  // The original angle between v1 and v2
  const origAngle = Math.acos(
    (v1.re * v2.re + v1.im * v2.im) / (cabs(v1) * cabs(v2)),
  )

  // Compute image directions via finite differences
  const h = 1e-7
  const w1 = csub(f(cadd(z0, cscale(h, v1))), f(z0))
  const w2 = csub(f(cadd(z0, cscale(h, v2))), f(z0))

  if (cabs(w1) < 1e-12 || cabs(w2) < 1e-12) return false

  const imageAngle = Math.acos(
    (w1.re * w2.re + w1.im * w2.im) / (cabs(w1) * cabs(w2)),
  )

  return Math.abs(origAngle - imageAngle) < 1e-3
}

// ---------------------------------------------------------------------------
// Power series (Taylor coefficients for elementary functions)
// ---------------------------------------------------------------------------

/**
 * Compute Taylor series coefficients of a complex function at a point.
 * Uses the Cauchy integral formula for derivatives:
 *   f^{(n)}(a) = n! / (2πi) ∮ f(z)/(z-a)^{n+1} dz
 */
export function powerSeries(
  f: ComplexFn,
  a: Complex,
  r: number = 0.5,
  order: number = 8,
  n: number = 10000,
): Complex[] {
  const gamma = (t: number): Complex => cadd(a, cscale(r, cmk(Math.cos(t), Math.sin(t))))
  const gammaPrime = (t: number): Complex =>
    cscale(r, cmk(-Math.sin(t), Math.cos(t)))

  const coeffs: Complex[] = []
  let factorial = 1
  for (let k = 0; k <= order; k++) {
    if (k > 0) factorial *= k
    const integrand = (z: Complex): Complex =>
      cdiv(f(z), cpow(csub(z, a), cofReal(k + 1)))
    const raw = contourIntegral(integrand, gamma, gammaPrime, 0, 2 * Math.PI, n)
    const dkf = cdiv(cscale(factorial, raw), cscale(2 * Math.PI, CI))
    coeffs.push(cdiv(dkf, cofReal(factorial))) // = raw / (2πi)  which is already a_k
    // Actually a_k = f^{(k)}(a) / k! = the dkf above is already f^{(k)}(a),
    // so a_k = dkf / k! = raw / (2πi). Let's recompute properly:
    // a_k = (1/2πi) ∮ f(z)/(z-a)^{k+1} dz  — this is exactly raw/(2πi)
  }

  // Recompute properly: a_k = (1/2πi) ∮ f(z)/(z-a)^{k+1} dz
  const properCoeffs: Complex[] = []
  factorial = 1
  for (let k = 0; k <= order; k++) {
    if (k > 0) factorial *= k
    const integrand = (z: Complex): Complex =>
      cdiv(f(z), cpow(csub(z, a), cofReal(k + 1)))
    const raw = contourIntegral(integrand, gamma, gammaPrime, 0, 2 * Math.PI, n)
    properCoeffs.push(cdiv(raw, cscale(2 * Math.PI, CI)))
  }

  return properCoeffs
}

// ---------------------------------------------------------------------------
// Maximum modulus principle
// ---------------------------------------------------------------------------

/**
 * Verify maximum modulus principle: if f is holomorphic on a region,
 * then |f| attains its maximum on the boundary.
 * We check that no interior point exceeds the maximum on the boundary.
 */
export function maxModulus(
  f: ComplexFn,
  center: Complex,
  radius: number,
  interiorPoints: number = 500,
  boundaryPoints: number = 1000,
): boolean {
  // Find max on boundary
  let boundaryMax = 0
  for (let i = 0; i < boundaryPoints; i++) {
    const t = (2 * Math.PI * i) / boundaryPoints
    const z = cadd(center, cscale(radius, cmk(Math.cos(t), Math.sin(t))))
    boundaryMax = Math.max(boundaryMax, cabs(f(z)))
  }

  // Check interior points (not on boundary)
  const intRadius = radius * 0.95
  for (let i = 0; i < interiorPoints; i++) {
    const r = intRadius * Math.sqrt(Math.random())
    const theta = 2 * Math.PI * Math.random()
    const z = cadd(center, cscale(r, cmk(Math.cos(theta), Math.sin(theta))))
    if (cabs(f(z)) > boundaryMax + 1e-10) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Helper: polynomial root finding (Durand-Kerner-like, for fundamental theorem of algebra)
// ---------------------------------------------------------------------------

/**
 * Find roots of a polynomial given as an array of complex coefficients
 * [a_0, a_1, ..., a_n] representing a_0 + a_1 z + ... + a_n z^n.
 * Uses Aberth's method (simplified).
 */
export function polyRoots(
  coeffs: Complex[],
  maxIter: number = 200,
): Complex[] {
  const n = coeffs.length - 1
  if (n <= 0) return []

  // Normalize so leading coeff is 1
  const lead = coeffs[n]
  const normalized: Complex[] = coeffs.map(c => cdiv(c, lead))

  // Initial guesses on a circle
  const radius = Math.max(1, Math.pow(cabs(normalized[0]), 1 / n)) * 2
  let roots: Complex[] = []
  for (let k = 0; k < n; k++) {
    const angle = (2 * Math.PI * k) / n + 0.1
    roots.push(cmk(radius * Math.cos(angle), radius * Math.sin(angle)))
  }

  for (let iter = 0; iter < maxIter; iter++) {
    const newRoots: Complex[] = []
    let converged = true

    for (let k = 0; k < n; k++) {
      // Evaluate polynomial at current root estimate
      let pk: Complex = CZero
      for (let j = n; j >= 0; j--) {
        pk = cadd(cmul(pk, roots[k]), normalized[j])
      }

      // Denominator: product of (z_k - z_j) for j != k
      let denom: Complex = COne
      for (let j = 0; j < n; j++) {
        if (j !== k) {
          denom = cmul(denom, csub(roots[k], roots[j]))
        }
      }

      if (cabs(denom) < 1e-30) {
        newRoots.push(roots[k])
        converged = false
        continue
      }

      const correction = cdiv(pk, denom)
      const newRoot = csub(roots[k], correction)
      newRoots.push(newRoot)

      if (cabs(correction) > 1e-10) {
        converged = false
      }
    }

    roots = newRoots
    if (converged) break
  }

  return roots
}

// ---------------------------------------------------------------------------
// Theorem tests
// ---------------------------------------------------------------------------

const EPS = 1e-6

function closeTo(a: Complex, b: Complex, eps: number = EPS): boolean {
  return cabs(csub(a, b)) < eps
}

function realCloseTo(a: number, b: number, eps: number = EPS): boolean {
  return Math.abs(a - b) < eps
}

/**
 * Run all complex analysis theorem verifications.
 * Returns an array of {name, result} pairs.
 */
export function runComplexAnalysisTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // ---- 1. Cauchy-Riemann for f(z) = z^2 ----
  // z^2 = (x+iy)^2 = (x^2 - y^2) + 2xy i
  // u = x^2 - y^2, v = 2xy
  // du/dx = 2x, dv/dy = 2x  ✓
  // du/dy = -2y, dv/dx = 2y  => du/dy = -dv/dx  ✓
  const z2: ComplexFn = (z: Complex) => cmul(z, z)
  results.push({
    name: 'Cauchy-Riemann for f(z) = z^2',
    result: cauchyRiemann(z2, cmk(1, 2)),
  })

  // ---- 2. Cauchy-Riemann for f(z) = exp(z) ----
  // exp(z) = e^x (cos y + i sin y)
  // u = e^x cos y, v = e^x sin y
  // du/dx = e^x cos y = dv/dy  ✓
  // du/dy = -e^x sin y = -dv/dx  ✓
  results.push({
    name: 'Cauchy-Riemann for f(z) = exp(z)',
    result: cauchyRiemann(cexp, cmk(1, 0.5)),
  })

  // ---- 3. Cauchy-Riemann for f(z) = sin(z) ----
  results.push({
    name: 'Cauchy-Riemann for f(z) = sin(z)',
    result: cauchyRiemann(csin, cmk(0.5, 0.3)),
  })

  // ---- 4. Cauchy integral formula ----
  // f(a) = (1/2πi) ∮ f(z)/(z-a) dz
  // Test with f(z) = z^2, a = 0.5+0.3i, should get f(a)
  const a_cif = cmk(0.5, 0.3)
  const cifResult = cauchyIntegralFormula(z2, a_cif, 1.0, 5000)
  const cifExpected = z2(a_cif)
  results.push({
    name: 'Cauchy integral formula for f(z) = z^2',
    result: closeTo(cifResult, cifExpected, 1e-4),
  })

  // Test with f(z) = exp(z)
  const a_cif2 = cmk(0.2, 0.1)
  const cifResult2 = cauchyIntegralFormula(cexp, a_cif2, 0.8, 5000)
  const cifExpected2 = cexp(a_cif2)
  results.push({
    name: 'Cauchy integral formula for f(z) = exp(z)',
    result: closeTo(cifResult2, cifExpected2, 1e-4),
  })

  // ---- 5. Residue theorem ----
  // ∮ f(z) dz = 2πi * sum(residues)
  // Test: f(z) = 1/(z - a), residue at a should be 1
  const a_res = cmk(0.3, 0.2)
  const fPole: ComplexFn = (z: Complex) => cdiv(COne, csub(z, a_res))
  const resValue = residue(fPole, a_res, 0.01, 5000)
  results.push({
    name: 'Residue theorem: 1/(z-a) has residue 1',
    result: closeTo(resValue, COne, 1e-4),
  })

  // Test: f(z) = 1/z^2, residue at 0 should be 0
  const fPole2: ComplexFn = (z: Complex) => cdiv(COne, cmul(z, z))
  const resValue2 = residue(fPole2, CZero, 0.01, 5000)
  results.push({
    name: 'Residue theorem: 1/z^2 has residue 0',
    result: closeTo(resValue2, CZero, 1e-4),
  })

  // ---- 6. Liouville's theorem ----
  // Bounded entire functions are constant.
  // Check: a non-constant entire function (e.g. exp(z)) is NOT bounded on any disk.
  const boundedOnDisk = (f: ComplexFn, r: number) => {
    let maxVal = 0
    for (let i = 0; i < 1000; i++) {
      const t = (2 * Math.PI * i) / 1000
      for (let rr = 0; rr <= r; rr += r / 10) {
        const z = cscale(rr, cmk(Math.cos(t), Math.sin(t)))
        maxVal = Math.max(maxVal, cabs(f(z)))
      }
    }
    return maxVal
  }

  const expBound = boundedOnDisk(cexp, 10)
  const constBound = boundedOnDisk(() => COne, 10)
  // exp(z) is not bounded (grows), but constant function is bounded
  results.push({
    name: "Liouville's theorem: exp is unbounded",
    result: expBound > 1e3,
  })
  results.push({
    name: "Liouville's theorem: constant is bounded",
    result: constBound <= 1 + EPS,
  })

  // ---- 7. Fundamental theorem of algebra ----
  // z^2 + 1 = 0 has roots ±i
  const poly1 = [COne, CZero, COne] // 1 + 0*z + 1*z^2 = z^2 + 1
  const roots1 = polyRoots(poly1)
  const fta1 = roots1.length === 2 &&
    roots1.some(r => closeTo(r, CI, 1e-4)) &&
    roots1.some(r => closeTo(r, cneg(CI), 1e-4))
  results.push({
    name: 'Fundamental theorem of algebra: z^2+1=0 has roots ±i',
    result: fta1,
  })

  // z^3 - 1 = 0 has 3 roots
  const poly2 = [cmk(-1, 0), CZero, CZero, COne] // -1 + 0z + 0z^2 + z^3
  const roots2 = polyRoots(poly2)
  // Verify each root satisfies the polynomial
  let fta2 = roots2.length === 3
  if (fta2) {
    for (const r of roots2) {
      let val: Complex = CZero
      for (let j = poly2.length - 1; j >= 0; j--) {
        val = cadd(cmul(val, r), poly2[j])
      }
      if (cabs(val) > 1e-4) { fta2 = false; break }
    }
  }
  results.push({
    name: 'Fundamental theorem of algebra: z^3-1=0 has 3 roots',
    result: fta2,
  })

  // ---- 8. Maximum modulus principle ----
  // f(z) = exp(z) on |z| <= 1: max should be on boundary
  results.push({
    name: 'Maximum modulus principle for exp(z)',
    result: maxModulus(cexp, CZero, 1.0, 800, 2000),
  })

  // f(z) = z^2 on |z - (0.5+0i)| <= 0.5
  results.push({
    name: 'Maximum modulus principle for z^2',
    result: maxModulus(z2, cmk(0.5, 0), 0.5, 800, 2000),
  })

  // ---- 9. Argument principle ----
  // f(z) = z^2 has 2 zeros at 0, no poles.
  // On |z| = 1, (1/2πi) ∮ f'/f dz should be 2
  const z2Prime: ComplexFn = (z: Complex) => cscale(2, z)
  const apResult = argumentPrinciple(z2, z2Prime, CZero, 1.0, 5000)
  results.push({
    name: 'Argument principle: z^2 has 2 zeros',
    result: apResult === 2,
  })

  // f(z) = z has 1 zero at 0
  const zPrime: ComplexFn = (_z: Complex) => COne
  const apResult2 = argumentPrinciple((z: Complex) => z, zPrime, CZero, 1.0, 5000)
  results.push({
    name: 'Argument principle: z has 1 zero',
    result: apResult2 === 1,
  })

  // ---- 10. Conformal map ----
  // exp(z) is conformal everywhere (holomorphic, f'(z) = exp(z) ≠ 0)
  results.push({
    name: 'Conformal: exp(z) preserves angles',
    result: conformalMap(cexp, cmk(0.5, 0.3)),
  })

  // z^2 is conformal away from z=0
  results.push({
    name: 'Conformal: z^2 preserves angles (z≠0)',
    result: conformalMap(z2, cmk(1, 1)),
  })

  // ---- 11. Power series for exp(z) ----
  // Coefficients should all be 1 (for a_0=0, a_k = 1/k!)
  // Actually for exp(z), the Taylor series at 0 is sum z^n/n!
  // The Cauchy formula gives a_k = (1/2πi) ∮ exp(z)/z^{k+1} dz = 1/k!
  const expCoeffs = powerSeries(cexp, CZero, 0.5, 6, 5000)
  let expSeriesOk = true
  let fact = 1
  for (let k = 0; k <= 6; k++) {
    if (k > 0) fact *= k
    const expected = 1 / fact
    if (!realCloseTo(expCoeffs[k].re, expected, 0.01)) {
      expSeriesOk = false
      break
    }
  }
  results.push({
    name: 'Power series: exp(z) Taylor coefficients',
    result: expSeriesOk,
  })

  // ---- 12. Rouché's theorem ----
  // On |z| = 2: |z^2| > |1|, so z^2 and z^2+1 have same number of zeros inside
  const fz: ComplexFn = (z: Complex) => cmul(z, z)         // z^2, has 2 zeros at 0
  const gz: ComplexFn = (z: Complex) => cadd(cmul(z, z), COne) // z^2 + 1
  // On |z|=2: |z^2 - (z^2+1)| = 1, |z^2| = 4, so 1 < 4  ✓
  results.push({
    name: "Rouché's theorem: z^2 and z^2+1 on |z|=2",
    result: roucheTheorem(fz, gz, CZero, 2.0, 2000),
  })

  return results
}
