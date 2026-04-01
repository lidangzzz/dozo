/**
 * Elliptic Curves: point addition on Weierstrass curves, elliptic curve group law,
 * discriminant computation, torsion points, Hasse bound, Lenstra ECM factorization.
 *
 * Inspired by mathlib4's NumberTheory.EllipticCurves
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

export function createEllipticCurveEnv(): Environment {
  const env = Environment.empty()
  env.axiom('WeierstrassCurve', eSort(lvlSucc(lvlZero)))
  env.axiom('EllipticCurveGroup', eSort(lvlSucc(lvlZero)))
  env.axiom('TorsionPoint', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/** A point on an elliptic curve, either the identity (point at infinity) or affine. */
export type ECPoint = { tag: 'infinity' } | { tag: 'affine'; x: bigint; y: bigint }

/** Weierstrass curve y^2 = x^3 + ax + b over a prime field F_p. */
export interface WeierstrassCurve {
  a: bigint
  b: bigint
  p: bigint  // prime modulus
}

// ---------------------------------------------------------------------------
// Discriminant
// ---------------------------------------------------------------------------

/**
 * Compute the discriminant Delta = -16(4a^3 + 27b^2) of the Weierstrass curve.
 * A non-singular curve has Delta != 0 mod p.
 */
export function discriminant(curve: WeierstrassCurve): bigint {
  const { a, b, p } = curve
  const disc = -(4n * a * a * a + 27n * b * b)
  return ((disc % p) + p) % p
}

/** Check if the curve is non-singular (discriminant != 0 mod p). */
export function isNonSingular(curve: WeierstrassCurve): boolean {
  return discriminant(curve) !== 0n
}

// ---------------------------------------------------------------------------
// Modular arithmetic helpers
// ---------------------------------------------------------------------------

function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  if (mod === 1n) return 0n
  let result = 1n
  base = ((base % mod) + mod) % mod
  while (exp > 0n) {
    if (exp % 2n === 1n) {
      result = (result * base) % mod
    }
    exp = exp / 2n
    base = (base * base) % mod
  }
  return result
}

function modInverse(a: bigint, m: bigint): bigint | null {
  if (m === 1n) return 0n
  a = ((a % m) + m) % m
  let [oldR, r] = [a, m]
  let [oldS, s] = [1n, 0n]
  while (r !== 0n) {
    const q = oldR / r
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
  }
  if (oldR !== 1n) return null
  return ((oldS % m) + m) % m
}

function modSqrt(a: bigint, p: bigint): bigint | null {
  a = ((a % p) + p) % p
  if (a === 0n) return 0n
  // Euler's criterion
  if (modPow(a, (p - 1n) / 2n, p) !== 1n) return null
  // Tonelli-Shanks for p % 4 === 3 case (common)
  if (p % 4n === 3n) {
    return modPow(a, (p + 1n) / 4n, p)
  }
  // General Tonelli-Shanks
  let S = 0n
  let Q = p - 1n
  while (Q % 2n === 0n) {
    Q = Q / 2n
    S++
  }
  let z = 2n
  while (modPow(z, (p - 1n) / 2n, p) !== p - 1n) z++
  let M = S
  let c = modPow(z, Q, p)
  let t = modPow(a, Q, p)
  let R = modPow(a, (Q + 1n) / 2n, p)
  while (true) {
    if (t === 1n) return R
    let i = 0n
    let temp = t
    while (temp !== 1n) {
      temp = (temp * temp) % p
      i++
    }
    const b = modPow(c, modPow(2n, M - i - 1n, p - 1n), p)
    M = i
    c = (b * b) % p
    t = (t * c) % p
    R = (R * b) % p
  }
}

// ---------------------------------------------------------------------------
// Point addition
// ---------------------------------------------------------------------------

/** The point at infinity (identity element). */
export const infinity: ECPoint = { tag: 'infinity' }

/** Check if a point is on the curve. */
export function isOnCurve(curve: WeierstrassCurve, P: ECPoint): boolean {
  if (P.tag === 'infinity') return true
  const { a, b, p } = curve
  const { x, y } = P
  const lhs = (y * y) % p
  const rhs = (x * x * x + a * x + b) % p
  return ((lhs - rhs) % p + p) % p === 0n
}

/**
 * Negate a point on the elliptic curve.
 * -P = (x, -y) for affine points; infinity negates to itself.
 */
export function negate(curve: WeierstrassCurve, P: ECPoint): ECPoint {
  if (P.tag === 'infinity') return infinity
  return { tag: 'affine', x: P.x, y: ((-P.y) % curve.p + curve.p) % curve.p }
}

/**
 * Point addition P + Q on the Weierstrass curve using the group law.
 */
export function pointAdd(curve: WeierstrassCurve, P: ECPoint, Q: ECPoint): ECPoint {
  if (P.tag === 'infinity') return Q
  if (Q.tag === 'infinity') return P
  const { a, p } = curve
  const xp = P.x, yp = P.y, xq = Q.x, yq = Q.y

  if (((xp - xq) % p + p) % p === 0n) {
    if (((yp - yq) % p + p) % p === 0n) {
      // P == Q, use doubling formula
      return pointDouble(curve, P)
    } else {
      // P == -Q
      return infinity
    }
  }

  // lambda = (yq - yp) / (xq - xp) mod p
  const dx = ((xq - xp) % p + p) % p
  const dy = ((yq - yp) % p + p) % p
  const dxInv = modInverse(dx, p)
  if (dxInv === null) return infinity
  const lambda = (dy * dxInv) % p

  // xr = lambda^2 - xp - xq
  let xr = (lambda * lambda - xp - xq) % p
  xr = ((xr % p) + p) % p
  // yr = lambda(xp - xr) - yp
  let yr = (lambda * ((xp - xr) % p + p) - yp) % p
  yr = ((yr % p) + p) % p

  return { tag: 'affine', x: xr, y: yr }
}

/**
 * Point doubling 2P using the tangent formula.
 */
export function pointDouble(curve: WeierstrassCurve, P: ECPoint): ECPoint {
  if (P.tag === 'infinity') return infinity
  const { a, p } = curve
  const x = P.x, y = P.y

  // If y == 0, tangent is vertical => infinity
  if (((y % p) + p) % p === 0n) return infinity

  // lambda = (3x^2 + a) / (2y) mod p
  const num = (3n * x * x + a) % p
  const den = (2n * y) % p
  const denInv = modInverse(((den % p) + p) % p, p)
  if (denInv === null) return infinity
  const lambda = (((num * denInv) % p) + p) % p

  // xr = lambda^2 - 2x
  let xr = (lambda * lambda - 2n * x) % p
  xr = ((xr % p) + p) % p
  // yr = lambda(x - xr) - y
  let yr = (lambda * ((x - xr) % p + p) - y) % p
  yr = ((yr % p) + p) % p

  return { tag: 'affine', x: xr, y: yr }
}

/**
 * Scalar multiplication: compute n*P by double-and-add.
 */
export function scalarMul(curve: WeierstrassCurve, n: bigint, P: ECPoint): ECPoint {
  if (n === 0n || P.tag === 'infinity') return infinity
  if (n < 0n) {
    return scalarMul(curve, -n, negate(curve, P))
  }
  let result: ECPoint = infinity
  let addend: ECPoint = P
  while (n > 0n) {
    if (n % 2n === 1n) {
      result = pointAdd(curve, result, addend)
    }
    addend = pointDouble(curve, addend)
    n = n / 2n
  }
  return result
}

// ---------------------------------------------------------------------------
// Torsion points: find order of a point P
// ---------------------------------------------------------------------------

/**
 * Find the order of point P on the curve by iterating up to maxOrder.
 * Returns 0n if the order exceeds maxOrder.
 */
export function pointOrder(curve: WeierstrassCurve, P: ECPoint, maxOrder: bigint): bigint {
  if (P.tag === 'infinity') return 1n
  let current: ECPoint = P
  for (let k = 1n; k <= maxOrder; k++) {
    if (current.tag === 'infinity') return k
    current = pointAdd(curve, current, P)
  }
  return 0n
}

// ---------------------------------------------------------------------------
// Hasse bound
// ---------------------------------------------------------------------------

/**
 * Hasse bound: for an elliptic curve over F_p, the number of points #E(F_p)
 * satisfies |#E(F_p) - (p+1)| <= 2*sqrt(p).
 */
export function hasseBound(p: bigint, pointCount: number): boolean {
  const pNum = Number(p)
  const diff = Math.abs(pointCount - (pNum + 1))
  return diff <= 2 * Math.sqrt(pNum)
}

/**
 * Count points on the elliptic curve over F_p by brute-force enumeration.
 * Only practical for small p.
 */
export function countPoints(curve: WeierstrassCurve): number {
  const { a, b, p } = curve
  let count = 1 // point at infinity
  const pNum = Number(p)
  for (let x = 0; x < pNum; x++) {
    const xB = BigInt(x)
    const rhs = ((xB * xB * xB + a * xB + b) % p + p) % p
    // Find sqrt(rhs) mod p
    if (rhs === 0n) {
      count += 1 // y = 0
    } else {
      const s = modSqrt(rhs, p)
      if (s !== null) {
        count += 2 // both y and -y
      }
    }
  }
  return count
}

// ---------------------------------------------------------------------------
// Lenstra ECM factorization
// ---------------------------------------------------------------------------

/**
 * Lenstra's Elliptic Curve Method for integer factorization.
 * Attempts to find a non-trivial factor of n.
 * Returns the factor if found, or null if not.
 */
export function lenstraECM(n: bigint, curves: number = 20, bound: number = 10000): bigint | null {
  if (n <= 1n) return null
  if (n % 2n === 0n) return 2n

  // Deterministic PRNG
  let seed = 42
  function nextRand(): bigint {
    seed = (seed * 1103515245 + 12345) & 0x7fffffff
    return BigInt(seed) % n
  }

  for (let c = 0; c < curves; c++) {
    // Pick random curve y^2 = x^3 + ax + b and point P = (x0, y0) with b = y0^2 - x0^3 - a*x0
    const x0 = nextRand() || 1n
    const y0 = nextRand() || 1n
    const a = nextRand() || 1n
    const b = ((y0 * y0 - x0 * x0 * x0 - a * x0) % n + n) % n
    const curve: WeierstrassCurve = { a, b, p: n }

    let P: ECPoint = { tag: 'affine', x: x0, y: y0 }

    // Try to compute k!*P for small primes k
    for (let prime = 2; prime <= bound; prime++) {
      // Simple primality check
      if (!isSmallPrime(prime)) continue

      let k = prime
      while (k * prime <= bound) k *= prime

      // Scalar multiply with modular arithmetic that can detect gcd > 1
      P = ecmScalarMul(curve, BigInt(k), P, n)
      if (P.tag === 'factor') {
        return P.value
      }
      if (P.tag === 'infinity') break
    }
  }

  return null
}

function isSmallPrime(n: number): boolean {
  if (n < 2) return false
  if (n < 4) return true
  if (n % 2 === 0 || n % 3 === 0) return false
  for (let i = 5; i * i <= n; i += 6) {
    if (n % i === 0 || n % (i + 2) === 0) return false
  }
  return true
}

/**
 * ECM scalar multiplication that tracks gcd failures.
 * If modular inverse fails, we've found a factor of n.
 */
type ECMPoint = ECPoint | { tag: 'factor'; value: bigint }

function ecmScalarMul(curve: WeierstrassCurve, k: bigint, P: ECMPoint, n: bigint): ECMPoint {
  if (P.tag === 'factor') return P
  if (P.tag === 'infinity') return infinity
  if (k === 0n) return infinity

  let result: ECMPoint = infinity
  let addend: ECMPoint = P
  while (k > 0n) {
    if (k % 2n === 1n) {
      result = ecmPointAdd(curve, result, addend, n)
      if (result.tag === 'factor') return result
    }
    addend = ecmPointAdd(curve, addend, addend, n)
    if (addend.tag === 'factor') return addend
    k = k / 2n
  }
  return result
}

function ecmPointAdd(curve: WeierstrassCurve, P: ECMPoint, Q: ECMPoint, n: bigint): ECMPoint {
  if (P.tag === 'factor') return P
  if (Q.tag === 'factor') return Q
  if (P.tag === 'infinity') return Q
  if (Q.tag === 'infinity') return P

  const xp = P.x, yp = P.y, xq = Q.x, yq = Q.y
  const a = curve.a

  if (((xp - xq) % n + n) % n === 0n) {
    if (((yp - yq) % n + n) % n === 0n) {
      // Doubling
      if (((yp % n) + n) % n === 0n) return infinity
      const num = (3n * xp * xp + a) % n
      const den = (2n * yp) % n
      const g = gcd(den, n)
      if (g > 1n) return { tag: 'factor', value: g }
      const denInv = modInverseUnsigned(den, n)
      if (denInv === null) {
        const g2 = gcd(den, n)
        if (g2 > 1n && g2 < n) return { tag: 'factor', value: g2 }
        return infinity
      }
      const lambda = ((num * denInv) % n + n) % n
      let xr = (lambda * lambda - 2n * xp) % n
      xr = ((xr % n) + n) % n
      let yr = (lambda * ((xp - xr) % n + n) - yp) % n
      yr = ((yr % n) + n) % n
      return { tag: 'affine', x: xr, y: yr }
    } else {
      return infinity
    }
  }

  const dx = ((xq - xp) % n + n) % n
  const dy = ((yq - yp) % n + n) % n
  const g = gcd(dx, n)
  if (g > 1n && g < n) return { tag: 'factor', value: g }
  const dxInv = modInverseUnsigned(dx, n)
  if (dxInv === null) {
    const g2 = gcd(dx, n)
    if (g2 > 1n && g2 < n) return { tag: 'factor', value: g2 }
    return infinity
  }
  const lambda = ((dy * dxInv) % n + n) % n
  let xr = (lambda * lambda - xp - xq) % n
  xr = ((xr % n) + n) % n
  let yr = (lambda * ((xp - xr) % n + n) - yp) % n
  yr = ((yr % n) + n) % n
  return { tag: 'affine', x: xr, y: yr }
}

function gcd(a: bigint, b: bigint): bigint {
  a = a < 0n ? -a : a
  b = b < 0n ? -b : b
  while (b !== 0n) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

function modInverseUnsigned(a: bigint, m: bigint): bigint | null {
  if (m === 1n) return 0n
  a = a % m
  let [oldR, r] = [a, m]
  let [oldS, s] = [1n, 0n]
  while (r !== 0n) {
    const q = oldR / r
    ;[oldR, r] = [r, oldR - q * r]
    ;[oldS, s] = [s, oldS - q * s]
  }
  if (oldR !== 1n) return null
  return ((oldS % m) + m) % m
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

function pointAddClosure(): boolean {
  // Curve y^2 = x^3 + 2x + 3 over F_97
  const curve: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }
  const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
  if (!isOnCurve(curve, P)) return false

  const Q: ECPoint = { tag: 'affine', x: 10n, y: 21n }
  if (!isOnCurve(curve, Q)) return false

  const R = pointAdd(curve, P, Q)
  if (R.tag === 'infinity') return false
  return isOnCurve(curve, R)
}

function identityElement(): boolean {
  const curve: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }
  const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
  const PplusInf = pointAdd(curve, P, infinity)
  const InfplusP = pointAdd(curve, infinity, P)
  if (PplusInf.tag !== 'affine' || InfplusP.tag !== 'affine') return false
  return PplusInf.x === P.x && PplusInf.y === P.y &&
         InfplusP.x === P.x && InfplusP.y === P.y
}

function additiveInverse(): boolean {
  const curve: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }
  const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
  const negP = negate(curve, P)
  const sum = pointAdd(curve, P, negP)
  return sum.tag === 'infinity'
}

function associativity(): boolean {
  // Use small curve to verify (P+Q)+R == P+(Q+R)
  // y^2 = x^3 + 7 over F_13 (secp256k1-like)
  const curve: WeierstrassCurve = { a: 0n, b: 7n, p: 13n }
  // Enumerate points
  const points: ECPoint[] = [infinity]
  for (let x = 0; x < 13; x++) {
    const xB = BigInt(x)
    const rhs = ((xB * xB * xB + 7n) % 13n + 13n) % 13n
    for (let y = 0; y < 13; y++) {
      const yB = BigInt(y)
      if ((yB * yB) % 13n === rhs) {
        points.push({ tag: 'affine', x: xB, y: yB })
      }
    }
  }

  // Check associativity on a few triples
  for (let i = 0; i < Math.min(points.length, 5); i++) {
    for (let j = 0; j < Math.min(points.length, 5); j++) {
      for (let k = 0; k < Math.min(points.length, 5); k++) {
        const P = points[i], Q = points[j], R = points[k]
        const PQ = pointAdd(curve, P, Q)
        const left = pointAdd(curve, PQ, R)
        const QR = pointAdd(curve, Q, R)
        const right = pointAdd(curve, P, QR)
        if (!pointsEqual(left, right)) return false
      }
    }
  }
  return true
}

function pointsEqual(P: ECPoint, Q: ECPoint): boolean {
  if (P.tag === 'infinity' && Q.tag === 'infinity') return true
  if (P.tag === 'infinity' || Q.tag === 'infinity') return false
  return P.x === Q.x && P.y === Q.y
}

function discriminantNonZero(): boolean {
  // y^2 = x^3 + 2x + 3 over F_97
  const curve: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }
  return isNonSingular(curve)
}

function singularCurve(): boolean {
  // y^2 = x^3 (a=0, b=0) has discriminant 0
  const curve: WeierstrassCurve = { a: 0n, b: 0n, p: 97n }
  return !isNonSingular(curve)
}

function scalarMulCorrectness(): boolean {
  const curve: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }
  const P: ECPoint = { tag: 'affine', x: 3n, y: 6n }
  // 2P = P + P
  const twoP_direct = pointDouble(curve, P)
  const twoP_scalar = scalarMul(curve, 2n, P)
  return pointsEqual(twoP_direct, twoP_scalar)
}

function hasseBoundCorrectness(): boolean {
  // y^2 = x^3 + 2x + 3 over F_97
  const curve: WeierstrassCurve = { a: 2n, b: 3n, p: 97n }
  const count = countPoints(curve)
  return hasseBound(97n, count)
}

function pointOrderCorrectness(): boolean {
  const curve: WeierstrassCurve = { a: 0n, b: 7n, p: 13n }
  // Find a point and verify its order
  const P: ECPoint = { tag: 'affine', x: 1n, y: 8n }  // 8^2 = 64 = 1+7 = 8 mod 13... let me check
  // Actually: 8^2 = 64 mod 13 = 12. x^3+7 = 1+7 = 8. 12 != 8, so this is wrong.
  // Let's use a verified point: (2, 3) -> 3^2=9, 2^3+7=15=2 mod 13. 9!=2
  // (4, 5) -> 5^2=25=12 mod 13, 4^3+7=71=6 mod 13. 12!=6
  // Let me just enumerate. For p=13, y^2 = x^3 + 7 mod 13
  // x=0: rhs=7, y^2=7 mod 13 -> y=6 (36=10...no). y=5(25=12), y=4(16=3), y=7(49=10), y=8(64=12->no). Hmm
  // y^2 values mod 13: 0,1,4,9,3,12,10,10,12,3,9,4,1
  // So QRs mod 13: {0,1,3,4,9,10,12}
  // x=0: rhs=7, 7 not in QRs -> no point
  // x=1: rhs=8, 8 not in QRs -> no point
  // x=2: rhs=15=2 mod 13, 2 not in QRs -> no point
  // x=3: rhs=34=8, no
  // x=4: rhs=71=6, no
  // x=5: rhs=132=2, no
  // x=6: rhs=223=2, no
  // x=7: rhs=350=12, 12 is QR! y=5 or y=8
  // x=8: rhs=519=12, y=5 or y=8
  // x=9: rhs=736=7, no
  // x=10: rhs=1007=6, no
  // x=11: rhs=1338=9, 9 is QR! y=3 or y=10
  // x=12: rhs=1735=10, 10 is QR! y=6 or y=7
  // So points: inf, (7,5), (7,8), (8,5), (8,8), (11,3), (11,10), (12,6), (12,7) = 9 points
  // Hasse: |9-14| = 5, 2*sqrt(13) ~ 7.2, OK

  const Q: ECPoint = { tag: 'affine', x: 7n, y: 5n }
  if (!isOnCurve(curve, Q)) return false
  const order = pointOrder(curve, Q, 20n)
  // Verify: order * Q should be infinity
  const check = scalarMul(curve, order, Q)
  return check.tag === 'infinity'
}

function ecmFactorization(): boolean {
  // Factor 21 = 3 * 7
  const factor = lenstraECM(21n, 50, 100)
  if (factor === null) return false
  return factor === 3n || factor === 7n
}

function ecmLargerFactorization(): boolean {
  // Factor 77 = 7 * 11
  const factor = lenstraECM(77n, 50, 200)
  if (factor === null) return false
  return factor === 7n || factor === 11n
}

export function runEllipticCurvesTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'point_add_closure', result: pointAddClosure() },
    { name: 'identity_element', result: identityElement() },
    { name: 'additive_inverse', result: additiveInverse() },
    { name: 'associativity', result: associativity() },
    { name: 'discriminant_nonzero', result: discriminantNonZero() },
    { name: 'singular_curve_detection', result: singularCurve() },
    { name: 'scalar_mul_correctness', result: scalarMulCorrectness() },
    { name: 'hasse_bound', result: hasseBoundCorrectness() },
    { name: 'point_order_correctness', result: pointOrderCorrectness() },
    { name: 'ecm_factorization_21', result: ecmFactorization() },
    { name: 'ecm_factorization_77', result: ecmLargerFactorization() },
  ]
}
