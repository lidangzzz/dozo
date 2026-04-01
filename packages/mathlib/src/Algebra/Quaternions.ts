/**
 * Quaternion Algebra: Hamilton product, conjugate, norm, inverse,
 * unit quaternions, rotation representation, SLERP, rotation matrix.
 * Inspired by mathlib4's Algebra.Quaternion.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createQuaternionEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Quaternion', eSort(lvlSucc(lvlZero)))
  env.axiom('UnitQuaternion', eSort(lvlSucc(lvlZero)))
  return env
}

// Quaternion represented as w + xi + yj + zk
export interface Quaternion {
  w: number // real part
  x: number // i component
  y: number // j component
  z: number // k component
}

// Constructors
export function quaternion(w: number, x: number, y: number, z: number): Quaternion {
  return { w, x, y, z }
}

export const zero: Quaternion = { w: 0, x: 0, y: 0, z: 0 }
export const one: Quaternion = { w: 1, x: 0, y: 0, z: 0 }
export const i: Quaternion = { w: 0, x: 1, y: 0, z: 0 }
export const j: Quaternion = { w: 0, x: 0, y: 1, z: 0 }
export const k: Quaternion = { w: 0, x: 0, y: 0, z: 1 }

// Hamilton product
export function hamiltonProduct(q1: Quaternion, q2: Quaternion): Quaternion {
  return {
    w: q1.w * q2.w - q1.x * q2.x - q1.y * q2.y - q1.z * q2.z,
    x: q1.w * q2.x + q1.x * q2.w + q1.y * q2.z - q1.z * q2.y,
    y: q1.w * q2.y - q1.x * q2.z + q1.y * q2.w + q1.z * q2.x,
    z: q1.w * q2.z + q1.x * q2.y - q1.y * q2.x + q1.z * q2.w,
  }
}

// Quaternion addition
export function add(q1: Quaternion, q2: Quaternion): Quaternion {
  return {
    w: q1.w + q2.w,
    x: q1.x + q2.x,
    y: q1.y + q2.y,
    z: q1.z + q2.z,
  }
}

// Quaternion conjugate
export function conjugate(q: Quaternion): Quaternion {
  return { w: q.w, x: -q.x, y: -q.y, z: -q.z }
}

// Quaternion norm
export function norm(q: Quaternion): number {
  return Math.sqrt(q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z)
}

// Quaternion norm squared
export function normSq(q: Quaternion): number {
  return q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z
}

// Quaternion inverse
export function inverse(q: Quaternion): Quaternion | null {
  const n2 = normSq(q)
  if (n2 === 0) return null
  const c = conjugate(q)
  return { w: c.w / n2, x: c.x / n2, y: c.y / n2, z: c.z / n2 }
}

// Scalar multiplication
export function scale(s: number, q: Quaternion): Quaternion {
  return { w: s * q.w, x: s * q.x, y: s * q.y, z: s * q.z }
}

// Normalize to unit quaternion
export function normalize(q: Quaternion): Quaternion | null {
  const n = norm(q)
  if (n === 0) return null
  return { w: q.w / n, x: q.x / n, y: q.y / n, z: q.z / n }
}

// Check if unit quaternion
export function isUnit(q: Quaternion, tol: number = 1e-10): boolean {
  return Math.abs(normSq(q) - 1) < tol
}

// Check equality
export function eq(q1: Quaternion, q2: Quaternion, tol: number = 1e-10): boolean {
  return Math.abs(q1.w - q2.w) < tol &&
    Math.abs(q1.x - q2.x) < tol &&
    Math.abs(q1.y - q2.y) < tol &&
    Math.abs(q1.z - q2.z) < tol
}

// Quaternion to rotation matrix (3x3, flat array row-major)
export function toRotationMatrix(q: Quaternion): number[] {
  const { w, x, y, z } = q
  return [
    1 - 2 * (y * y + z * z), 2 * (x * y - w * z), 2 * (x * z + w * y),
    2 * (x * y + w * z), 1 - 2 * (x * x + z * z), 2 * (y * z - w * x),
    2 * (x * z - w * y), 2 * (y * z + w * x), 1 - 2 * (x * x + y * y),
  ]
}

// Rotation matrix to quaternion (Shepperd's method)
export function fromRotationMatrix(m: number[]): Quaternion {
  const trace = m[0] + m[4] + m[8]
  if (trace > 0) {
    const s = 0.5 / Math.sqrt(trace + 1)
    return {
      w: 0.25 / s,
      x: (m[7] - m[5]) * s,
      y: (m[2] - m[6]) * s,
      z: (m[3] - m[1]) * s,
    }
  } else if (m[0] > m[4] && m[0] > m[8]) {
    const s = 2 * Math.sqrt(1 + m[0] - m[4] - m[8])
    return {
      w: (m[7] - m[5]) / s,
      x: 0.25 * s,
      y: (m[1] + m[3]) / s,
      z: (m[2] + m[6]) / s,
    }
  } else if (m[4] > m[8]) {
    const s = 2 * Math.sqrt(1 + m[4] - m[0] - m[8])
    return {
      w: (m[2] - m[6]) / s,
      x: (m[1] + m[3]) / s,
      y: 0.25 * s,
      z: (m[5] + m[7]) / s,
    }
  } else {
    const s = 2 * Math.sqrt(1 + m[8] - m[0] - m[4])
    return {
      w: (m[3] - m[1]) / s,
      x: (m[2] + m[6]) / s,
      y: (m[5] + m[7]) / s,
      z: 0.25 * s,
    }
  }
}

// Create quaternion from axis-angle representation
export function fromAxisAngle(axis: { x: number; y: number; z: number }, angle: number): Quaternion {
  const len = Math.sqrt(axis.x * axis.x + axis.y * axis.y + axis.z * axis.z)
  if (len === 0) return one
  const halfAngle = angle / 2
  const s = Math.sin(halfAngle) / len
  return {
    w: Math.cos(halfAngle),
    x: axis.x * s,
    y: axis.y * s,
    z: axis.z * s,
  }
}

// Extract axis-angle from quaternion
export function toAxisAngle(q: Quaternion): { axis: { x: number; y: number; z: number }; angle: number } {
  const qn = normalize(q)
  if (qn === null) return { axis: { x: 0, y: 0, z: 1 }, angle: 0 }
  const angle = 2 * Math.acos(Math.max(-1, Math.min(1, qn.w)))
  const s = Math.sqrt(1 - qn.w * qn.w)
  if (s < 1e-10) {
    return { axis: { x: 0, y: 0, z: 1 }, angle: 0 }
  }
  return {
    axis: { x: qn.x / s, y: qn.y / s, z: qn.z / s },
    angle,
  }
}

// Rotate a 3D vector by a unit quaternion
export function rotateVector(q: Quaternion, v: { x: number; y: number; z: number }): { x: number; y: number; z: number } {
  const p: Quaternion = { w: 0, x: v.x, y: v.y, z: v.z }
  const result = hamiltonProduct(hamiltonProduct(q, p), conjugate(q))
  return { x: result.x, y: result.y, z: result.z }
}

// SLERP: Spherical Linear Interpolation
export function slerp(q1: Quaternion, q2: Quaternion, t: number): Quaternion {
  let dotProduct = q1.w * q2.w + q1.x * q2.x + q1.y * q2.y + q1.z * q2.z

  // If the dot product is negative, negate one quaternion to take the shorter path
  let q2Adj = q2
  if (dotProduct < 0) {
    dotProduct = -dotProduct
    q2Adj = { w: -q2.w, x: -q2.x, y: -q2.y, z: -q2.z }
  }

  if (dotProduct > 0.9995) {
    // Linear interpolation for very close quaternions
    return normalize(add(
      scale(1 - t, q1),
      scale(t, q2Adj)
    ))!
  }

  const theta = Math.acos(Math.max(-1, Math.min(1, dotProduct)))
  const sinTheta = Math.sin(theta)
  const w1 = Math.sin((1 - t) * theta) / sinTheta
  const w2 = Math.sin(t * theta) / sinTheta

  return normalize(add(scale(w1, q1), scale(w2, q2Adj)))!
}

// Dot product of two quaternions
export function dot(q1: Quaternion, q2: Quaternion): number {
  return q1.w * q2.w + q1.x * q2.x + q1.y * q2.y + q1.z * q2.z
}

// Verify Hamilton's fundamental identity: i^2 = j^2 = k^2 = ijk = -1
export function verifyHamiltonIdentity(): boolean {
  const i2 = hamiltonProduct(i, i)
  const j2 = hamiltonProduct(j, j)
  const k2 = hamiltonProduct(k, k)
  const ijk = hamiltonProduct(hamiltonProduct(i, j), k)
  const neg1 = { w: -1, x: 0, y: 0, z: 0 }
  return eq(i2, neg1) && eq(j2, neg1) && eq(k2, neg1) && eq(ijk, neg1)
}

// Verify conjugation properties: q * q* = |q|^2
export function verifyConjugateProperties(q: Quaternion): boolean {
  const qqstar = hamiltonProduct(q, conjugate(q))
  const n2 = normSq(q)
  if (Math.abs(qqstar.w - n2) > 1e-10) return false
  if (Math.abs(qqstar.x) > 1e-10) return false
  if (Math.abs(qqstar.y) > 1e-10) return false
  if (Math.abs(qqstar.z) > 1e-10) return false
  return true
}

// Verify inverse: q * q^(-1) = 1
export function verifyInverse(q: Quaternion): boolean {
  if (normSq(q) === 0) return true
  const inv = inverse(q)
  if (inv === null) return false
  const product = hamiltonProduct(q, inv)
  return eq(product, one)
}

// Verify rotation matrix is orthogonal: R * R^T = I
export function verifyRotationOrthogonal(q: Quaternion): boolean {
  const R = toRotationMatrix(q)
  for (let i = 0; i < 3; i++) {
    for (let j = 0; j < 3; j++) {
      let sum = 0
      for (let m = 0; m < 3; m++) {
        sum += R[i * 3 + m] * R[j * 3 + m]
      }
      const expected = i === j ? 1 : 0
      if (Math.abs(sum - expected) > 1e-10) return false
    }
  }
  return true
}

// Verify rotation matrix has det = 1
export function verifyRotationDet(q: Quaternion): boolean {
  const R = toRotationMatrix(q)
  const det = R[0] * (R[4] * R[8] - R[5] * R[7])
    - R[1] * (R[3] * R[8] - R[5] * R[6])
    + R[2] * (R[3] * R[7] - R[4] * R[6])
  return Math.abs(det - 1) < 1e-10
}

// Verify SLERP endpoints: slerp(q1, q2, 0) = q1, slerp(q1, q2, 1) = q2
export function verifySlerpEndpoints(q1: Quaternion, q2: Quaternion): boolean {
  const start = slerp(q1, q2, 0)
  const end = slerp(q1, q2, 1)
  return eq(start, q1) && eq(end, q2)
}

// Verify rotation preserves vector length
export function verifyRotatePreservesLength(): boolean {
  const q = fromAxisAngle({ x: 1, y: 1, z: 0 }, Math.PI / 3)
  const v = { x: 1, y: 2, z: 3 }
  const rv = rotateVector(q, v)
  const origLen = Math.sqrt(v.x * v.x + v.y * v.y + v.z * v.z)
  const newLen = Math.sqrt(rv.x * rv.x + rv.y * rv.y + rv.z * rv.z)
  return Math.abs(origLen - newLen) < 1e-10
}

// Verify rotation matrix roundtrip
export function verifyRotationMatrixRoundtrip(): boolean {
  const q = fromAxisAngle({ x: 0, y: 1, z: 0 }, Math.PI / 6)
  const m = toRotationMatrix(q)
  const q2 = fromRotationMatrix(m)
  return eq(q, q2) || eq(q, scale(-1, q2))
}

// Theorems
export function runQuaternionTheorems(): { name: string; result: boolean }[] {
  const q1 = quaternion(1, 2, 3, 4)
  const q2 = quaternion(5, 6, 7, 8)
  const qAxis = fromAxisAngle({ x: 0, y: 0, z: 1 }, Math.PI / 4)
  const qAxis2 = fromAxisAngle({ x: 1, y: 0, z: 0 }, Math.PI / 3)

  return [
    { name: 'hamilton_identity', result: verifyHamiltonIdentity() },
    { name: 'conjugate_props_q1', result: verifyConjugateProperties(q1) },
    { name: 'conjugate_props_q2', result: verifyConjugateProperties(q2) },
    { name: 'inverse_q1', result: verifyInverse(q1) },
    { name: 'inverse_q2', result: verifyInverse(q2) },
    { name: 'rotation_orthogonal_z', result: verifyRotationOrthogonal(qAxis) },
    { name: 'rotation_orthogonal_x', result: verifyRotationOrthogonal(qAxis2) },
    { name: 'rotation_det_z', result: verifyRotationDet(qAxis) },
    { name: 'rotation_det_x', result: verifyRotationDet(qAxis2) },
    { name: 'rotation_identity', result: verifyRotationOrthogonal(one) && verifyRotationDet(one) },
    { name: 'slerp_idempotent', result: verifySlerpIdempotent(qAxis) },
    { name: 'slerp_endpoints', result: verifySlerpEndpoints(qAxis, qAxis2) },
    { name: 'rotate_preserves_length', result: verifyRotatePreservesLength() },
    { name: 'rotation_matrix_roundtrip', result: verifyRotationMatrixRoundtrip() },
  ]
}

function verifySlerpIdempotent(q: Quaternion): boolean {
  const result1 = slerp(q, q, 0.0)
  const result2 = slerp(q, q, 0.5)
  const result3 = slerp(q, q, 1.0)
  return eq(result1, q) && eq(result2, q) && eq(result3, q)
}
