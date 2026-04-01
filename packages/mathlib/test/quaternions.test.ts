/**
 * Tests for Quaternion Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createQuaternionEnv,
  quaternion,
  zero,
  one,
  i,
  j,
  k,
  hamiltonProduct,
  add,
  conjugate,
  norm,
  normSq,
  inverse,
  scale,
  normalize,
  isUnit,
  eq,
  toRotationMatrix,
  fromRotationMatrix,
  fromAxisAngle,
  toAxisAngle,
  rotateVector,
  slerp,
  dot,
  verifyHamiltonIdentity,
  verifyConjugateProperties,
  verifyInverse,
  verifyRotationOrthogonal,
  verifyRotationDet,
  verifySlerpEndpoints,
  runQuaternionTheorems
} from '../src/Algebra/Quaternions'

describe('Quaternion Algebra', () => {
  it('should create environment', () => {
    const env = createQuaternionEnv()
    expect(env.has('Quaternion')).toBe(true)
    expect(env.has('UnitQuaternion')).toBe(true)
  })

  it('should compute Hamilton product with identity', () => {
    const q = quaternion(1, 2, 3, 4)
    expect(eq(hamiltonProduct(one, q), q)).toBe(true)
    expect(eq(hamiltonProduct(q, one), q)).toBe(true)
  })

  it('should satisfy Hamilton identity i^2 = j^2 = k^2 = ijk = -1', () => {
    expect(verifyHamiltonIdentity()).toBe(true)
  })

  it('should compute Hamilton product for ij = k', () => {
    expect(eq(hamiltonProduct(i, j), k)).toBe(true)
  })

  it('should compute Hamilton product for jk = i', () => {
    expect(eq(hamiltonProduct(j, k), i)).toBe(true)
  })

  it('should compute Hamilton product for ki = j', () => {
    expect(eq(hamiltonProduct(k, i), j)).toBe(true)
  })

  it('should compute Hamilton product non-commutatively', () => {
    const q1 = quaternion(1, 2, 3, 4)
    const q2 = quaternion(5, 6, 7, 8)
    const p12 = hamiltonProduct(q1, q2)
    const p21 = hamiltonProduct(q2, q1)
    expect(eq(p12, p21)).toBe(false)
  })

  it('should compute conjugate', () => {
    const q = quaternion(1, 2, 3, 4)
    const c = conjugate(q)
    expect(c.w).toBe(1)
    expect(c.x).toBe(-2)
    expect(c.y).toBe(-3)
    expect(c.z).toBe(-4)
  })

  it('should compute norm', () => {
    const q = quaternion(1, 2, 3, 4)
    expect(norm(q)).toBeCloseTo(Math.sqrt(30), 10)
  })

  it('should satisfy q * q* = |q|^2', () => {
    const q = quaternion(1, 2, 3, 4)
    const qqstar = hamiltonProduct(q, conjugate(q))
    const n2 = normSq(q)
    expect(qqstar.w).toBeCloseTo(n2, 10)
    expect(qqstar.x).toBeCloseTo(0, 10)
    expect(qqstar.y).toBeCloseTo(0, 10)
    expect(qqstar.z).toBeCloseTo(0, 10)
  })

  it('should compute inverse', () => {
    expect(verifyInverse(quaternion(1, 2, 3, 4))).toBe(true)
    expect(inverse(zero)).toBe(null)
  })

  it('should normalize quaternion', () => {
    const q = quaternion(3, 4, 0, 0)
    const n = normalize(q)!
    expect(isUnit(n)).toBe(true)
    expect(n.w).toBeCloseTo(0.6, 10)
    expect(n.x).toBeCloseTo(0.8, 10)
  })

  it('should create quaternion from axis-angle', () => {
    const q = fromAxisAngle({ x: 0, y: 0, z: 1 }, Math.PI / 2)
    expect(isUnit(q)).toBe(true)
    expect(q.w).toBeCloseTo(Math.cos(Math.PI / 4), 10)
    expect(q.z).toBeCloseTo(Math.sin(Math.PI / 4), 10)
    expect(q.x).toBeCloseTo(0, 10)
    expect(q.y).toBeCloseTo(0, 10)
  })

  it('should extract axis-angle from quaternion', () => {
    const axis = { x: 1, y: 0, z: 0 }
    const angle = Math.PI / 3
    const q = fromAxisAngle(axis, angle)
    const aa = toAxisAngle(q)
    expect(aa.angle).toBeCloseTo(angle, 5)
    expect(aa.axis.x).toBeCloseTo(1, 5)
    expect(aa.axis.y).toBeCloseTo(0, 5)
    expect(aa.axis.z).toBeCloseTo(0, 5)
  })

  it('should rotate vectors correctly', () => {
    const q = fromAxisAngle({ x: 0, y: 0, z: 1 }, Math.PI / 2)
    const v = { x: 1, y: 0, z: 0 }
    const rv = rotateVector(q, v)
    expect(rv.x).toBeCloseTo(0, 5)
    expect(rv.y).toBeCloseTo(1, 5)
    expect(rv.z).toBeCloseTo(0, 5)
  })

  it('should preserve vector length under rotation', () => {
    const q = fromAxisAngle({ x: 1, y: 1, z: 0 }, Math.PI / 3)
    const v = { x: 1, y: 2, z: 3 }
    const rv = rotateVector(q, v)
    const origLen = Math.sqrt(v.x * v.x + v.y * v.y + v.z * v.z)
    const newLen = Math.sqrt(rv.x * rv.x + rv.y * rv.y + rv.z * rv.z)
    expect(newLen).toBeCloseTo(origLen, 10)
  })

  it('should produce orthogonal rotation matrix', () => {
    const q = fromAxisAngle({ x: 0, y: 1, z: 0 }, Math.PI / 4)
    expect(verifyRotationOrthogonal(q)).toBe(true)
    expect(verifyRotationDet(q)).toBe(true)
  })

  it('should compute SLERP', () => {
    const q1 = fromAxisAngle({ x: 0, y: 0, z: 1 }, 0)
    const q2 = fromAxisAngle({ x: 0, y: 0, z: 1 }, Math.PI / 2)
    const mid = slerp(q1, q2, 0.5)
    expect(isUnit(mid)).toBe(true)
    const aa = toAxisAngle(mid)
    expect(aa.angle).toBeCloseTo(Math.PI / 4, 5)
  })

  it('should satisfy SLERP endpoints', () => {
    const q1 = fromAxisAngle({ x: 0, y: 0, z: 1 }, 0)
    const q2 = fromAxisAngle({ x: 0, y: 0, z: 1 }, Math.PI / 3)
    expect(verifySlerpEndpoints(q1, q2)).toBe(true)
  })

  it('should roundtrip rotation matrix', () => {
    const q = fromAxisAngle({ x: 0, y: 1, z: 0 }, Math.PI / 6)
    const m = toRotationMatrix(q)
    const q2 = fromRotationMatrix(m)
    expect(eq(q, q2) || eq(q, scale(-1, q2))).toBe(true)
  })

  it('should pass all quaternion theorem tests', () => {
    const results = runQuaternionTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
