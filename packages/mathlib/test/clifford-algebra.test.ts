/**
 * Tests for Clifford Algebra (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCliffordAlgebraEnv,
  cliffordAlgebra,
  scalarOne,
  scalar,
  vector,
  bivector,
  grade,
  gradeProjection,
  vectorPart,
  bivectorPart,
  trivectorPart,
  inPinGroup,
  inSpinGroup,
  rotateVector,
  rotor,
  gammaMatrices,
  gamma5,
  runCliffordAlgebraTheorems,
} from '../src/Algebra/CliffordAlgebra'

describe('Clifford Algebra', () => {
  it('should create environment', () => {
    const env = createCliffordAlgebraEnv()
    expect(env.has('CliffordAlgebra')).toBe(true)
    expect(env.has('GeometricProduct')).toBe(true)
    expect(env.has('SpinGroup')).toBe(true)
  })

  it('should create scalars and vectors', () => {
    const one = scalarOne()
    expect(one.get(0)).toBe(1)

    const s = scalar(5)
    expect(s.get(0)).toBe(5)

    const e1 = vector(0)
    expect(e1.get(1)).toBe(1)

    const bv = bivector(0, 1)
    expect(bv.get(3)).toBe(1) // (1<<0) | (1<<1) = 3
  })

  it('should compute grade of basis elements', () => {
    expect(grade(0)).toBe(0)    // scalar
    expect(grade(1)).toBe(1)    // e_0
    expect(grade(2)).toBe(1)    // e_1
    expect(grade(3)).toBe(2)    // e_0 ^ e_1
    expect(grade(7)).toBe(3)    // e_0 ^ e_1 ^ e_2
  })

  it('should compute e1^2 = -1 in Cl(0,1)', () => {
    const cl = cliffordAlgebra(0, 1)
    const e1 = vector(0)
    const e1sq = cl.geometricProduct(e1, e1)
    expect(cl.scalarPart(e1sq)).toBe(-1)
  })

  it('should compute e1^2 = +1 in Cl(1,0)', () => {
    const cl = cliffordAlgebra(1, 0)
    const e1 = vector(0)
    const e1sq = cl.geometricProduct(e1, e1)
    expect(cl.scalarPart(e1sq)).toBe(1)
  })

  it('should verify quaternion relations in Cl(0,2)', () => {
    const cl = cliffordAlgebra(0, 2)
    const e1 = vector(0)
    const e2 = vector(1)

    expect(cl.scalarPart(cl.geometricProduct(e1, e1))).toBe(-1)
    expect(cl.scalarPart(cl.geometricProduct(e2, e2))).toBe(-1)

    // Anticommutation: e1e2 + e2e1 = 0
    const e1e2 = cl.geometricProduct(e1, e2)
    const e2e1 = cl.geometricProduct(e2, e1)
    const sum = cl.add(e1e2, e2e1)
    expect(sum.size).toBe(0)
  })

  it('should perform wedge product of orthogonal vectors', () => {
    const cl = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    const e2 = vector(1)

    const wedge = cl.wedge(e1, e2)
    const gp = cl.geometricProduct(e1, e2)
    // For orthogonal vectors, wedge = geometric product
    expect(wedge.size).toBe(gp.size)
    for (const [k, v] of wedge) {
      expect(Math.abs((gp.get(k) ?? 0) - v)).toBeLessThan(1e-10)
    }
  })

  it('should produce zero wedge product for parallel vectors', () => {
    const cl = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    expect(cl.wedge(e1, e1).size).toBe(0)
  })

  it('should reverse bivectors (negation)', () => {
    const cl = cliffordAlgebra(3, 0)
    const e12 = cl.geometricProduct(vector(0), vector(1))
    const e12Rev = cl.reverse(e12)
    const sum = cl.add(e12, e12Rev)
    expect(sum.size).toBe(0)
  })

  it('should perform grade involution on vectors and bivectors', () => {
    const cl = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    const e12 = cl.geometricProduct(vector(0), vector(1))

    // Grade involution of vector = -vector
    const sum1 = cl.add(e1, cl.gradeInvolution(e1))
    expect(sum1.size).toBe(0)

    // Grade involution of bivector = +bivector
    const e12_gi = cl.gradeInvolution(e12)
    const sum2 = cl.add(e12, cl.scale(-1, e12_gi))
    expect(sum2.size).toBe(0)
  })

  it('should project multivector grades', () => {
    const cl = cliffordAlgebra(3, 0)
    const e1 = vector(0)
    const e2 = vector(1)
    const e12 = cl.geometricProduct(e1, e2)
    const combined = cl.add(cl.add(scalar(1), e1), e12)

    expect(vectorPart(combined).size).toBe(1)
    expect(bivectorPart(combined).size).toBe(1)
    expect(trivectorPart(combined).size).toBe(0)
  })

  it('should check Pin and Spin group membership', () => {
    const cl = cliffordAlgebra(3, 0)
    const r = rotor(cl, 0, 1, Math.PI / 4)
    expect(inPinGroup(cl, r)).toBe(true)
    expect(inSpinGroup(cl, r)).toBe(true)
  })

  it('should rotate vectors using a rotor', () => {
    const cl = cliffordAlgebra(3, 0)
    const r = rotor(cl, 0, 1, Math.PI / 2)
    const e1 = vector(0)
    const rotated = rotateVector(cl, r, e1)
    const vPart = vectorPart(rotated)
    const e2coef = vPart.get(2)
    expect(Math.abs(Math.abs(e2coef ?? 0) - 1)).toBeLessThan(0.01)
  })

  it('should generate gamma matrices of correct shape', () => {
    const gammas = gammaMatrices()
    expect(gammas.length).toBe(4)
    for (const g of gammas) {
      expect(g.length).toBe(4)
      for (const row of g) {
        expect(row.length).toBe(4)
      }
    }
  })

  it('should generate gamma5 of correct shape', () => {
    const g5 = gamma5()
    expect(g5.length).toBe(4)
    for (const row of g5) {
      expect(row.length).toBe(4)
    }
  })

  it('should pass all Clifford algebra theorem tests', () => {
    const results = runCliffordAlgebraTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
