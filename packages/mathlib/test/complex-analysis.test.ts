/**
 * Tests for Complex Analysis (inspired by mathlib4's Analysis.Complex.*)
 */

import { describe, it, expect } from 'vitest'
import {
  createComplexAnalysisEnv,
  // Complex number operations
  cmk,
  cofReal,
  cadd,
  csub,
  cmul,
  cneg,
  cconj,
  cabs,
  cabsSq,
  carg,
  cinv,
  cdiv,
  cexp,
  clog,
  cpow,
  csin,
  ccos,
  cscale,
  ceq,
  CZero,
  COne,
  CI,
  // Complex analysis functions
  cauchyRiemann,
  complexDerivative,
  contourIntegral,
  cauchyIntegralFormula,
  residue,
  argumentPrinciple,
  roucheTheorem,
  conformalMap,
  maxModulus,
  polyRoots,
  runComplexAnalysisTheorems,
} from '../src/Analysis/ComplexAnalysis'

const EPS = 1e-6

describe('Complex Analysis: Environment', () => {
  it('should create an environment with Complex, Holomorphic, ContourIntegral axioms', () => {
    const env = createComplexAnalysisEnv()
    expect(env.has('Complex')).toBe(true)
    expect(env.has('Holomorphic')).toBe(true)
    expect(env.has('ContourIntegral')).toBe(true)
  })
})

describe('Complex number operations', () => {
  it('should create complex numbers', () => {
    const z = cmk(3, 4)
    expect(z.re).toBe(3)
    expect(z.im).toBe(4)
  })

  it('should add complex numbers', () => {
    const z = cadd(cmk(1, 2), cmk(3, 4))
    expect(z.re).toBe(4)
    expect(z.im).toBe(6)
  })

  it('should subtract complex numbers', () => {
    const z = csub(cmk(3, 4), cmk(1, 2))
    expect(z.re).toBe(2)
    expect(z.im).toBe(2)
  })

  it('should multiply complex numbers', () => {
    // (1+2i)(3+4i) = -5 + 10i
    const z = cmul(cmk(1, 2), cmk(3, 4))
    expect(z.re).toBe(-5)
    expect(z.im).toBe(10)
  })

  it('should divide complex numbers', () => {
    // (1+2i)/(1+i) = (3+i)/2
    const z = cdiv(cmk(1, 2), cmk(1, 1))
    expect(z.re).toBeCloseTo(1.5, 10)
    expect(z.im).toBeCloseTo(0.5, 10)
  })

  it('should compute conjugate', () => {
    const z = cconj(cmk(3, 4))
    expect(z.re).toBe(3)
    expect(z.im).toBe(-4)
  })

  it('should compute absolute value', () => {
    expect(cabs(cmk(3, 4))).toBeCloseTo(5, 10)
    expect(cabsSq(cmk(3, 4))).toBe(25)
  })

  it('should compute argument', () => {
    expect(carg(COne)).toBeCloseTo(0, 10)
    expect(carg(CI)).toBeCloseTo(Math.PI / 2, 10)
    expect(carg(cmk(-1, 0))).toBeCloseTo(Math.PI, 10)
  })

  it('should compute exp', () => {
    const z = cexp(cmk(0, Math.PI))
    expect(z.re).toBeCloseTo(-1, 10)
    expect(z.im).toBeCloseTo(0, 10)
  })

  it('should compute log', () => {
    const z = clog(cmk(-1, 0))
    expect(z.re).toBeCloseTo(0, 10)
    expect(z.im).toBeCloseTo(Math.PI, 10)
  })

  it('should compute power', () => {
    const z = cpow(CI, cofReal(2))
    expect(z.re).toBeCloseTo(-1, 10)
    expect(z.im).toBeCloseTo(0, 10)
  })

  it('should compute sin and cos', () => {
    const s = csin(CZero)
    expect(s.re).toBeCloseTo(0, 10)
    expect(s.im).toBeCloseTo(0, 10)

    const c = ccos(CZero)
    expect(c.re).toBeCloseTo(1, 10)
    expect(c.im).toBeCloseTo(0, 10)
  })

  it('should negate', () => {
    const z = cneg(cmk(1, 2))
    expect(z.re).toBe(-1)
    expect(z.im).toBe(-2)
  })

  it('should scale', () => {
    const z = cscale(3, cmk(1, 2))
    expect(z.re).toBe(3)
    expect(z.im).toBe(6)
  })

  it('should check equality', () => {
    expect(ceq(cmk(1, 2), cmk(1, 2))).toBe(true)
    expect(ceq(cmk(1, 2), cmk(1, 3))).toBe(false)
  })
})

describe('Cauchy-Riemann equations', () => {
  it('should hold for f(z) = z^2', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    expect(cauchyRiemann(f, cmk(1, 2))).toBe(true)
    expect(cauchyRiemann(f, cmk(-1, 0.5))).toBe(true)
  })

  it('should hold for f(z) = exp(z)', () => {
    expect(cauchyRiemann(cexp, cmk(0.5, 0.3))).toBe(true)
  })

  it('should hold for f(z) = sin(z)', () => {
    expect(cauchyRiemann(csin, cmk(0.5, 0.3))).toBe(true)
  })

  it('should NOT hold for f(z) = conj(z)', () => {
    const conjFn = (z: ReturnType<typeof cmk>) => cconj(z)
    expect(cauchyRiemann(conjFn, cmk(1, 1))).toBe(false)
  })
})

describe('Complex derivative', () => {
  it('should compute d/dz(z^2) = 2z', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    const z = cmk(1, 2)
    const deriv = complexDerivative(f, z)
    // 2z = 2 + 4i
    expect(deriv.re).toBeCloseTo(2, 4)
    expect(deriv.im).toBeCloseTo(4, 4)
  })

  it('should compute d/dz(exp(z)) = exp(z)', () => {
    const z = cmk(0.5, 0.3)
    const deriv = complexDerivative(cexp, z)
    const expected = cexp(z)
    expect(deriv.re).toBeCloseTo(expected.re, 4)
    expect(deriv.im).toBeCloseTo(expected.im, 4)
  })
})

describe('Contour integral', () => {
  it('should compute ∮ 1/(z-a) dz = 2πi for contour around a', () => {
    const a = cmk(0.3, 0.2)
    const f = (z: ReturnType<typeof cmk>) => cdiv(COne, csub(z, a))
    const gamma = (t: number) => cadd(a, cmk(Math.cos(t), Math.sin(t)))
    const gammaPrime = (t: number) => cmk(-Math.sin(t), Math.cos(t))
    const result = contourIntegral(f, gamma, gammaPrime, 0, 2 * Math.PI, 10000)
    // Should be 2πi
    expect(result.re).toBeCloseTo(0, 3)
    expect(result.im).toBeCloseTo(2 * Math.PI, 3)
  })
})

describe('Cauchy integral formula', () => {
  it('should recover f(a) for f(z) = z^2', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    const a = cmk(0.5, 0.3)
    const result = cauchyIntegralFormula(f, a, 1.0, 10000)
    const expected = f(a)
    expect(result.re).toBeCloseTo(expected.re, 3)
    expect(result.im).toBeCloseTo(expected.im, 3)
  })

  it('should recover f(a) for f(z) = exp(z)', () => {
    const a = cmk(0.2, 0.1)
    const result = cauchyIntegralFormula(cexp, a, 0.8, 10000)
    const expected = cexp(a)
    expect(result.re).toBeCloseTo(expected.re, 3)
    expect(result.im).toBeCloseTo(expected.im, 3)
  })
})

describe('Residue', () => {
  it('should compute residue of 1/(z-a) at z=a as 1', () => {
    const a = cmk(0.3, 0.2)
    const f = (z: ReturnType<typeof cmk>) => cdiv(COne, csub(z, a))
    const res = residue(f, a, 0.01, 10000)
    expect(res.re).toBeCloseTo(1, 3)
    expect(res.im).toBeCloseTo(0, 3)
  })

  it('should compute residue of 1/z^2 at z=0 as 0', () => {
    const f = (z: ReturnType<typeof cmk>) => cdiv(COne, cmul(z, z))
    const res = residue(f, CZero, 0.01, 10000)
    expect(res.re).toBeCloseTo(0, 3)
    expect(res.im).toBeCloseTo(0, 3)
  })
})

describe('Argument principle', () => {
  it('should count 2 zeros for f(z) = z^2 inside |z|=1', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    const fp = (z: ReturnType<typeof cmk>) => cscale(2, z)
    const count = argumentPrinciple(f, fp, CZero, 1.0, 10000)
    expect(count).toBe(2)
  })

  it('should count 1 zero for f(z) = z inside |z|=1', () => {
    const f = (z: ReturnType<typeof cmk>) => z
    const fp = (_z: ReturnType<typeof cmk>) => COne
    const count = argumentPrinciple(f, fp, CZero, 1.0, 10000)
    expect(count).toBe(1)
  })
})

describe("Rouché's theorem", () => {
  it('should verify z^2 and z^2+1 have same zeros inside |z|=2', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    const g = (z: ReturnType<typeof cmk>) => cadd(cmul(z, z), COne)
    expect(roucheTheorem(f, g, CZero, 2.0)).toBe(true)
  })
})

describe('Conformal map', () => {
  it('should verify exp(z) is conformal', () => {
    expect(conformalMap(cexp, cmk(0.5, 0.3))).toBe(true)
  })

  it('should verify z^2 is conformal away from 0', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    expect(conformalMap(f, cmk(1, 1))).toBe(true)
  })
})

describe('Maximum modulus principle', () => {
  it('should hold for exp(z) on |z| <= 1', () => {
    expect(maxModulus(cexp, CZero, 1.0)).toBe(true)
  })

  it('should hold for z^2 on a disk', () => {
    const f = (z: ReturnType<typeof cmk>) => cmul(z, z)
    expect(maxModulus(f, cmk(0.5, 0), 0.5)).toBe(true)
  })
})

describe('Polynomial roots (Fundamental theorem of algebra)', () => {
  it('should find roots of z^2 + 1 = 0 as ±i', () => {
    const roots = polyRoots([COne, CZero, COne])
    expect(roots.length).toBe(2)
    const hasI = roots.some(r => Math.abs(r.re) < 0.01 && Math.abs(r.im - 1) < 0.01)
    const hasNegI = roots.some(r => Math.abs(r.re) < 0.01 && Math.abs(r.im + 1) < 0.01)
    expect(hasI).toBe(true)
    expect(hasNegI).toBe(true)
  })

  it('should find 3 roots of z^3 - 1 = 0', () => {
    const roots = polyRoots([cneg(COne), CZero, CZero, COne])
    expect(roots.length).toBe(3)
    // All roots should satisfy z^3 - 1 ≈ 0
    for (const r of roots) {
      const z3 = cmul(cmul(r, r), r)
      const val = csub(z3, COne)
      expect(cabs(val)).toBeLessThan(0.01)
    }
  })
})

describe('Run all complex analysis theorems', () => {
  it('should pass all theorem tests', () => {
    const results = runComplexAnalysisTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
