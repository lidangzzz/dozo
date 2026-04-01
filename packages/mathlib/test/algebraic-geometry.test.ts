/**
 * Tests for Algebraic Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createAlgebraicGeometryEnv,
  idealMembership,
  groebnerBasis,
  varietyDimension,
  bezoutTheorem,
  hilbertNullstellensatz,
  projectiveSpace,
  isSmoothPoint,
  tangentSpace,
  intersectionMultiplicity,
  ellipticCurveAdd,
  ellipticCurveScalarMult,
  runAlgebraicGeometryTheorems,
} from '../src/Geometry/AlgebraicGeometry'
import type { EllipticCurvePoint } from '../src/Geometry/AlgebraicGeometry'

describe('Algebraic Geometry', () => {
  it('should create environment with Variety, Ideal, Scheme axioms', () => {
    const env = createAlgebraicGeometryEnv()
    expect(env.has('Variety')).toBe(true)
    expect(env.has('Ideal')).toBe(true)
    expect(env.has('Scheme')).toBe(true)
  })

  // --- Ideal Membership ---
  describe('Ideal Membership', () => {
    it('should detect x^2-1 as member of ideal <x-1>', () => {
      // x^2 - 1 = (x+1)(x-1)
      expect(idealMembership([-1, 0, 1], [-1, 1])).toBe(true)
    })

    it('should detect x^3 - x as member of ideal <x^2 - 1>', () => {
      // x^3 - x = x(x^2 - 1)
      expect(idealMembership([0, -1, 0, 1], [-1, 0, 1])).toBe(true)
    })

    it('should reject x^2 from ideal <x - 1>', () => {
      expect(idealMembership([0, 0, 1], [-1, 1])).toBe(false)
    })

    it('should detect 0 in any ideal', () => {
      expect(idealMembership([0], [-1, 1])).toBe(true)
      expect(idealMembership([0], [2, 3])).toBe(true)
    })

    it('should detect membership in multi-generator ideal', () => {
      // x^2 - 1 is in <x-1, x+1> since gcd(x-1, x+1) = 1 which divides everything
      expect(idealMembership([-1, 0, 1], [[-1, 1], [1, 1]])).toBe(true)
    })

    it('should handle empty generator set (only zero polynomial)', () => {
      expect(idealMembership([0], [])).toBe(true)
      expect(idealMembership([1], [])).toBe(false)
    })
  })

  // --- Groebner Basis ---
  describe('Groebner Basis', () => {
    it('should compute reduced Groebner basis for univariate ideal', () => {
      // Ideal <x^2 - 1, x - 1>: gcd = x - 1
      const gb = groebnerBasis([[-1, 0, 1], [-1, 1]])
      expect(gb.length).toBe(1)
      expect(gb[0][0]).toBeCloseTo(-1, 10)
      expect(gb[0][1]).toBeCloseTo(1, 10)
    })

    it('should compute Groebner basis for coprime polynomials', () => {
      // Ideal <x, x-1>: gcd = 1
      const gb = groebnerBasis([[0, 1], [-1, 1]])
      expect(gb.length).toBe(1)
      expect(gb[0]).toEqual([1])
    })

    it('should return empty for empty ideal', () => {
      expect(groebnerBasis([])).toEqual([])
    })

    it('should handle single polynomial', () => {
      const gb = groebnerBasis([[-1, 0, 1]])
      expect(gb.length).toBe(1)
      expect(gb[0][0]).toBeCloseTo(-1, 10)
      expect(gb[0][1]).toBeCloseTo(0, 10)
      expect(gb[0][2]).toBeCloseTo(1, 10)
    })
  })

  // --- Variety Dimension ---
  describe('Variety Dimension', () => {
    it('should return 0 for polynomial with finite roots', () => {
      // V(x^2 - 1) has two roots: {-1, 1}
      expect(varietyDimension([[-1, 0, 1]])).toBe(0)
    })

    it('should return -1 for constant nonzero polynomial (empty variety)', () => {
      expect(varietyDimension([[1]])).toBe(-1)
    })

    it('should return 1 for empty set of polynomials (whole space)', () => {
      expect(varietyDimension([])).toBe(1)
    })

    it('should return 0 for intersecting polynomials', () => {
      // V(x^2 - 1, x - 1): common root at x=1
      expect(varietyDimension([[-1, 0, 1], [-1, 1]])).toBe(0)
    })

    it('should return -1 for polynomials with no common root', () => {
      // V(x, x-1): no common root
      expect(varietyDimension([[0, 1], [-1, 1]])).toBe(-1)
    })
  })

  // --- Bezout's Theorem ---
  describe('Bezout\'s Theorem', () => {
    it('should hold for x^2-1 and x^2+1', () => {
      const f = [-1, 0, 1] // x^2 - 1
      const g = [1, 0, 1]  // x^2 + 1
      expect(bezoutTheorem(f, g)).toBe(true)
    })

    it('should hold for x^2-1 and x-1 (with common factor)', () => {
      const f = [-1, 0, 1] // x^2 - 1
      const g = [-1, 1]    // x - 1
      expect(bezoutTheorem(f, g)).toBe(true)
    })

    it('should hold for coprime polynomials x and x-1', () => {
      expect(bezoutTheorem([0, 1], [-1, 1])).toBe(true)
    })

    it('should hold for x^3 and x^2', () => {
      // gcd = x^2, lcm = x^3, deg(lcm) = 3 = 3 + 2 - 2
      expect(bezoutTheorem([0, 0, 0, 1], [0, 0, 1])).toBe(true)
    })
  })

  // --- Hilbert's Nullstellensatz ---
  describe('Hilbert\'s Nullstellensatz', () => {
    it('should verify for polynomials with no common root', () => {
      // x and x-1 have no common root
      expect(hilbertNullstellensatz([[0, 1], [-1, 1]])).toBe(true)
    })

    it('should verify for polynomials with common root', () => {
      // x^2 - 1 and x - 1 share root x=1
      expect(hilbertNullstellensatz([[-1, 0, 1], [-1, 1]])).toBe(true)
    })

    it('should verify for coprime polynomials', () => {
      // x^2 + 1 and x - 1: no common root over reals (but gcd is 1)
      expect(hilbertNullstellensatz([[1, 0, 1], [-1, 1]])).toBe(true)
    })
  })

  // --- Projective Space ---
  describe('Projective Space', () => {
    it('should create normalized projective point', () => {
      const pt = projectiveSpace(2, [2, 4, 6])
      expect(pt.dimension).toBe(2)
      expect(pt.coordinates[0]).toBeCloseTo(1, 10)
      expect(pt.coordinates[1]).toBeCloseTo(2, 10)
      expect(pt.coordinates[2]).toBeCloseTo(3, 10)
    })

    it('should create point where second coordinate is first nonzero', () => {
      const pt = projectiveSpace(2, [0, 3, 6])
      expect(pt.coordinates[0]).toBeCloseTo(0, 10)
      expect(pt.coordinates[1]).toBeCloseTo(1, 10)
      expect(pt.coordinates[2]).toBeCloseTo(2, 10)
    })

    it('should throw for all-zero coordinates', () => {
      expect(() => projectiveSpace(1, [0, 0])).toThrow()
    })

    it('should throw for wrong number of coordinates', () => {
      expect(() => projectiveSpace(2, [1, 2])).toThrow()
    })

    it('should handle P^1', () => {
      const pt = projectiveSpace(1, [3, 5])
      expect(pt.dimension).toBe(1)
      expect(pt.coordinates[0]).toBeCloseTo(1, 10)
      expect(pt.coordinates[1]).toBeCloseTo(5 / 3, 10)
    })
  })

  // --- Smooth Points ---
  describe('Smooth Points', () => {
    it('should identify smooth point on circle', () => {
      const circle = (p: number[]): number => p[0] * p[0] + p[1] * p[1] - 1
      expect(isSmoothPoint([circle], [1, 0])).toBe(true)
    })

    it('should identify smooth point on parabola', () => {
      const parabola = (p: number[]): number => p[1] - p[0] * p[0]
      expect(isSmoothPoint([parabola], [2, 4])).toBe(true)
    })

    it('should return false for point not on variety', () => {
      const circle = (p: number[]): number => p[0] * p[0] + p[1] * p[1] - 1
      expect(isSmoothPoint([circle], [2, 2])).toBe(false)
    })

    it('should return true for empty variety (whole space is smooth)', () => {
      expect(isSmoothPoint([], [1, 2, 3])).toBe(true)
    })

    it('should detect singular point on cusp', () => {
      // y^2 = x^3, i.e., f(x,y) = y^2 - x^3
      const cusp = (p: number[]): number => p[1] * p[1] - p[0] * p[0] * p[0]
      // At origin (0,0), gradient is (0, 0) -> singular
      expect(isSmoothPoint([cusp], [0, 0])).toBe(false)
    })
  })

  // --- Tangent Space ---
  describe('Tangent Space', () => {
    it('should compute tangent space at point on circle', () => {
      const circle = (p: number[]): number => p[0] * p[0] + p[1] * p[1] - 1
      const ts = tangentSpace([circle], [1, 0])
      // At (1,0), gradient is (2, 0), tangent is along y-axis
      expect(ts.length).toBe(1)
      expect(Math.abs(ts[0][0])).toBeLessThan(1e-6)
      expect(Math.abs(Math.abs(ts[0][1]) - 1)).toBeLessThan(1e-6)
    })

    it('should compute tangent space at point on parabola', () => {
      const parabola = (p: number[]): number => p[1] - p[0] * p[0]
      const ts = tangentSpace([parabola], [0, 0])
      // At origin, gradient is (0, 1), tangent along x-axis
      expect(ts.length).toBe(1)
      expect(Math.abs(Math.abs(ts[0][0]) - 1)).toBeLessThan(1e-6)
      expect(Math.abs(ts[0][1])).toBeLessThan(1e-6)
    })

    it('should return full space for no constraints', () => {
      const ts = tangentSpace([], [0, 0, 0])
      expect(ts.length).toBe(3)
    })
  })

  // --- Intersection Multiplicity ---
  describe('Intersection Multiplicity', () => {
    it('should compute simple intersection multiplicity', () => {
      // f(x) = x^2 - 1, g(x) = x - 1, at x=1
      // gcd = x - 1, mult at x=1 is 1
      expect(intersectionMultiplicity([-1, 0, 1], [-1, 1], 1)).toBe(1)
    })

    it('should compute intersection multiplicity at x=-1', () => {
      // f(x) = x^2 - 1, g(x) = x + 1, at x=-1
      // gcd = x + 1, mult at x=-1 is 1
      expect(intersectionMultiplicity([-1, 0, 1], [1, 1], -1)).toBe(1)
    })

    it('should give multiplicity 0 when no intersection', () => {
      // f(x) = x^2 - 1, g(x) = x - 2, at x=2
      // gcd = 1 (coprime), mult at x=2 is 0
      expect(intersectionMultiplicity([-1, 0, 1], [-2, 1], 2)).toBe(0)
    })

    it('should compute higher intersection multiplicity', () => {
      // f(x) = (x-1)^2 = x^2 - 2x + 1, g(x) = (x-1) = x - 1
      // gcd = x-1, multiplicity at x=1 is 1
      expect(intersectionMultiplicity([1, -2, 1], [-1, 1], 1)).toBe(1)
    })
  })

  // --- Elliptic Curve Arithmetic ---
  describe('Elliptic Curve Arithmetic', () => {
    const p = 97n
    const a = 2n
    const b = 3n

    // Point (3, 6) on y^2 = x^3 + 2x + 3 mod 97
    // 36 mod 97 = 36, 27 + 6 + 3 = 36 mod 97
    const P: EllipticCurvePoint = { x: 3n, y: 6n }
    const Q: EllipticCurvePoint = { x: 4n, y: 47n }

    it('should add point with identity (null)', () => {
      const result = ellipticCurveAdd(P, null, a, b, p)
      expect(result).not.toBeNull()
      expect(result!.x).toBe(P.x)
      expect(result!.y).toBe(P.y)
    })

    it('should add identity with point', () => {
      const result = ellipticCurveAdd(null, P, a, b, p)
      expect(result).not.toBeNull()
      expect(result!.x).toBe(P.x)
      expect(result!.y).toBe(P.y)
    })

    it('should add identity with identity', () => {
      expect(ellipticCurveAdd(null, null, a, b, p)).toBeNull()
    })

    it('should compute P + (-P) = O', () => {
      const negP: EllipticCurvePoint = { x: 3n, y: (-6n + p) % p }
      const result = ellipticCurveAdd(P, negP, a, b, p)
      expect(result).toBeNull()
    })

    it('should double a point', () => {
      const P2 = ellipticCurveAdd(P, P, a, b, p)
      expect(P2).not.toBeNull()
      // Result should also be on the curve
      if (P2) {
        const lhs = (P2.y * P2.y) % p
        const rhs = (P2.x * P2.x * P2.x + a * P2.x + b) % p
        expect(lhs).toBe(rhs)
      }
    })

    it('should add two distinct points', () => {
      const sum = ellipticCurveAdd(P, Q, a, b, p)
      expect(sum).not.toBeNull()
      // Result should be on the curve
      if (sum) {
        const lhs = (sum.y * sum.y) % p
        const rhs = (sum.x * sum.x * sum.x + a * sum.x + b) % p
        expect(lhs).toBe(rhs)
      }
    })

    it('should be commutative', () => {
      const PQ = ellipticCurveAdd(P, Q, a, b, p)
      const QP = ellipticCurveAdd(Q, P, a, b, p)
      expect(PQ).not.toBeNull()
      expect(QP).not.toBeNull()
      expect(PQ!.x).toBe(QP!.x)
      expect(PQ!.y).toBe(QP!.y)
    })

    it('should perform scalar multiplication', () => {
      const P3 = ellipticCurveScalarMult(3, P, a, b, p)
      expect(P3).not.toBeNull()
      // Manually compute
      const P2 = ellipticCurveAdd(P, P, a, b, p)
      const P3manual = P2 ? ellipticCurveAdd(P2, P, a, b, p) : null
      expect(P3manual).not.toBeNull()
      expect(P3!.x).toBe(P3manual!.x)
      expect(P3!.y).toBe(P3manual!.y)
    })

    it('should return null for scalar multiplication by 0', () => {
      expect(ellipticCurveScalarMult(0, P, a, b, p)).toBeNull()
    })

    it('should return null for scalar multiplication of null', () => {
      expect(ellipticCurveScalarMult(5, null, a, b, p)).toBeNull()
    })

    it('should handle scalar multiplication by 1', () => {
      const P1 = ellipticCurveScalarMult(1, P, a, b, p)
      expect(P1).not.toBeNull()
      expect(P1!.x).toBe(P.x)
      expect(P1!.y).toBe(P.y)
    })

    it('should verify associativity P + (Q + Q) = (P + Q) + Q', () => {
      // Using verified point Q = (4, 47) on the curve
      const left = ellipticCurveAdd(P, ellipticCurveAdd(Q, Q, a, b, p), a, b, p)
      const right = ellipticCurveAdd(ellipticCurveAdd(P, Q, a, b, p), Q, a, b, p)
      expect(left).not.toBeNull()
      expect(right).not.toBeNull()
      expect(left!.x).toBe(right!.x)
      expect(left!.y).toBe(right!.y)
    })
  })

  // --- Theorem Tests ---
  it('should pass all algebraic geometry theorem tests', () => {
    const results = runAlgebraicGeometryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
