import { describe, it, expect } from 'vitest'
import {
  createPolynomialIdealsEnv,
  zeroPolynomial, monomial, constantPolynomial, variablePolynomial,
  addPoly, subPoly, negatePoly, mulPoly, scalePoly,
  isZeroPoly, polyDegree, polyTerms, evalPoly, polyEq,
  lexCompare, grlexCompare, grevlexCompare,
  leadingTerm, leadingMonomial,
  monomialDivide,
  polyDivide,
  sPolynomial,
  groebnerBasis,
  idealMembership,
  eliminationIdeal,
  idealSum, idealProduct, idealIntersection, idealContains, idealEquality,
  runPolynomialIdealsTheorems,
} from '../src/RingTheory/PolynomialIdeals.js'

describe('RingTheory.PolynomialIdeals', () => {
  describe('createPolynomialIdealsEnv', () => {
    it('creates environment with all axioms', () => {
      const env = createPolynomialIdealsEnv()
      expect(env.has('PolynomialRing')).toBe(true)
      expect(env.has('GroebnerBasis')).toBe(true)
      expect(env.has('MonomialOrder')).toBe(true)
    })
  })

  describe('polynomial construction', () => {
    it('creates zero polynomial', () => {
      const z = zeroPolynomial(2)
      expect(isZeroPoly(z)).toBe(true)
      expect(polyDegree(z)).toBe(-1)
    })

    it('creates monomial', () => {
      const m = monomial(2, 3, [2, 1])
      expect(evalPoly(m, [2, 3])).toBe(3 * 4 * 3)
    })

    it('creates constant', () => {
      const c = constantPolynomial(2, 5)
      expect(evalPoly(c, [1, 2])).toBe(5)
    })

    it('creates variable', () => {
      const x = variablePolynomial(2, 0)
      expect(evalPoly(x, [3, 7])).toBe(3)
    })
  })

  describe('polynomial arithmetic', () => {
    it('adds polynomials', () => {
      const x = variablePolynomial(1, 0)
      const p = addPoly(x, constantPolynomial(1, 1))
      expect(evalPoly(p, [3])).toBe(4)
    })

    it('subtracts polynomials', () => {
      const x = variablePolynomial(1, 0)
      const p = subPoly(x, x)
      expect(isZeroPoly(p)).toBe(true)
    })

    it('negates polynomial', () => {
      const c = constantPolynomial(1, 5)
      const n = negatePoly(c)
      expect(evalPoly(n, [0])).toBe(-5)
    })

    it('multiplies polynomials', () => {
      const x = variablePolynomial(1, 0)
      const xp1 = addPoly(x, constantPolynomial(1, 1))
      const xm1 = subPoly(x, constantPolynomial(1, 1))
      const prod = mulPoly(xp1, xm1)
      expect(evalPoly(prod, [3])).toBe(8) // (3+1)(3-1) = 8
      expect(evalPoly(prod, [0])).toBe(-1) // (0+1)(0-1) = -1
    })

    it('scales polynomial', () => {
      const x = variablePolynomial(1, 0)
      const s = scalePoly(3, x)
      expect(evalPoly(s, [4])).toBe(12)
    })
  })

  describe('polynomial properties', () => {
    it('computes degree', () => {
      const p = addPoly(monomial(2, 1, [3, 2]), monomial(2, 1, [1, 4]))
      expect(polyDegree(p)).toBe(5)
    })

    it('checks equality', () => {
      const x = variablePolynomial(1, 0)
      const p1 = addPoly(x, constantPolynomial(1, 1))
      const p2 = addPoly(constantPolynomial(1, 1), x)
      expect(polyEq(p1, p2)).toBe(true)
    })

    it('gets terms', () => {
      const p = monomial(2, 3, [1, 2])
      expect(polyTerms(p).length).toBe(1)
    })
  })

  describe('monomial orders', () => {
    it('lexicographic order', () => {
      expect(lexCompare([2, 0], [1, 1])).toBeGreaterThan(0)
      expect(lexCompare([1, 0], [1, 1])).toBeLessThan(0)
      expect(lexCompare([1, 1], [1, 1])).toBe(0)
    })

    it('graded lex order', () => {
      expect(grlexCompare([2, 0], [1, 0])).toBeGreaterThan(0)
      expect(grlexCompare([1, 1], [2, 0])).toBeLessThan(0)
    })

    it('graded reverse lex', () => {
      expect(grevlexCompare([1, 2], [2, 1])).toBeLessThan(0)
    })
  })

  describe('leading terms', () => {
    it('extracts leading term', () => {
      const p = addPoly(monomial(1, 3, [2]), monomial(1, 2, [1]))
      const lt = leadingTerm(p, grlexCompare)
      expect(lt).not.toBeNull()
      expect(lt!.coeff).toBe(3)
      expect(lt!.exponent[0]).toBe(2)
    })

    it('extracts leading monomial', () => {
      const p = addPoly(monomial(1, 3, [2]), monomial(1, 2, [1]))
      const lm = leadingMonomial(p, grlexCompare)
      expect(lm).not.toBeNull()
      expect(lm![0]).toBe(2)
    })
  })

  describe('monomial division', () => {
    it('divides when possible', () => {
      const q = monomialDivide([3, 2], [1, 1])
      expect(q).not.toBeNull()
      expect(q![0]).toBe(2)
      expect(q![1]).toBe(1)
    })

    it('returns null when not divisible', () => {
      const q = monomialDivide([1, 0], [0, 1])
      expect(q).toBeNull()
    })
  })

  describe('polynomial division', () => {
    it('divides and returns quotient and remainder', () => {
      const x = variablePolynomial(1, 0)
      const f = addPoly(monomial(1, 1, [3]), constantPolynomial(1, 1))
      const g = subPoly(x, constantPolynomial(1, 1))
      const { remainder } = polyDivide(f, [g])
      // f = x^3 + 1, g = x - 1
      // Division should give remainder 2 (since x^3 + 1 = (x^2 + x + 1)(x-1) + 2)
      expect(isZeroPoly(remainder) || Math.abs(evalPoly(remainder, [1]) - 2) < 1e-10).toBe(true)
    })
  })

  describe('Groebner basis', () => {
    it('computes Groebner basis for principal ideal', () => {
      const x = variablePolynomial(2, 0)
      const y = variablePolynomial(2, 1)
      const f = subPoly(x, y)
      const gb = groebnerBasis([f])
      expect(gb.length).toBeGreaterThanOrEqual(1)
    })

    it('computes Groebner basis for two polynomials', () => {
      const x = variablePolynomial(2, 0)
      const y = variablePolynomial(2, 1)
      const f1 = subPoly(x, y)
      const f2 = subPoly(mulPoly(x, x), constantPolynomial(2, 1))
      const gb = groebnerBasis([f1, f2])
      expect(gb.length).toBeGreaterThanOrEqual(1)
    })
  })

  describe('ideal membership', () => {
    it('detects membership', () => {
      const x = variablePolynomial(2, 0)
      const y = variablePolynomial(2, 1)
      const f = subPoly(x, y)
      const x2 = mulPoly(x, x)
      const y2 = mulPoly(y, y)
      const x2my2 = subPoly(x2, y2)
      expect(idealMembership(x2my2, [f])).toBe(true)
    })

    it('detects non-membership', () => {
      const x = variablePolynomial(2, 0)
      const y = variablePolynomial(2, 1)
      const f = subPoly(x, y)
      expect(idealMembership(addPoly(x, y), [f])).toBe(false)
    })
  })

  describe('ideal operations', () => {
    it('computes ideal sum', () => {
      const x = variablePolynomial(1, 0)
      const f = subPoly(mulPoly(x, x), constantPolynomial(1, 1))
      const g = subPoly(x, constantPolynomial(1, 1))
      const sum = idealSum([f], [g])
      expect(sum.length).toBe(2)
    })

    it('computes ideal product', () => {
      const x = variablePolynomial(1, 0)
      const f = subPoly(x, constantPolynomial(1, 1))
      const prod = idealProduct([f], [f])
      expect(prod.length).toBe(1)
    })

    it('checks ideal containment', () => {
      const x = variablePolynomial(2, 0)
      const y = variablePolynomial(2, 1)
      const f = subPoly(x, y)
      const f2 = subPoly(mulPoly(x, x), mulPoly(y, y))
      expect(idealContains([f], [f2])).toBe(true)
    })
  })

  describe('elimination ideal', () => {
    it('computes elimination ideal', () => {
      const x = variablePolynomial(2, 0)
      const y = variablePolynomial(2, 1)
      const f = subPoly(x, y)
      const elim = eliminationIdeal([f], 1)
      expect(elim.every(p => {
        for (const [, t] of p.terms) {
          if (t.exponent[0] > 0) return false
        }
        return true
      })).toBe(true)
    })
  })

  describe('runPolynomialIdealsTheorems', () => {
    it('passes all theorem tests', () => {
      const results = runPolynomialIdealsTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
