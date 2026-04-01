import { describe, it, expect } from 'vitest'
import {
  createInvariantTheoryEnv,
  elementarySymmetricPolynomials,
  elementarySymmetricK,
  fundamentalTheoremSymmetric,
  powerSum,
  newtonsIdentities,
  newtonsFromPowerSums,
  discriminant,
  resultant,
  molienSeries,
  reynoldsOperator,
  isInvariant,
  polyEval,
  polyAdd,
  polyMul,
  polySub,
  polyScale,
  polyDegree,
  polyEq,
  polyDerivative,
  runInvariantTheoryTheorems,
} from '../src/Algebra/InvariantTheory'

describe('Invariant Theory', () => {
  it('creates environment', () => {
    const env = createInvariantTheoryEnv()
    expect(env.has('InvariantRing')).toBe(true)
    expect(env.has('SymmetricPolynomial')).toBe(true)
    expect(env.has('ReynoldsOperator')).toBe(true)
  })

  it('elementary symmetric polynomials for {1,2,3}', () => {
    const e = elementarySymmetricPolynomials([1, 2, 3])
    expect(e[0]).toBe(1)
    expect(e[1]).toBe(6)
    expect(e[2]).toBe(11)
    expect(e[3]).toBe(6)
  })

  it('elementary symmetric e_k', () => {
    expect(elementarySymmetricK([1, 2, 3], 2)).toBe(11)
  })

  it('power sums for {1,2,3}', () => {
    expect(powerSum([1, 2, 3], 1)).toBe(6)
    expect(powerSum([1, 2, 3], 2)).toBe(14)
    expect(powerSum([1, 2, 3], 3)).toBe(36)
  })

  it('fundamental theorem of symmetric polynomials', () => {
    expect(fundamentalTheoremSymmetric([2, 3, 5])).toBe(true)
    expect(fundamentalTheoremSymmetric([1, -1, 2])).toBe(true)
  })

  it('Newton identities', () => {
    expect(newtonsIdentities([1, 2, 3])).toBe(true)
    expect(newtonsIdentities([2, 4, 6])).toBe(true)
  })

  it('Newton from power sums roundtrip', () => {
    const values = [1, 2, 3]
    const n = values.length
    const ps: number[] = []
    for (let k = 1; k <= n; k++) ps.push(powerSum(values, k))
    const eComputed = newtonsFromPowerSums(ps, n)
    const eExpected = elementarySymmetricPolynomials(values)
    for (let i = 0; i <= n; i++) {
      expect(Math.abs(eComputed[i] - eExpected[i]) < 1e-8).toBe(true)
    }
  })

  it('discriminant of x^2 - 1', () => {
    expect(Math.abs(discriminant([-1, 0, 1]) - 4) < 1e-8).toBe(true)
  })

  it('discriminant of (x-1)^2 is zero', () => {
    expect(Math.abs(discriminant([1, -2, 1])) < 1e-8).toBe(true)
  })

  it('resultant of x-1 and x-2', () => {
    expect(Math.abs(resultant([-1, 1], [-2, 1]) - (-1)) < 1e-8).toBe(true)
  })

  it('resultant of x^2-1 and x-1 is zero (common root)', () => {
    expect(Math.abs(resultant([-1, 0, 1], [-1, 1])) < 1e-8).toBe(true)
  })

  it('polynomial operations', () => {
    const a = [1, 2, 3] // 1 + 2x + 3x^2
    const b = [4, 5]    // 4 + 5x
    expect(polyEq(polyAdd(a, b), [5, 7, 3])).toBe(true)
    expect(polyEq(polySub(a, b), [-3, -3, 3])).toBe(true)
    expect(polyEq(polyMul(a, b), [4, 13, 22, 15])).toBe(true)
    expect(polyDegree(a)).toBe(2)
  })

  it('polynomial evaluation', () => {
    expect(Math.abs(polyEval([1, 2, 3], 2) - 17) < 1e-10).toBe(true)
  })

  it('polynomial derivative', () => {
    expect(polyEq(polyDerivative([1, 2, 3]), [2, 6])).toBe(true)
  })

  it('polynomial scale', () => {
    expect(polyEq(polyScale(2, [1, 3]), [2, 6])).toBe(true)
  })

  it('Molien series for C2', () => {
    const c2 = [
      [[1, 0], [0, 1]],
      [[-1, 0], [0, 1]],
    ]
    const m0 = molienSeries(c2, 0)
    const m2 = molienSeries(c2, 2)
    expect(Math.abs(m0 - 1) < 1e-8).toBe(true)
    expect(Math.abs(m2 - 2) < 1e-8).toBe(true)
  })

  it('Reynolds operator: x^2 + y^2 is C2-invariant', () => {
    const c2Actions = [
      (v: number[]) => [v[0], v[1]],
      (v: number[]) => [-v[0], v[1]],
    ]
    const f = (v: number[]) => v[0] * v[0] + v[1] * v[1]
    expect(isInvariant(c2Actions, f, [[1, 0], [0, 1], [1, 1], [2, 3]])).toBe(true)
  })

  it('Reynolds operator: x is NOT C2-invariant', () => {
    const c2Actions = [
      (v: number[]) => [v[0], v[1]],
      (v: number[]) => [-v[0], v[1]],
    ]
    const f = (v: number[]) => v[0]
    expect(isInvariant(c2Actions, f, [[1, 0]])).toBe(false)
  })

  it('should pass all theorem tests', () => {
    const results = runInvariantTheoryTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
