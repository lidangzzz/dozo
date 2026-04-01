/**
 * Tests for Diophantine Equations (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDiophantineEnv,
  extendedGCD,
  linearDiophantine,
  continuedFractionSqrt,
  pellEquation,
  pellSolutions,
  isQuadraticResidue,
  sumOfTwoSquares,
  sumOfThreeSquares,
  sumOfFourSquares,
  fermatLastTheorem,
  catalanConjecture,
  pythagoreanTriples,
  isPrimitive,
  cornacchiaAlgorithm,
  legendreEquation,
} from '../src/NumberTheory/Diophantine'

describe('Diophantine Equations', () => {
  it('environment', () => {
    const env = createDiophantineEnv()
    expect(env.has('Diophantine')).toBe(true)
    expect(env.has('PellEquation')).toBe(true)
    expect(env.has('QuadraticForm')).toBe(true)
  })

  it('extendedGCD', () => {
    const r = extendedGCD(12, 18)
    expect(r.gcd).toBe(6)
    expect(12 * r.x + 18 * r.y).toBe(6)
    const r2 = extendedGCD(35, 15)
    expect(r2.gcd).toBe(5)
    expect(35 * r2.x + 15 * r2.y).toBe(5)
  })

  it('linearDiophantine', () => {
    const r = linearDiophantine(12, 18, 30)
    expect(r.solutions).toBe(true)
    expect(12 * r.x + 18 * r.y).toBe(30)
    expect(linearDiophantine(12, 18, 7).solutions).toBe(false)
  })

  it('continuedFractionSqrt', () => {
    const { a0, period } = continuedFractionSqrt(2)
    expect(a0).toBe(1)
    expect(period).toEqual([2])
    expect(continuedFractionSqrt(4).period).toEqual([])
  })

  it('pellEquation', () => {
    const r = pellEquation(2)
    expect(r.x).toBe(3)
    expect(r.y).toBe(2)
    expect(r.x * r.x - 2 * r.y * r.y).toBe(1)
    const r3 = pellEquation(3)
    expect(r3.x * r3.x - 3 * r3.y * r3.y).toBe(1)
  })

  it('pellSolutions', () => {
    const sols = pellSolutions(2, 3)
    expect(sols.length).toBe(3)
    for (const s of sols) expect(s.x * s.x - 2 * s.y * s.y).toBe(1)
  })

  it('isQuadraticResidue', () => {
    expect(isQuadraticResidue(1, 7)).toBe(true)
    expect(isQuadraticResidue(2, 7)).toBe(true)
    expect(isQuadraticResidue(3, 7)).toBe(false)
  })

  it('sumOfTwoSquares', () => {
    const r = sumOfTwoSquares(5)
    expect(r).not.toBeNull()
    expect(r!.x * r!.x + r!.y * r!.y).toBe(5)
    expect(sumOfTwoSquares(3)).toBeNull()
    expect(sumOfTwoSquares(7)).toBeNull()
  })

  it('sumOfThreeSquares', () => {
    expect(sumOfThreeSquares(7)).toBe(false)
    expect(sumOfThreeSquares(15)).toBe(false)
    expect(sumOfThreeSquares(6)).toBe(true)
    expect(sumOfThreeSquares(1)).toBe(true)
  })

  it('sumOfFourSquares', () => {
    for (let n = 0; n <= 30; n++) {
      const r = sumOfFourSquares(n)
      expect(r.a * r.a + r.b * r.b + r.c * r.c + r.d * r.d).toBe(n)
    }
  })

  it('fermatLastTheorem', () => {
    expect(fermatLastTheorem(3, 30).hasSolution).toBe(false)
    expect(fermatLastTheorem(4, 30).hasSolution).toBe(false)
  })

  it('catalanConjecture', () => {
    const r = catalanConjecture(200)
    expect(r.consecutivePairs.length).toBe(1)
    expect(r.consecutivePairs[0].a).toBe(8)
    expect(r.consecutivePairs[0].b).toBe(9)
  })

  it('pythagoreanTriples', () => {
    const triples = pythagoreanTriples(20)
    expect(triples.some(t => t.a === 3 && t.b === 4 && t.c === 5)).toBe(true)
    for (const t of triples) {
      expect(t.a * t.a + t.b * t.b).toBe(t.c * t.c)
      expect(isPrimitive(t.a, t.b, t.c)).toBe(true)
    }
  })

  it('cornacchiaAlgorithm', () => {
    const r = cornacchiaAlgorithm(1, 5)
    expect(r).not.toBeNull()
    expect(r!.x * r!.x + r!.y * r!.y).toBe(5)
  })

  it('legendreEquation', () => {
    const r = legendreEquation(1, 1, 1, 3)
    expect(r.solvable).toBe(true)
    if (r.solvable) expect(r.x * r.x + r.y * r.y + r.z * r.z).toBe(3)
  })
})
