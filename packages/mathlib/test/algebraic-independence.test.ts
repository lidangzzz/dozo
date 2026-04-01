import { describe, it, expect } from 'vitest'
import {
  createAlgebraicIndependenceEnv,
  algebraicExtension, transcendentalExtension,
  FieldExtension,
  zeroIPoly, iVar, iConst, iAdd, iSub, iMul, iScale, isZeroIPoly, iDegree, iEval,
  isAlgebraicallyIndependent,
  matrixRank,
  transcendenceDegree, transcendenceDegreeNumerical,
  separatingTranscendenceBasis, isSeparatingBasis,
  isAlgebraicElement, isTranscendentalElement,
  extensionDegree, isAlgebraicExtension, isPurelyTranscendental,
  algebraicGenerators, transcendentalGenerators,
  composeExtensions, isSubextension, towerLaw,
  runAlgebraicIndependenceTheorems,
} from '../src/RingTheory/AlgebraicIndependence.js'

describe('RingTheory.AlgebraicIndependence', () => {
  describe('createAlgebraicIndependenceEnv', () => {
    it('creates environment', () => {
      const env = createAlgebraicIndependenceEnv()
      expect(env.has('FieldExtension')).toBe(true)
      expect(env.has('TranscendenceBasis')).toBe(true)
    })
  })

  describe('field extensions', () => {
    it('creates algebraic extension', () => {
      const ext = algebraicExtension('Q', 0, [
        { label: 'sqrt2', minPolyDegree: 2 }
      ])
      expect(ext.degree).toBe(2)
      expect(ext.generators[0].isAlgebraic).toBe(true)
    })

    it('creates transcendental extension', () => {
      const ext = transcendentalExtension('Q', 0, ['x', 'y'])
      expect(ext.generators.length).toBe(2)
      expect(ext.generators[0].isAlgebraic).toBe(false)
    })

    it('creates mixed extension', () => {
      const ext = transcendentalExtension('Q', 0, ['x'], [
        { label: 'a', minPolyDegree: 3 }
      ])
      expect(ext.degree).toBe(3)
      expect(transcendenceDegree(ext)).toBe(1)
    })
  })

  describe('transcendence degree', () => {
    it('computes for purely transcendental', () => {
      const ext = transcendentalExtension('Q', 0, ['x', 'y', 'z'])
      expect(transcendenceDegree(ext)).toBe(3)
    })

    it('is zero for algebraic extensions', () => {
      const ext = algebraicExtension('Q', 0, [
        { label: 'a', minPolyDegree: 2 },
        { label: 'b', minPolyDegree: 3 },
      ])
      expect(transcendenceDegree(ext)).toBe(0)
    })
  })

  describe('separating transcendence basis', () => {
    it('finds basis', () => {
      const ext = transcendentalExtension('Q', 0, ['x', 'y'])
      const basis = separatingTranscendenceBasis(ext)
      expect(basis).toEqual(['x', 'y'])
    })

    it('is separating in char 0', () => {
      const ext = transcendentalExtension('Q', 0, ['x', 'y'], [
        { label: 'a', minPolyDegree: 2 }
      ])
      const basis = separatingTranscendenceBasis(ext)
      expect(isSeparatingBasis(ext, basis)).toBe(true)
    })

    it('is not separating in char p with bad min poly', () => {
      const ext: FieldExtension = {
        baseChar: 2, baseName: 'F_2', degree: 4,
        generators: [
          { label: 'x', minPolyDegree: 0, isAlgebraic: false },
          { label: 'a', minPolyDegree: 4, isAlgebraic: true }
        ]
      }
      expect(isSeparatingBasis(ext, ['x'])).toBe(false)
    })
  })

  describe('algebraic independence', () => {
    it('detects independence', () => {
      expect(isAlgebraicallyIndependent([[1, 0], [0, 1]])).toBe(true)
    })

    it('detects dependence', () => {
      expect(isAlgebraicallyIndependent([[1, 0], [2, 0]])).toBe(false)
    })
  })

  describe('matrix rank', () => {
    it('computes rank of identity', () => {
      expect(matrixRank([[1, 0, 0], [0, 1, 0], [0, 0, 1]])).toBe(3)
    })

    it('computes rank of singular matrix', () => {
      expect(matrixRank([[1, 2], [2, 4]])).toBe(1)
    })
  })

  describe('extension properties', () => {
    it('checks algebraic element', () => {
      const ext = algebraicExtension('Q', 0, [{ label: 'a', minPolyDegree: 2 }])
      expect(isAlgebraicElement(ext, 'a')).toBe(true)
      expect(isTranscendentalElement(ext, 'a')).toBe(false)
    })

    it('checks algebraic extension', () => {
      const ext = algebraicExtension('Q', 0, [{ label: 'a', minPolyDegree: 2 }])
      expect(isAlgebraicExtension(ext)).toBe(true)
    })

    it('checks purely transcendental', () => {
      const ext = transcendentalExtension('Q', 0, ['x', 'y'])
      expect(isPurelyTranscendental(ext)).toBe(true)
    })
  })

  describe('extension operations', () => {
    it('composes extensions', () => {
      const ext1 = algebraicExtension('Q', 0, [{ label: 'a', minPolyDegree: 2 }])
      const ext2 = algebraicExtension('Q', 0, [{ label: 'b', minPolyDegree: 3 }])
      const comp = composeExtensions(ext1, ext2)
      expect(comp.degree).toBe(6)
    })

    it('checks subextension', () => {
      const sub = algebraicExtension('Q', 0, [{ label: 'a', minPolyDegree: 2 }])
      const sup = algebraicExtension('Q', 0, [
        { label: 'a', minPolyDegree: 2 },
        { label: 'b', minPolyDegree: 3 }
      ])
      expect(isSubextension(sub, sup)).toBe(true)
      expect(isSubextension(sup, sub)).toBe(false)
    })

    it('verifies tower law', () => {
      const F = algebraicExtension('Q', 0, [{ label: 'sqrt2', minPolyDegree: 2 }])
      const L = algebraicExtension('Q', 0, [
        { label: 'sqrt2', minPolyDegree: 2 },
        { label: 'sqrt3', minPolyDegree: 2 }
      ])
      expect(towerLaw(F, L)).toBe(true)
    })
  })

  describe('IPolynomial', () => {
    it('zero poly is zero', () => {
      expect(isZeroIPoly(zeroIPoly(3))).toBe(true)
    })

    it('arithmetic works', () => {
      const x = iVar(2, 0)
      const y = iVar(2, 1)
      const p = iAdd(x, y)
      const q = iSub(p, y)
      expect(iEval(q, [3, 5])).toBe(3)
    })

    it('multiplication works', () => {
      const x = iVar(2, 0)
      const y = iVar(2, 1)
      const xy = iMul(x, y)
      expect(iEval(xy, [3, 4])).toBe(12)
    })

    it('scaling works', () => {
      const x = iVar(1, 0)
      const p = iScale(3, x)
      expect(iEval(p, [5])).toBe(15)
    })
  })

  describe('runAlgebraicIndependenceTheorems', () => {
    it('passes all theorems', () => {
      const results = runAlgebraicIndependenceTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem ${r.name} failed`).toBe(true)
      }
    })
  })
})
