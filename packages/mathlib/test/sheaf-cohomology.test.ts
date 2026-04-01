/**
 * Tests for Sheaf Cohomology (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createSheafCohomologyEnv,
  constantPresheaf,
  verifySheafCondition,
  sheafify,
  stalk,
  germ,
  cechCohomology,
  cechDifferential,
  isCocycle,
  sheafCohomologyDimension,
  deRhamCohomologyDimension,
  longExactSequence,
  runSheafCohomologyTheorems
} from '../src/Topology/SheafCohomology'

describe('Sheaf Cohomology', () => {
  describe('Presheaves and Sheaves', () => {
    it('should create a constant presheaf', () => {
      const F = constantPresheaf(42, 5)
      const sections = F.sections.get(0)
      expect(sections).toEqual([42])
    })

    it('should have identity restriction for constant presheaf', () => {
      const F = constantPresheaf('hello', 3)
      const s = 'hello'
      const restricted = F.restriction(0, 1, s)
      expect(restricted).toBe(s)
    })

    it('should verify sheaf condition for constant presheaf', () => {
      const F = constantPresheaf(1, 3)
      expect(verifySheafCondition(F, (a, b) => a === b)).toBe(true)
    })

    it('should sheafify a presheaf', () => {
      const F = constantPresheaf(10, 3)
      const Fplus = sheafify(F)
      expect(Fplus.sections.get(0)).toEqual([10])
    })
  })

  describe('Stalks and Germs', () => {
    it('should compute stalk at a point', () => {
      const F = constantPresheaf('x', 5)
      const stalkX = stalk(F, 2)
      expect(stalkX).toEqual(['x'])
    })

    it('should compute germ of a section', () => {
      const F = constantPresheaf(10, 3)
      const g = germ(F, 1, 10)
      expect(g).toBe(10)
    })

    it('should have germ equal to section for constant sheaf', () => {
      const F = constantPresheaf('abc', 4)
      const s = 'abc'
      const g = germ(F, 3, s)
      expect(g).toBe(s)
    })
  })

  describe('Čech Cohomology', () => {
    it('should compute H^0 for constant sheaf', () => {
      const H0 = cechCohomology(3, 0)
      expect(H0.dimension).toBe(1)
    })

    it('should have H^0 cocycles', () => {
      const H0 = cechCohomology(3, 0)
      expect(H0.cocycles.length).toBe(1)
    })

    it('should have vanishing H^1 for good cover', () => {
      const H1 = cechCohomology(3, 1)
      expect(H1.dimension).toBe(0)
    })

    it('should have vanishing H^2 for good cover', () => {
      const H2 = cechCohomology(3, 2)
      expect(H2.dimension).toBe(0)
    })

    it('should compute Čech differential', () => {
      const cochains = [[1], [2], [3]]
      const result = cechDifferential(cochains, 3, 0)
      expect(result.length).toBe(3) // C(3,2) = 3
    })

    it('should check cocycle condition', () => {
      expect(isCocycle([1, 1, 1], 3, 0)).toBe(true)
    })
  })

  describe('Sheaf Cohomology Dimensions', () => {
    it('should compute contractible cohomology', () => {
      expect(sheafCohomologyDimension('contractible', 2, 0)).toBe(1)
      expect(sheafCohomologyDimension('contractible', 2, 1)).toBe(0)
      expect(sheafCohomologyDimension('contractible', 2, 2)).toBe(0)
    })

    it('should compute S^2 cohomology', () => {
      expect(sheafCohomologyDimension('sphere', 2, 0)).toBe(1)
      expect(sheafCohomologyDimension('sphere', 2, 1)).toBe(0)
      expect(sheafCohomologyDimension('sphere', 2, 2)).toBe(1)
    })

    it('should compute S^1 cohomology', () => {
      expect(sheafCohomologyDimension('sphere', 1, 0)).toBe(1)
      expect(sheafCohomologyDimension('sphere', 1, 1)).toBe(1)
    })

    it('should compute T^2 cohomology', () => {
      // T^2 has H^0 = Z, H^1 = Z², H^2 = Z
      expect(sheafCohomologyDimension('torus', 2, 0)).toBe(1)
      expect(sheafCohomologyDimension('torus', 2, 1)).toBe(2)
      expect(sheafCohomologyDimension('torus', 2, 2)).toBe(1)
    })

    it('should compute T^3 cohomology', () => {
      // T^3 has H^0 = Z, H^1 = Z³, H^2 = Z³, H^3 = Z
      expect(sheafCohomologyDimension('torus', 3, 0)).toBe(1)
      expect(sheafCohomologyDimension('torus', 3, 1)).toBe(3)
      expect(sheafCohomologyDimension('torus', 3, 2)).toBe(3)
      expect(sheafCohomologyDimension('torus', 3, 3)).toBe(1)
    })
  })

  describe('de Rham Cohomology', () => {
    it('should agree with sheaf cohomology for sphere', () => {
      expect(deRhamCohomologyDimension('sphere', 2, 0)).toBe(
        sheafCohomologyDimension('sphere', 2, 0)
      )
      expect(deRhamCohomologyDimension('sphere', 2, 1)).toBe(
        sheafCohomologyDimension('sphere', 2, 1)
      )
      expect(deRhamCohomologyDimension('sphere', 2, 2)).toBe(
        sheafCohomologyDimension('sphere', 2, 2)
      )
    })

    it('should agree with sheaf cohomology for torus', () => {
      for (let p = 0; p <= 2; p++) {
        expect(deRhamCohomologyDimension('torus', 2, p)).toBe(
          sheafCohomologyDimension('torus', 2, p)
        )
      }
    })
  })

  describe('Exact Sequences', () => {
    it('should create long exact sequence', () => {
      const seq = {
        A: constantPresheaf(0, 3),
        B: constantPresheaf(1, 3),
        C: constantPresheaf(1, 3),
        injective: () => 0,
        surjective: (b: number) => b
      }
      const les = longExactSequence(seq, 2)
      expect(les.length).toBeGreaterThan(0)
    })

    it('should have correct structure for LES', () => {
      const seq = {
        A: constantPresheaf(0, 3),
        B: constantPresheaf(1, 3),
        C: constantPresheaf(1, 3),
        injective: () => 0,
        surjective: (b: number) => b
      }
      const les = longExactSequence(seq, 1)
      // Should have maps in each degree
      expect(les.some(l => l.map.includes('H^0'))).toBe(true)
      expect(les.some(l => l.map.includes('H^1'))).toBe(true)
    })
  })

  describe('Environment', () => {
    it('should have all axioms', () => {
      const env = createSheafCohomologyEnv()
      expect(env.has('Sheaf')).toBe(true)
      expect(env.has('Presheaf')).toBe(true)
      expect(env.has('Cohomology')).toBe(true)
      expect(env.has('CechComplex')).toBe(true)
    })
  })

  describe('Theorems', () => {
    it('should pass all theorem tests', () => {
      const results = runSheafCohomologyTheorems()
      expect(results.length).toBeGreaterThan(0)
      for (const r of results) {
        expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
      }
    })
  })
})
