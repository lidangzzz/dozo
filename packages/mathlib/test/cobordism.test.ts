/**
 * Tests for Cobordism (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createCobordismEnv,
  disk,
  interval,
  annulus,
  cylinderCobordism,
  eulerCharacteristic,
  eulerCharFromGenus,
  genusFromEulerChar,
  signature,
  verifyGaussBonnet,
  firstPontryaginClass,
  verifyHirzebruchSignature,
  runCobordismTheorems
} from '../src/Topology/Cobordism'

describe('Cobordism', () => {
  it('should create environment', () => {
    const env = createCobordismEnv()
    expect(env.has('Cobordism')).toBe(true)
    expect(env.has('ManifoldWithBoundary')).toBe(true)
    expect(env.has('ThomSpace')).toBe(true)
  })

  describe('Manifolds with Boundary', () => {
    it('should create disk', () => {
      const d = disk(1)
      expect(d.dimension).toBe(2)
      expect(d.boundary.length).toBeGreaterThan(10)
    })

    it('should create interval', () => {
      const I = interval(0, 1)
      expect(I.dimension).toBe(1)
      expect(I.boundary.length).toBe(2)
    })

    it('should create annulus', () => {
      const A = annulus(1, 2, 10)
      expect(A.dimension).toBe(2)
      expect(A.boundary.length).toBe(20)
    })
  })

  describe('Euler Characteristic', () => {
    it('should compute Euler characteristic', () => {
      // Tetrahedron: V=4, E=6, F=4
      expect(eulerCharacteristic(4, 6, 4)).toBe(2)
    })

    it('should compute from genus', () => {
      expect(eulerCharFromGenus(0)).toBe(2) // Sphere
      expect(eulerCharFromGenus(1)).toBe(0) // Torus
      expect(eulerCharFromGenus(2)).toBe(-2) // Double torus
    })

    it('should compute genus from Euler characteristic', () => {
      expect(genusFromEulerChar(2)).toBe(0)
      expect(genusFromEulerChar(0)).toBe(1)
    })
  })

  describe('Signature', () => {
    it('should compute signature of positive definite form', () => {
      const form = [[1, 0], [0, 1]]
      expect(signature(form)).toBe(2)
    })

    it('should compute signature of negative definite form', () => {
      const form = [[-1, 0], [0, -1]]
      expect(signature(form)).toBe(-2)
    })
  })

  describe('Gauss-Bonnet', () => {
    it('should verify for sphere', () => {
      expect(verifyGaussBonnet(0, 2)).toBe(true)
    })

    it('should verify for torus', () => {
      expect(verifyGaussBonnet(1, 0)).toBe(true)
    })
  })

  describe('Pontryagin Classes', () => {
    it('should compute first Pontryagin class', () => {
      const p1 = firstPontryaginClass(3)
      expect(Math.abs(p1 - 1)).toBeLessThan(1e-10)
    })

    it('should verify Hirzebruch signature theorem', () => {
      const sig = 3
      const p1 = firstPontryaginClass(sig)
      expect(verifyHirzebruchSignature(sig, p1)).toBe(true)
    })
  })

  it('should pass all cobordism theorem tests', () => {
    const results = runCobordismTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    })
  })
})
