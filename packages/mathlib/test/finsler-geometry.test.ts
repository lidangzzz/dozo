/**
 * Tests for Finsler Geometry: Finsler metrics, Minkowski norms, geodesics,
 * Cartan torsion, comparison with Riemannian geometry.
 */

import { describe, it, expect } from 'vitest'
import {
  createFinslerGeometryEnv,
  euclideanNorm,
  pNorm,
  randersNorm,
  riemannianAsFinsler,
  fundamentalTensor,
  sprayCoefficients,
  finslerGeodesic,
  cartanTorsion,
  meanCartanTorsion,
  runFinslerGeometryTheorems,
} from '../src/Geometry/FinslerGeometry'

describe('Finsler Geometry', () => {
  it('should create environment', () => {
    const env = createFinslerGeometryEnv()
    expect(env.has('FinslerManifold')).toBe(true)
    expect(env.has('MinkowskiNorm')).toBe(true)
    expect(env.has('FinslerGeodesic')).toBe(true)
  })

  // --- Minkowski Norms ---
  describe('Minkowski Norms', () => {
    it('should compute Euclidean norm correctly', () => {
      const euclid = euclideanNorm(3)
      expect(euclid.compute([3, 4, 0])).toBeCloseTo(5, 10)
      expect(euclid.compute([0, 0, 0])).toBe(0)
      expect(euclid.compute([1, 0, 0])).toBeCloseTo(1, 10)
    })

    it('should compute squared Euclidean norm', () => {
      const euclid = euclideanNorm(3)
      expect(euclid.computeSquared([3, 4, 0])).toBeCloseTo(25, 10)
    })

    it('should report Euclidean norm as Minkowski', () => {
      const euclid = euclideanNorm(3)
      expect(euclid.isMinkowski()).toBe(true)
    })

    it('should compute p-norm correctly', () => {
      const p2 = pNorm(3, 2)
      expect(p2.compute([3, 4, 0])).toBeCloseTo(5, 10)
    })

    it('should satisfy p-norm homogeneity', () => {
      const p2 = pNorm(3, 2)
      const v = [1, 2, 3]
      const norm1 = p2.compute(v)
      const norm2 = p2.compute(v.map(x => 2 * x))
      expect(norm2).toBeCloseTo(2 * norm1, 10)
    })

    it('should throw for p-norm with p <= 1', () => {
      expect(() => pNorm(2, 1)).toThrow()
      expect(() => pNorm(2, 0.5)).toThrow()
    })

    it('should report p-norm as Minkowski for p > 1', () => {
      expect(pNorm(2, 2).isMinkowski()).toBe(true)
      expect(pNorm(2, 3).isMinkowski()).toBe(true)
    })

    it('should report Randers norm correctly', () => {
      const g = [[1, 0], [0, 1]]
      const b = [0.1, 0.2]
      const randers = randersNorm(2, g, b)
      expect(randers.isMinkowski()).toBe(true)
      // Compute a value
      const val = randers.compute([1, 0])
      expect(val).toBeGreaterThan(0)
    })

    it('should detect invalid Randers norm when b is too large', () => {
      const g = [[1, 0], [0, 1]]
      const b = [1.5, 0]  // ||b|| > 1
      const randers = randersNorm(2, g, b)
      expect(randers.isMinkowski()).toBe(false)
    })

    it('should give positive norm for non-zero vectors', () => {
      const euclid = euclideanNorm(2)
      expect(euclid.compute([1, 0])).toBeGreaterThan(0)
      expect(euclid.compute([0, 1])).toBeGreaterThan(0)
    })

    it('should give zero norm for zero vector', () => {
      const euclid = euclideanNorm(2)
      expect(euclid.compute([0, 0])).toBe(0)
    })
  })

  // --- Riemannian as Finsler ---
  describe('Riemannian as Finsler', () => {
    it('should compute Euclidean norm from identity metric', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      expect(finsler.norm([0, 0], [3, 4])).toBeCloseTo(5, 10)
    })

    it('should compute metric tensor as identity', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      const tensor = finsler.metricTensor([0, 0], [1, 0])
      expect(tensor[0][0]).toBeCloseTo(1, 10)
      expect(tensor[0][1]).toBeCloseTo(0, 10)
      expect(tensor[1][0]).toBeCloseTo(0, 10)
      expect(tensor[1][1]).toBeCloseTo(1, 10)
    })
  })

  // --- Fundamental Tensor ---
  describe('Fundamental Tensor', () => {
    it('should compute fundamental tensor for Riemannian metric', () => {
      const g = (_x: number[]) => [[2, 0], [0, 3]]
      const finsler = riemannianAsFinsler(2, g)
      const gMat = fundamentalTensor(finsler, [0, 0], [1, 0], 1e-5)
      // For Riemannian metrics, fundamental tensor depends on velocity
      // The squared norm at y = [1,0] is 2, and the fundamental tensor is d^2(F^2)/dy^i dy^j
      // For R^2 metric with g = [[2,0],[0,3]], F^2 = 2*v0^2 + 3*v1^2
      // (1/2) * d^2(F^2)/dv0^2 = 2, (1/2) * d^2(F^2)/dv1^2 = 3
      expect(gMat[0][0]).toBeCloseTo(2, 0)
      expect(gMat[1][1]).toBeCloseTo(3, 0)
    })

    it('should produce symmetric tensor', () => {
      const g = (_x: number[]) => [[1, 0.5], [0.5, 2]]
      const finsler = riemannianAsFinsler(2, g)
      const gMat = fundamentalTensor(finsler, [0, 0], [1, 1], 1e-5)
      expect(gMat[0][1]).toBeCloseTo(gMat[1][0], 4)
    })
  })

  // --- Spray Coefficients ---
  describe('Spray Coefficients', () => {
    it('should compute zero spray for flat space', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      const G = sprayCoefficients(finsler, [0, 0], [1, 0], 1e-5)
      // Flat space: spray coefficients should be ~0
      G.forEach(gi => expect(Math.abs(gi)).toBeLessThan(0.5))
    })
  })

  // --- Finsler Geodesics ---
  describe('Finsler Geodesics', () => {
    it('should integrate geodesic in flat space', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      const geo = finslerGeodesic(finsler, [0, 0], [1, 0], 1, 10)
      expect(geo.length).toBe(11)
      // x should grow approximately linearly
      const finalX = geo[geo.length - 1].x[0]
      expect(finalX).toBeCloseTo(1, 0)
    })

    it('should keep perpendicular velocity constant in flat space', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      const geo = finslerGeodesic(finsler, [0, 0], [1, 0], 1, 10)
      const finalY = geo[geo.length - 1].x[1]
      expect(Math.abs(finalY)).toBeLessThan(0.5)
    })
  })

  // --- Cartan Torsion ---
  describe('Cartan Torsion', () => {
    it('should be approximately zero for Riemannian metric', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      const C = cartanTorsion(finsler, [0, 0], [1, 1], 1e-5)
      const maxC = Math.max(...C.flat().flat().map(Math.abs))
      expect(maxC).toBeLessThan(0.1)
    })
  })

  // --- Mean Cartan Torsion ---
  describe('Mean Cartan Torsion', () => {
    it('should be small for Riemannian metric', () => {
      const g = (_x: number[]) => [[1, 0], [0, 1]]
      const finsler = riemannianAsFinsler(2, g)
      const I = meanCartanTorsion(finsler, [0, 0], [1, 0], 1e-5)
      const maxI = Math.max(...I.map(Math.abs))
      expect(maxI).toBeLessThan(0.1)
    })
  })

  // --- Theorem Tests ---
  it('should pass all Finsler geometry theorem tests', () => {
    const results = runFinslerGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
