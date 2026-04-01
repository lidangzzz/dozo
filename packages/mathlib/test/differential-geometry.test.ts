/**
 * Tests for Differential Geometry (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createDifferentialGeometryEnv,
  metricTensor,
  isMetric,
  innerProduct,
  normFromMetric,
  christoffelSymbols,
  riemannTensor,
  sectionalCurvature,
  ricciTensor,
  scalarCurvature,
  geodesicEquation,
  solveGeodesic,
  parallelTransport,
  flatMetric,
  sphereMetric,
  poincareDiskMetric,
  computeSphereCurvature,
  computeHyperbolicCurvature,
  verifyFirstBianchi,
  verifySecondBianchi,
  runDifferentialGeometryTheorems,
} from '../src/Geometry/DifferentialGeometry'

describe('Differential Geometry', () => {
  it('should create environment', () => {
    const env = createDifferentialGeometryEnv()
    expect(env.has('RiemannianMetric')).toBe(true)
    expect(env.has('Connection')).toBe(true)
    expect(env.has('CurvatureTensor')).toBe(true)
  })

  // --- Metric Tensor ---
  describe('Metric Tensor', () => {
    it('should compute metric tensor and inverse', () => {
      const g = [[2, 1], [1, 3]]
      const { g: metric, inv } = metricTensor(g)
      expect(metric).toEqual(g)
      // g * g^{-1} = I
      expect(inv[0][0] * g[0][0] + inv[0][1] * g[1][0]).toBeCloseTo(1, 10)
      expect(inv[0][0] * g[0][1] + inv[0][1] * g[1][1]).toBeCloseTo(0, 10)
      expect(inv[1][0] * g[0][0] + inv[1][1] * g[1][0]).toBeCloseTo(0, 10)
      expect(inv[1][0] * g[0][1] + inv[1][1] * g[1][1]).toBeCloseTo(1, 10)
    })

    it('should validate flat metric', () => {
      expect(isMetric(flatMetric(2))).toBe(true)
      expect(isMetric(flatMetric(3))).toBe(true)
    })

    it('should validate sphere metric', () => {
      expect(isMetric(sphereMetric(Math.PI / 4))).toBe(true)
      expect(isMetric(sphereMetric(Math.PI / 2))).toBe(true)
    })

    it('should validate Poincare disk metric', () => {
      expect(isMetric(poincareDiskMetric([0, 0]))).toBe(true)
      expect(isMetric(poincareDiskMetric([0.1, 0.2]))).toBe(true)
    })

    it('should reject non-symmetric matrices', () => {
      expect(isMetric([[1, 2], [3, 4]])).toBe(false)
    })

    it('should reject non-positive-definite matrices', () => {
      expect(isMetric([[1, 0], [0, -1]])).toBe(false)
    })

    it('should compute inner product', () => {
      const g = flatMetric(2)
      expect(innerProduct(g, [1, 0], [0, 1])).toBeCloseTo(0, 10)
      expect(innerProduct(g, [1, 0], [1, 0])).toBeCloseTo(1, 10)
      expect(innerProduct(g, [3, 4], [1, 2])).toBeCloseTo(11, 10)
    })

    it('should compute norm from metric', () => {
      const g = flatMetric(2)
      expect(normFromMetric(g, [3, 4])).toBeCloseTo(5, 10)
      expect(normFromMetric(g, [1, 0])).toBeCloseTo(1, 10)
      expect(normFromMetric(g, [0, 0])).toBeCloseTo(0, 10)
    })

    it('should compute norm with non-trivial metric', () => {
      const g = [[2, 0], [0, 3]]
      // g([1,1],[1,1]) = 2*1 + 3*1 = 5
      expect(normFromMetric(g, [1, 1])).toBeCloseTo(Math.sqrt(5), 10)
    })
  })

  // --- Christoffel Symbols ---
  describe('Christoffel Symbols', () => {
    it('should give zero Christoffel symbols for flat metric', () => {
      const g = (_point: number[]): number[][] => flatMetric(2)
      const christoffel = christoffelSymbols(g, [0, 0])
      for (let i = 0; i < 2; i++) {
        for (let j = 0; j < 2; j++) {
          for (let k = 0; k < 2; k++) {
            expect(Math.abs(christoffel[i][j][k])).toBeLessThan(1e-4)
          }
        }
      }
    })

    it('should compute nonzero Christoffel symbols for sphere', () => {
      const g = (p: number[]): number[][] => sphereMetric(p[0])
      const christoffel = christoffelSymbols(g, [Math.PI / 2, 0])
      // Gamma^1_{22} = -sin(theta)cos(theta) should be near 0 at equator
      expect(Math.abs(christoffel[0][1][1] + Math.sin(Math.PI / 2) * Math.cos(Math.PI / 2))).toBeLessThan(0.01)
      // Gamma^2_{12} = cos(theta)/sin(theta) = cot(theta) -> ~0 at pi/2
      expect(Math.abs(christoffel[1][0][1] - Math.cos(Math.PI / 2) / Math.sin(Math.PI / 2))).toBeLessThan(0.01)
    })

    it('should compute Christoffel symbols for Poincare disk', () => {
      const g = (p: number[]): number[][] => poincareDiskMetric(p)
      const christoffel = christoffelSymbols(g, [0, 0])
      // At origin, Gamma should be 0 by symmetry
      for (let i = 0; i < 2; i++) {
        for (let j = 0; j < 2; j++) {
          for (let k = 0; k < 2; k++) {
            expect(Math.abs(christoffel[i][j][k])).toBeLessThan(0.01)
          }
        }
      }
    })
  })

  // --- Riemann Curvature Tensor ---
  describe('Riemann Curvature Tensor', () => {
    it('should give zero curvature for flat space', () => {
      const zeroCh = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () => Array(2).fill(0))
      )
      const zeroDCh = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      )
      const R = riemannTensor(zeroCh, zeroDCh)
      for (let i = 0; i < 2; i++) {
        for (let j = 0; j < 2; j++) {
          for (let k = 0; k < 2; k++) {
            for (let l = 0; l < 2; l++) {
              expect(Math.abs(R[i][j][k][l])).toBeLessThan(1e-10)
            }
          }
        }
      }
    })

    it('should compute Ricci tensor', () => {
      const zeroR = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      )
      const ricci = ricciTensor(zeroR)
      for (let i = 0; i < 2; i++) {
        for (let j = 0; j < 2; j++) {
          expect(ricci[i][j]).toBeCloseTo(0, 10)
        }
      }
    })

    it('should compute scalar curvature', () => {
      const zeroRicci = Array.from({ length: 2 }, () => Array(2).fill(0))
      const gInv = [[1, 0], [0, 1]]
      expect(scalarCurvature(zeroRicci, gInv)).toBeCloseTo(0, 10)
    })

    it('should give zero sectional curvature for flat space', () => {
      const zeroR = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      )
      const g = flatMetric(2)
      expect(sectionalCurvature(zeroR, g, [1, 0], [0, 1])).toBeCloseTo(0, 10)
    })
  })

  // --- Curvature of Specific Spaces ---
  describe('Curvature of Specific Spaces', () => {
    it('should compute sphere curvature as 1', () => {
      const K = computeSphereCurvature()
      expect(K).toBeCloseTo(1, 1)
    })

    it('should compute hyperbolic curvature as -1', () => {
      const K = computeHyperbolicCurvature()
      expect(K).toBeCloseTo(-1, 1)
    })

    it('should generate correct flat metric', () => {
      const g = flatMetric(3)
      expect(g.length).toBe(3)
      expect(g[0][0]).toBe(1)
      expect(g[0][1]).toBe(0)
      expect(g[1][1]).toBe(1)
    })

    it('should generate correct sphere metric', () => {
      const theta = Math.PI / 4
      const g = sphereMetric(theta)
      expect(g[0][0]).toBe(1)
      expect(g[0][1]).toBe(0)
      expect(g[1][1]).toBeCloseTo(0.5, 10) // sin^2(pi/4) = 0.5
    })

    it('should generate correct Poincare disk metric', () => {
      const g = poincareDiskMetric([0, 0])
      expect(g[0][0]).toBe(4) // 4 / (1-0)^2 = 4
      expect(g[0][1]).toBe(0)
      expect(g[1][0]).toBe(0)
      expect(g[1][1]).toBe(4)
    })
  })

  // --- Geodesics ---
  describe('Geodesics', () => {
    it('should give straight line in flat space', () => {
      const christoffelAt = (_point: number[]): number[][][] =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      const traj = solveGeodesic(christoffelAt, [0, 0], [1, 0], 1, 100)
      const final = traj[traj.length - 1]
      expect(final[0]).toBeCloseTo(1, 4)
      expect(final[1]).toBeCloseTo(0, 4)
    })

    it('should give straight line at 45 degrees in flat space', () => {
      const christoffelAt = (_point: number[]): number[][][] =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      const traj = solveGeodesic(christoffelAt, [0, 0], [1, 1], 1, 100)
      const final = traj[traj.length - 1]
      expect(final[0]).toBeCloseTo(1, 4)
      expect(final[1]).toBeCloseTo(1, 4)
    })

    it('should compute geodesic equation correctly', () => {
      const zeroChristoffel = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () => Array(2).fill(0))
      )
      const accel = geodesicEquation([0, 0], [1, 1], zeroChristoffel)
      expect(accel[0]).toBeCloseTo(0, 10)
      expect(accel[1]).toBeCloseTo(0, 10)
    })

    it('should compute geodesic on sphere near equator', () => {
      const sphereG = (p: number[]): number[][] => sphereMetric(p[0])
      const christoffelAt = (point: number[]): number[][][] =>
        christoffelSymbols(sphereG, point)
      // Start at equator, move in phi direction
      const traj = solveGeodesic(christoffelAt, [Math.PI / 2, 0], [0, 1], 0.5, 200)
      // Should stay near equator (theta ~ pi/2)
      const mid = traj[Math.floor(traj.length / 2)]
      expect(Math.abs(mid[0] - Math.PI / 2)).toBeLessThan(0.05)
    })
  })

  // --- Parallel Transport ---
  describe('Parallel Transport', () => {
    it('should preserve vector in flat space', () => {
      const christoffelAt = (_point: number[]): number[][][] =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      const curve = Array.from({ length: 11 }, (_, i) => [i * 0.1, 0])
      const transported = parallelTransport(christoffelAt, curve, [0, 1])
      expect(transported[0]).toBeCloseTo(0, 4)
      expect(transported[1]).toBeCloseTo(1, 4)
    })

    it('should preserve vector along axis-aligned curve', () => {
      const christoffelAt = (_point: number[]): number[][][] =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      const curve = Array.from({ length: 11 }, (_, i) => [0, i * 0.1])
      const transported = parallelTransport(christoffelAt, curve, [1, 0])
      expect(transported[0]).toBeCloseTo(1, 4)
      expect(transported[1]).toBeCloseTo(0, 4)
    })
  })

  // --- Bianchi Identities ---
  describe('Bianchi Identities', () => {
    it('should satisfy first Bianchi for flat space', () => {
      const zeroR = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      )
      expect(verifyFirstBianchi(zeroR)).toBe(true)
    })

    it('should satisfy first Bianchi for sphere', () => {
      const sphereG = (p: number[]): number[][] => sphereMetric(p[0])
      const christoffel = christoffelSymbols(sphereG, [Math.PI / 2, 0.5])
      const h = 1e-5
      const dCh: number[][][][] = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      )
      for (let m = 0; m < 2; m++) {
        const pPlus = [Math.PI / 2 + (m === 0 ? h : 0), 0.5 + (m === 1 ? h : 0)]
        const pMinus = [Math.PI / 2 - (m === 0 ? h : 0), 0.5 - (m === 1 ? h : 0)]
        const gammaPlus = christoffelSymbols(sphereG, pPlus)
        const gammaMinus = christoffelSymbols(sphereG, pMinus)
        for (let i = 0; i < 2; i++) {
          for (let j = 0; j < 2; j++) {
            for (let k = 0; k < 2; k++) {
              dCh[i][j][k][m] = (gammaPlus[i][j][k] - gammaMinus[i][j][k]) / (2 * h)
            }
          }
        }
      }
      const R = riemannTensor(christoffel, dCh)
      expect(verifyFirstBianchi(R)).toBe(true)
    })

    it('should satisfy second Bianchi for flat space', () => {
      const zeroR = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () => Array(2).fill(0))
        )
      )
      const zeroDR = Array.from({ length: 2 }, () =>
        Array.from({ length: 2 }, () =>
          Array.from({ length: 2 }, () =>
            Array.from({ length: 2 }, () => Array(2).fill(0))
          )
        )
      )
      expect(verifySecondBianchi(zeroR, zeroDR)).toBe(true)
    })
  })

  // --- Theorem Tests ---
  it('should pass all differential geometry theorem tests', () => {
    const results = runDifferentialGeometryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
