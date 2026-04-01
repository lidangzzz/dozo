/**
 * Tests for Complex Dynamics / Fractals
 */

import { describe, it, expect } from 'vitest'
import {
  createComplexDynamicsEnv,
  mandelbrotIteration,
  juliaIteration,
  isInMandelbrotSet,
  isInJuliaSet,
  mandelbrotBounded,
  juliaFilledCenter,
  newtonFractal,
  lyapunovExponent,
  bifurcationDiagram,
  hausdorffDimension,
  sierpinskiTriangle,
  kochSnowflake,
  runComplexDynamicsTheorems
} from '../src/Analysis/ComplexDynamics'

describe('Complex Dynamics', () => {
  it('should create environment with JuliaSet, MandelbrotSet, FatouComponent', () => {
    const env = createComplexDynamicsEnv()
    expect(env.has('JuliaSet')).toBe(true)
    expect(env.has('MandelbrotSet')).toBe(true)
    expect(env.has('FatouComponent')).toBe(true)
  })

  describe('Mandelbrot set', () => {
    it('should return maxIter for c = 0 (trivially in the set)', () => {
      expect(mandelbrotIteration(0, 0, 100)).toBe(100)
    })

    it('should return maxIter for c = -1 (period-2 cycle)', () => {
      expect(mandelbrotIteration(-1, 0, 100)).toBe(100)
    })

    it('should return maxIter for c = -0.5 (main cardioid)', () => {
      expect(mandelbrotIteration(-0.5, 0, 50)).toBe(50)
    })

    it('should escape for c = 2.01', () => {
      const iter = mandelbrotIteration(2.01, 0, 100)
      expect(iter).toBeLessThan(100)
    })

    it('should escape for c = 0 + 2i', () => {
      const iter = mandelbrotIteration(0, 2.01, 100)
      expect(iter).toBeLessThan(100)
    })

    it('should correctly identify points in the Mandelbrot set', () => {
      expect(isInMandelbrotSet(0, 0, 100)).toBe(true)
      expect(isInMandelbrotSet(-1, 0, 100)).toBe(true)
      expect(isInMandelbrotSet(-0.5, 0, 100)).toBe(true)
    })

    it('should correctly identify points outside the Mandelbrot set', () => {
      expect(isInMandelbrotSet(2.01, 0, 100)).toBe(false)
      expect(isInMandelbrotSet(0, 2.01, 100)).toBe(false)
      expect(isInMandelbrotSet(1, 1, 100)).toBe(false)
    })

    it('should verify the Mandelbrot set is bounded', () => {
      expect(mandelbrotBounded(200)).toBe(true)
    })
  })

  describe('Julia set', () => {
    it('should return maxIter for z in the filled Julia set when c = 0', () => {
      // For c = 0, z -> z^2, so |z| < 1 stays bounded
      expect(juliaIteration(0.5, 0.5, 0, 0, 100)).toBe(100)
    })

    it('should escape for |z| > 1 when c = 0', () => {
      const iter = juliaIteration(2, 0, 0, 0, 100)
      expect(iter).toBeLessThan(100)
    })

    it('should correctly identify Julia set membership for c = 0', () => {
      expect(isInJuliaSet(0.5, 0, 0, 0, 100)).toBe(true)
      expect(isInJuliaSet(2, 0, 0, 0, 100)).toBe(false)
    })

    it('should return correct iteration count for known Julia escape', () => {
      // c = -1, z = 0: orbits 0 -> -1 -> 0 -> -1 ... (period 2, bounded)
      expect(juliaIteration(0, 0, -1, 0, 100)).toBe(100)
    })

    it('should escape for z = 2, c = 0.3', () => {
      const iter = juliaIteration(2, 0, 0.3, 0, 100)
      expect(iter).toBeLessThan(100)
    })
  })

  describe('Julia filled center', () => {
    it('should return center (0,0) for connected Julia set when c = 0', () => {
      const center = juliaFilledCenter(0, 0, 100)
      expect(center).not.toBeNull()
      expect(center!.re).toBe(0)
      expect(center!.im).toBe(0)
    })

    it('should return center for c = -0.5 (connected)', () => {
      const center = juliaFilledCenter(-0.5, 0, 100)
      expect(center).not.toBeNull()
    })

    it('should return null for disconnected Julia set when c = 10', () => {
      expect(juliaFilledCenter(10, 0, 100)).toBeNull()
    })

    it('should return null for c = 5+5i (disconnected)', () => {
      expect(juliaFilledCenter(5, 5, 100)).toBeNull()
    })
  })

  describe('Newton fractal', () => {
    it('should converge to root 1 for quadratic (x-1)(x+1) starting at x=2', () => {
      const result = newtonFractal([1, -1], 2, 100, 1e-10)
      expect(result.converged).toBe(true)
      expect(Math.abs(result.root - 1)).toBeLessThan(1e-6)
    })

    it('should converge to root -1 for quadratic (x-1)(x+1) starting at x=-2', () => {
      const result = newtonFractal([1, -1], -2, 100, 1e-10)
      expect(result.converged).toBe(true)
      expect(Math.abs(result.root + 1)).toBeLessThan(1e-6)
    })

    it('should converge for cubic roots of unity starting near root', () => {
      const result = newtonFractal([1, -0.5], 0.8, 100, 1e-10)
      expect(result.converged).toBe(true)
      // Should converge to root 1
      expect(Math.abs(result.root - 1)).toBeLessThan(1e-6)
    })

    it('should report not converged if derivative is near zero', () => {
      // Use roots that create a very flat derivative region
      const result = newtonFractal([0, 0], 0.001, 10, 1e-10)
      expect(result.converged).toBe(false)
    })

    it('should converge quickly for linear case', () => {
      const result = newtonFractal([5], 10, 100, 1e-10)
      expect(result.converged).toBe(true)
      expect(Math.abs(result.root - 5)).toBeLessThan(1e-6)
    })
  })

  describe('Lyapunov exponent', () => {
    it('should be positive for chaotic logistic map (r=4)', () => {
      const le = lyapunovExponent(
        (x: number) => 4 * x * (1 - x),
        (x: number) => 4 - 8 * x,
        0.1,
        10000
      )
      expect(le).toBeGreaterThan(0)
    })

    it('should be negative for stable logistic map (r=2.5)', () => {
      const le = lyapunovExponent(
        (x: number) => 2.5 * x * (1 - x),
        (x: number) => 2.5 - 5 * x,
        0.3,
        10000
      )
      expect(le).toBeLessThan(0)
    })

    it('should be negative for stable fixed point (r=2)', () => {
      const le = lyapunovExponent(
        (x: number) => 2 * x * (1 - x),
        (x: number) => 2 - 4 * x,
        0.3,
        10000
      )
      expect(le).toBeLessThan(0)
    })

    it('should return -Infinity for zero derivative', () => {
      const le = lyapunovExponent(
        (x: number) => x,
        (_x: number) => 0,
        0.5,
        100
      )
      expect(le).toBe(-Infinity)
    })
  })

  describe('Bifurcation diagram', () => {
    it('should produce data points', () => {
      const data = bifurcationDiagram([2.5, 4.0], 20, 50)
      expect(data.length).toBeGreaterThan(0)
    })

    it('should have r values within the specified range', () => {
      const data = bifurcationDiagram([2.5, 4.0], 20, 50)
      data.forEach(d => {
        expect(d.r).toBeGreaterThanOrEqual(2.5 - 0.01)
        expect(d.r).toBeLessThanOrEqual(4.0 + 0.01)
      })
    })

    it('should have x values in [0, 1] for r < 4', () => {
      const data = bifurcationDiagram([2.5, 3.5], 10, 50)
      data.forEach(d => {
        expect(d.x).toBeGreaterThanOrEqual(-0.01)
        expect(d.x).toBeLessThanOrEqual(1.01)
      })
    })
  })

  describe('Hausdorff dimension', () => {
    it('should return a positive dimension for non-empty data', () => {
      const dim = hausdorffDimension([1, 2, 3, 4, 5, 6, 7, 8], 0.5)
      expect(dim).toBeGreaterThan(0)
    })

    it('should return 0 for empty data', () => {
      expect(hausdorffDimension([], 0.5)).toBe(0)
    })

    it('should compute correct log ratio', () => {
      // 100 elements, scale 0.1 => log(100)/log(10) = 2
      const dim = hausdorffDimension(new Array(100).fill(1), 0.1)
      expect(Math.abs(dim - 2)).toBeLessThan(1e-10)
    })
  })

  describe('Sierpinski triangle', () => {
    it('should return the requested number of points', () => {
      const points = sierpinskiTriangle(100)
      expect(points.length).toBe(100)
    })

    it('should produce points within the bounding triangle', () => {
      const points = sierpinskiTriangle(200)
      const h = Math.sqrt(3) / 2
      points.forEach(p => {
        expect(p.x).toBeGreaterThanOrEqual(-0.01)
        expect(p.x).toBeLessThanOrEqual(1.01)
        expect(p.y).toBeGreaterThanOrEqual(-0.01)
        expect(p.y).toBeLessThanOrEqual(h + 0.01)
      })
    })

    it('should produce deterministic output', () => {
      const p1 = sierpinskiTriangle(50)
      const p2 = sierpinskiTriangle(50)
      expect(p1).toEqual(p2)
    })
  })

  describe('Koch snowflake', () => {
    it('should produce a closed curve', () => {
      const points = kochSnowflake(0)
      // Initial triangle: 4 points (closed)
      expect(points.length).toBe(4)
      const first = points[0]
      const last = points[points.length - 1]
      expect(Math.abs(first.x - last.x)).toBeLessThan(1e-10)
      expect(Math.abs(first.y - last.y)).toBeLessThan(1e-10)
    })

    it('should increase point count with iterations', () => {
      const k0 = kochSnowflake(0)
      const k1 = kochSnowflake(1)
      const k2 = kochSnowflake(2)
      expect(k1.length).toBeGreaterThan(k0.length)
      expect(k2.length).toBeGreaterThan(k1.length)
    })

    it('should stay within a reasonable bounding box', () => {
      const points = kochSnowflake(3)
      points.forEach(p => {
        expect(p.x).toBeGreaterThanOrEqual(-0.5)
        expect(p.x).toBeLessThanOrEqual(1.5)
        expect(p.y).toBeGreaterThanOrEqual(-0.5)
        expect(p.y).toBeLessThanOrEqual(1.5)
      })
    })

    it('should remain a closed curve after iterations', () => {
      const points = kochSnowflake(3)
      const first = points[0]
      const last = points[points.length - 1]
      expect(Math.abs(first.x - last.x)).toBeLessThan(1e-6)
      expect(Math.abs(first.y - last.y)).toBeLessThan(1e-6)
    })
  })

  describe('Theorems', () => {
    it('should pass all complex dynamics theorem tests', () => {
      const results = runComplexDynamicsTheorems()
      expect(results.length).toBeGreaterThanOrEqual(12)
      results.forEach(r => {
        expect(r.result).toBe(true)
      })
    })
  })
})
