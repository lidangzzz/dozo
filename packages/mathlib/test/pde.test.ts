/**
 * Tests for PDE (Partial Differential Equations) (inspired by mathlib4)
 */

import { describe, it, expect } from 'vitest'
import {
  createPDEEnv,
  heatEquation1D,
  waveEquation1D,
  laplaceEquation2D,
  poissonEquation2D,
  diffusionEquation2D,
  advectionEquation1D,
  burgersEquation1D,
  biharmonicEquation1D,
  classifyPDE,
  isWellPosed,
  stabilityAnalysis,
  runPDETheorems,
} from '../src/Analysis/PDE'

describe('PDE', () => {
  it('should create environment with all axioms', () => {
    const env = createPDEEnv()
    expect(env.has('PDE')).toBe(true)
    expect(env.has('Elliptic')).toBe(true)
    expect(env.has('Parabolic')).toBe(true)
  })

  // --- Classification ---

  describe('classifyPDE', () => {
    it('should classify heat equation as parabolic', () => {
      // u_t = k * u_xx => A=1, B=0, C=0, disc=0
      expect(classifyPDE(1, 0, 0)).toBe('parabolic')
    })

    it('should classify wave equation as hyperbolic', () => {
      // u_tt = c^2 * u_xx => A=1, B=0, C=-c^2, disc=4c^2>0
      expect(classifyPDE(1, 0, -1)).toBe('hyperbolic')
    })

    it('should classify Laplace equation as elliptic', () => {
      // u_xx + u_yy = 0 => A=1, B=0, C=1, disc=-4<0
      expect(classifyPDE(1, 0, 1)).toBe('elliptic')
    })

    it('should classify mixed derivative equations', () => {
      // A=1, B=3, C=1 => disc = 9-4 = 5 > 0 => hyperbolic
      expect(classifyPDE(1, 3, 1)).toBe('hyperbolic')
    })
  })

  // --- Heat Equation ---

  describe('heatEquation1D', () => {
    it('should satisfy boundary conditions', () => {
      const sol = heatEquation1D(
        0.01, [0, 1], [0, 0.5],
        20, 100,
        x => Math.sin(Math.PI * x),
        0, 0
      )
      for (const slice of sol.u) {
        expect(Math.abs(slice[0])).toBeLessThan(1e-10)
        expect(Math.abs(slice[slice.length - 1])).toBeLessThan(1e-10)
      }
    })

    it('should diffuse (reduce maximum over time)', () => {
      const sol = heatEquation1D(
        0.01, [0, 1], [0, 2],
        20, 400,
        x => x < 0.5 ? 1 : 0,
        0, 0
      )
      const maxIC = Math.max(...sol.u[0])
      const maxFinal = Math.max(...sol.u[sol.u.length - 1])
      expect(maxFinal).toBeLessThan(maxIC)
    })

    it('should preserve non-negativity for non-negative IC', () => {
      const sol = heatEquation1D(
        0.01, [0, 1], [0, 0.5],
        20, 100,
        x => Math.sin(Math.PI * x),
        0, 0
      )
      for (const slice of sol.u) {
        for (let j = 0; j < slice.length; j++) {
          expect(slice[j]).toBeGreaterThan(-1e-10)
        }
      }
    })

    it('should return correct grid sizes', () => {
      const sol = heatEquation1D(
        0.01, [0, 1], [0, 1],
        10, 5,
        x => Math.sin(Math.PI * x),
        0, 0
      )
      expect(sol.x.length).toBe(11)  // nx + 1
      expect(sol.t.length).toBe(6)   // nt + 1
      expect(sol.u.length).toBe(6)   // nt + 1
    })
  })

  // --- Wave Equation ---

  describe('waveEquation1D', () => {
    it('should satisfy boundary conditions', () => {
      const sol = waveEquation1D(
        1, [0, 1], [0, 1],
        30, 100,
        x => Math.sin(Math.PI * x),
        () => 0,
        0, 0
      )
      for (const slice of sol.u) {
        expect(Math.abs(slice[0])).toBeLessThan(1e-8)
        expect(Math.abs(slice[slice.length - 1])).toBeLessThan(1e-8)
      }
    })

    it('should approximately preserve energy', () => {
      const c = 1
      const sol = waveEquation1D(
        c, [0, 1], [0, 2],
        50, 200,
        x => Math.sin(Math.PI * x),
        () => 0,
        0, 0
      )
      const dx = 1 / 50
      const computeEnergy = (idx: number) => {
        let E = 0
        const slice = sol.u[idx]
        for (let j = 1; j < slice.length - 1; j++) {
          const ux = (slice[j + 1] - slice[j - 1]) / (2 * dx)
          E += c * c * ux * ux * dx
        }
        return E
      }
      const E0 = computeEnergy(0)
      const Emid = computeEnergy(Math.floor(sol.u.length / 2))
      expect(E0).toBeGreaterThan(0)
      expect(Math.abs(Emid - E0) / E0).toBeLessThan(0.5)
    })

    it('should return correct grid sizes', () => {
      const sol = waveEquation1D(
        1, [0, 1], [0, 1],
        10, 5,
        x => Math.sin(Math.PI * x),
        () => 0,
        0, 0
      )
      expect(sol.x.length).toBe(11)
      expect(sol.u.length).toBe(6)
    })
  })

  // --- Laplace Equation ---

  describe('laplaceEquation2D', () => {
    it('should satisfy boundary conditions', () => {
      const bc = (x: number, y: number) => {
        if (Math.abs(y - 1) < 1e-10) return Math.sin(Math.PI * x)
        return 0
      }
      const sol = laplaceEquation2D(
        [0, 1], [0, 1],
        10, 10,
        bc,
        2000, 1e-8
      )
      // Check boundary values
      for (let i = 0; i <= 10; i++) {
        for (let j = 0; j <= 10; j++) {
          if (i === 0 || i === 10 || j === 0 || j === 10) {
            expect(sol.u[i][j]).toBeCloseTo(bc(sol.x[i], sol.y[j]), 5)
          }
        }
      }
    })

    it('should produce small residual', () => {
      const sol = laplaceEquation2D(
        [0, 1], [0, 1],
        15, 15,
        () => 0,
        3000, 1e-8
      )
      const { x, y, u } = sol
      const nx = 15
      const ny = 15
      const dx = (x[nx] - x[0]) / nx
      const dy = (y[ny] - y[0]) / ny
      let maxResidual = 0
      for (let i = 1; i < nx; i++) {
        for (let j = 1; j < ny; j++) {
          const d2udx2 = (u[i + 1][j] - 2 * u[i][j] + u[i - 1][j]) / (dx * dx)
          const d2udy2 = (u[i][j + 1] - 2 * u[i][j] + u[i][j - 1]) / (dy * dy)
          maxResidual = Math.max(maxResidual, Math.abs(d2udx2 + d2udy2))
        }
      }
      expect(maxResidual).toBeLessThan(0.01)
    })

    it('should converge in finite iterations', () => {
      const sol = laplaceEquation2D(
        [0, 1], [0, 1],
        10, 10,
        () => 0,
        5000, 1e-8
      )
      expect(sol.iterations).toBeGreaterThan(0)
      expect(sol.iterations).toBeLessThanOrEqual(5000)
    })
  })

  // --- Poisson Equation ---

  describe('poissonEquation2D', () => {
    it('should satisfy boundary conditions', () => {
      const sol = poissonEquation2D(
        [0, 1], [0, 1],
        10, 10,
        () => 1,
        () => 0,
        2000, 1e-8
      )
      for (let i = 0; i <= 10; i++) {
        for (let j = 0; j <= 10; j++) {
          if (i === 0 || i === 10 || j === 0 || j === 10) {
            expect(sol.u[i][j]).toBeCloseTo(0, 5)
          }
        }
      }
    })

    it('should produce a solution for constant source', () => {
      const sol = poissonEquation2D(
        [0, 1], [0, 1],
        15, 15,
        () => -4,
        () => 0,
        3000, 1e-8
      )
      // Interior should be positive (for negative source with zero BC)
      let interiorPositive = true
      for (let i = 1; i < 15; i++) {
        for (let j = 1; j < 15; j++) {
          if (sol.u[i][j] < -1e-6) interiorPositive = false
        }
      }
      expect(interiorPositive).toBe(true)
    })
  })

  // --- 2D Diffusion ---

  describe('diffusionEquation2D', () => {
    it('should satisfy boundary conditions', () => {
      const bc = () => 0
      const sol = diffusionEquation2D(
        0.01,
        [0, 1], [0, 1], [0, 0.5],
        10, 10, 50,
        (x, y) => Math.sin(Math.PI * x) * Math.sin(Math.PI * y),
        bc
      )
      for (const slice of sol.u) {
        // Edges should be 0
        for (let i = 0; i <= 10; i++) {
          expect(Math.abs(slice[i][0])).toBeLessThan(1e-10)
          expect(Math.abs(slice[i][10])).toBeLessThan(1e-10)
        }
        for (let j = 0; j <= 10; j++) {
          expect(Math.abs(slice[0][j])).toBeLessThan(1e-10)
          expect(Math.abs(slice[10][j])).toBeLessThan(1e-10)
        }
      }
    })

    it('should diffuse over time', () => {
      const sol = diffusionEquation2D(
        0.01,
        [0, 1], [0, 1], [0, 1],
        10, 10, 100,
        () => 1,
        () => 0
      )
      const maxInitial = Math.max(...sol.u[0].flat())
      const maxFinal = Math.max(...sol.u[sol.u.length - 1].flat())
      expect(maxFinal).toBeLessThanOrEqual(maxInitial)
    })
  })

  // --- Advection Equation ---

  describe('advectionEquation1D', () => {
    it('should transport a pulse', () => {
      const sol = advectionEquation1D(
        1, [0, 2], [0, 0.5],
        100, 100,
        x => {
          // Gaussian pulse centered at 0.5
          return Math.exp(-100 * (x - 0.5) ** 2)
        },
        0
      )
      // The pulse should have moved to the right
      const ic = sol.u[0]
      const final = sol.u[sol.u.length - 1]
      // Find peak locations
      let icPeakIdx = 0
      let finalPeakIdx = 0
      let icMax = -Infinity
      let finalMax = -Infinity
      for (let j = 0; j < ic.length; j++) {
        if (ic[j] > icMax) { icMax = ic[j]; icPeakIdx = j }
        if (final[j] > finalMax) { finalMax = final[j]; finalPeakIdx = j }
      }
      expect(finalPeakIdx).toBeGreaterThan(icPeakIdx)
    })

    it('should satisfy boundary condition at left', () => {
      const sol = advectionEquation1D(
        1, [0, 1], [0, 0.01],
        20, 10,
        x => x,
        5
      )
      // First time step boundary should be 5
      expect(sol.u[0][0]).toBe(0) // initial condition at x=0
      // After at least one step, left boundary should be 5
      expect(sol.u[1][0]).toBe(5)
      expect(sol.u[sol.u.length - 1][0]).toBe(5)
    })
  })

  // --- Burgers' Equation ---

  describe('burgersEquation1D', () => {
    it('should satisfy boundary conditions', () => {
      const sol = burgersEquation1D(
        [0, 1], [0, 0.1],
        50, 50,
        x => Math.sin(Math.PI * x),
        0, 0
      )
      for (const slice of sol.u) {
        expect(Math.abs(slice[0])).toBeLessThan(1e-10)
        expect(Math.abs(slice[slice.length - 1])).toBeLessThan(1e-10)
      }
    })

    it('should produce a solution that evolves in time', () => {
      const sol = burgersEquation1D(
        [0, 1], [0, 0.5],
        50, 100,
        x => Math.sin(Math.PI * x),
        0, 0
      )
      // Check max value changes over time
      const icMax = Math.max(...sol.u[0].map(Math.abs))
      const finalMax = Math.max(...sol.u[sol.u.length - 1].map(Math.abs))
      // The solution should evolve
      expect(sol.u.length).toBeGreaterThan(2)
      // Solutions at different times should not be identical
      let differs = false
      for (let j = 0; j < sol.u[0].length; j++) {
        if (Math.abs(sol.u[0][j] - sol.u[sol.u.length - 1][j]) > 1e-6) {
          differs = true
          break
        }
      }
      expect(differs).toBe(true)
    })
  })

  // --- Biharmonic Equation ---

  describe('biharmonicEquation1D', () => {
    it('should satisfy boundary conditions', () => {
      const sol = biharmonicEquation1D(
        0.001,
        [0, 1], [0, 0.5],
        30, 100,
        x => Math.sin(Math.PI * x),
        () => 0,
        0, 0
      )
      for (const slice of sol.u) {
        expect(Math.abs(slice[0])).toBeLessThan(1e-8)
        expect(Math.abs(slice[slice.length - 1])).toBeLessThan(1e-8)
      }
    })

    it('should produce bounded solutions for small stiffness', () => {
      const sol = biharmonicEquation1D(
        0.0001,
        [0, 1], [0, 0.1],
        20, 20,
        x => Math.sin(Math.PI * x),
        () => 0,
        0, 0
      )
      let maxVal = 0
      for (const slice of sol.u) {
        for (const v of slice) {
          maxVal = Math.max(maxVal, Math.abs(v))
        }
      }
      expect(maxVal).toBeLessThan(100) // bounded
    })
  })

  // --- Stability Analysis ---

  describe('stabilityAnalysis', () => {
    it('should detect stable scheme', () => {
      const result = stabilityAnalysis(0.01, 0.0001, 0.05)
      expect(result.stable).toBe(true)
      expect(result.r).toBeLessThanOrEqual(0.5)
    })

    it('should detect unstable scheme', () => {
      const result = stabilityAnalysis(1, 0.1, 0.1)
      expect(result.stable).toBe(false)
      expect(result.r).toBeGreaterThan(0.5)
    })

    it('should compute CFL number', () => {
      const result = stabilityAnalysis(0.5, 0.01, 0.1)
      expect(result.cfl).toBeCloseTo(0.05, 10)
    })
  })

  // --- Well-posedness ---

  describe('isWellPosed', () => {
    it('should return true for well-behaved solution', () => {
      const sol = laplaceEquation2D(
        [0, 1], [0, 1],
        10, 10,
        () => 0,
        2000, 1e-8
      )
      const result = isWellPosed(sol.u, [0, 0], 0.001, 0.01, 0.01)
      expect(result).toBe(true)
    })
  })

  // --- Theorems ---

  it('should pass all PDE theorem tests', () => {
    const results = runPDETheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
