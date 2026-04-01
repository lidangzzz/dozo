/**
 * Tests for Optimal Transport: Wasserstein distances, transport plans,
 * Kantorovich duality, Sinkhorn algorithm, Monge problem.
 */

import { describe, it, expect } from 'vitest'
import {
  createOptimalTransportEnv,
  makeDistribution,
  uniformDistribution,
  squaredCost,
  absoluteCost,
  transportCost,
  isValidTransportPlan,
  wasserstein1D,
  wassersteinDistance,
  sinkhornTransport,
  kantorovichDual,
  mongeMap1D,
  runOptimalTransportTheorems,
} from '../src/Measure/OptimalTransport'

describe('Optimal Transport', () => {
  it('should create environment', () => {
    const env = createOptimalTransportEnv()
    expect(env.has('WassersteinDistance')).toBe(true)
    expect(env.has('TransportPlan')).toBe(true)
    expect(env.has('KantorovichDuality')).toBe(true)
  })

  // --- Distributions ---
  describe('Distributions', () => {
    it('should create a distribution and normalize weights', () => {
      const d = makeDistribution([0, 1], [3, 7])
      expect(d.weights[0]).toBeCloseTo(0.3, 10)
      expect(d.weights[1]).toBeCloseTo(0.7, 10)
      const sum = d.weights.reduce((s, w) => s + w, 0)
      expect(sum).toBeCloseTo(1, 10)
    })

    it('should create uniform distribution', () => {
      const d = uniformDistribution([0, 1, 2, 3])
      expect(d.weights).toHaveLength(4)
      d.weights.forEach(w => expect(w).toBeCloseTo(0.25, 10))
    })
  })

  // --- Cost Functions ---
  describe('Cost Functions', () => {
    it('should compute squared cost', () => {
      expect(squaredCost(1, 3)).toBeCloseTo(4, 10)
      expect(squaredCost(0, 0)).toBe(0)
    })

    it('should compute absolute cost', () => {
      expect(absoluteCost(1, 3)).toBeCloseTo(2, 10)
      expect(absoluteCost(3, 1)).toBeCloseTo(2, 10)
    })
  })

  // --- Transport Plan ---
  describe('Transport Plan', () => {
    it('should compute transport cost', () => {
      const mu = makeDistribution([0], [1])
      const nu = makeDistribution([1], [1])
      const plan: ReturnType<typeof sinkhornTransport> = {
        gamma: [[1]],
        source: mu,
        target: nu,
      }
      expect(transportCost(plan, absoluteCost)).toBeCloseTo(1, 10)
    })

    it('should validate a correct transport plan', () => {
      const mu = makeDistribution([0, 1], [0.5, 0.5])
      const nu = makeDistribution([0, 1], [0.5, 0.5])
      const plan = {
        gamma: [[0.5, 0], [0, 0.5]],
        source: mu,
        target: nu,
      }
      expect(isValidTransportPlan(plan)).toBe(true)
    })

    it('should reject invalid transport plan with negative entries', () => {
      const mu = makeDistribution([0, 1], [0.5, 0.5])
      const nu = makeDistribution([0, 1], [0.5, 0.5])
      const plan = {
        gamma: [[-0.1, 0.6], [0.6, -0.1]],
        source: mu,
        target: nu,
      }
      expect(isValidTransportPlan(plan)).toBe(false)
    })
  })

  // --- W1 Distance (1D) ---
  describe('Wasserstein 1D', () => {
    it('should give zero for identical distributions', () => {
      // Use the same weights - uniformDistribution creates equal weights
      const mu = uniformDistribution([1, 2, 3])
      const same = uniformDistribution([1, 2, 3])
      const d = wasserstein1D(mu, same)
      expect(d).toBeCloseTo(0, 5)
    })

    it('should be symmetric', () => {
      const mu = uniformDistribution([0, 1, 2])
      const nu = uniformDistribution([1, 2, 3])
      const d1 = wasserstein1D(mu, nu)
      const d2 = wasserstein1D(nu, mu)
      expect(d1).toBeCloseTo(d2, 5)
    })

    it('should satisfy triangle inequality', () => {
      const mu = uniformDistribution([0])
      const nu = uniformDistribution([3])
      const sigma = uniformDistribution([1])
      const d12 = wasserstein1D(mu, nu)
      const d13 = wasserstein1D(mu, sigma)
      const d23 = wasserstein1D(sigma, nu)
      expect(d12).toBeLessThanOrEqual(d13 + d23 + 1e-10)
    })

    it('should compute W1 for shifted uniform distributions', () => {
      const mu = uniformDistribution([0, 1, 2, 3, 4])
      const nu = uniformDistribution([1, 2, 3, 4, 5])
      const d = wasserstein1D(mu, nu)
      expect(d).toBeCloseTo(1, 5)
    })

    it('should give zero for identical point masses', () => {
      const mu = makeDistribution([5], [1])
      const nu = makeDistribution([5], [1])
      expect(wasserstein1D(mu, nu)).toBeCloseTo(0, 10)
    })
  })

  // --- General Wasserstein Distance ---
  describe('Wasserstein Distance', () => {
    it('should compute W1 for point masses', () => {
      const mu = makeDistribution([0], [1])
      const nu = makeDistribution([1], [1])
      const d = wassersteinDistance(mu, nu, absoluteCost, 1)
      expect(d).toBeCloseTo(1, 5)
    })

    it('should compute W2 for point masses', () => {
      const mu = makeDistribution([0], [1])
      const nu = makeDistribution([1], [1])
      const d = wassersteinDistance(mu, nu, squaredCost, 2)
      expect(d).toBeCloseTo(1, 5)
    })
  })

  // --- Sinkhorn Algorithm ---
  describe('Sinkhorn Algorithm', () => {
    it('should produce a valid transport plan', () => {
      const mu = makeDistribution([0, 1], [0.4, 0.6])
      const nu = makeDistribution([0.5, 1.5], [0.5, 0.5])
      const plan = sinkhornTransport(mu, nu, absoluteCost, 0.05, 500)
      expect(isValidTransportPlan(plan, 1e-4)).toBe(true)
    })

    it('should produce non-negative entries', () => {
      const mu = makeDistribution([0, 1, 2], [0.3, 0.3, 0.4])
      const nu = makeDistribution([0.5, 1.5, 2.5], [0.25, 0.5, 0.25])
      const plan = sinkhornTransport(mu, nu, squaredCost, 0.01, 1000)
      for (let i = 0; i < plan.gamma.length; i++) {
        for (let j = 0; j < plan.gamma[0].length; j++) {
          expect(plan.gamma[i][j]).toBeGreaterThanOrEqual(-1e-8)
        }
      }
    })
  })

  // --- Kantorovich Duality ---
  describe('Kantorovich Duality', () => {
    it('should have dual value <= primal value', () => {
      const mu = makeDistribution([0, 1, 2], [0.3, 0.4, 0.3])
      const nu = makeDistribution([1, 2, 3], [0.5, 0.3, 0.2])
      const primal = wassersteinDistance(mu, nu, absoluteCost, 1)
      const { dualValue } = kantorovichDual(mu, nu, absoluteCost, 1)
      expect(dualValue).toBeLessThanOrEqual(primal + 1e-4)
    })

    it('should return phi, psi, and dualValue', () => {
      const mu = makeDistribution([0, 1], [0.5, 0.5])
      const nu = makeDistribution([2, 3], [0.5, 0.5])
      const result = kantorovichDual(mu, nu, absoluteCost, 1)
      expect(result.phi).toHaveLength(2)
      expect(result.psi).toHaveLength(2)
      expect(typeof result.dualValue).toBe('number')
    })
  })

  // --- Monge Map ---
  describe('Monge Map', () => {
    it('should map shifted distributions correctly', () => {
      const mu = uniformDistribution([0, 1, 2, 3, 4])
      const nu = uniformDistribution([5, 6, 7, 8, 9])
      const mongeMap = mongeMap1D(mu, nu)
      for (const [x, y] of mongeMap) {
        expect(Math.abs(y - (x + 5))).toBeLessThan(1e-10)
      }
    })

    it('should map identical distributions to themselves', () => {
      const mu = uniformDistribution([0, 1, 2])
      const mongeMap = mongeMap1D(mu, mu)
      for (const [x, y] of mongeMap) {
        expect(y).toBe(x)
      }
    })
  })

  // --- Theorem Tests ---
  it('should pass all optimal transport theorem tests', () => {
    const results = runOptimalTransportTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
