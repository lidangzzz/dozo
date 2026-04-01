/**
 * Tests for Evolutionary Game Theory (inspired by Maynard Smith & Price)
 */

import { describe, it, expect } from 'vitest'
import {
  createEvolutionaryGameTheoryEnv,
  computeFitness,
  averageFitness,
  replicatorDynamics,
  simulateReplicatorDynamics,
  isESS,
  mixedPayoff,
  isPureStrategyESS,
  hawkDoveGame,
  hawkDoveESS,
  prisonersDilemma,
  coordinationGame,
  findPureNashEquilibria,
  hasConverged,
  dominantStrategy,
  verifyMixedESS,
  runEvolutionaryGameTheoryTheorems,
} from '../src/GameTheory/EvolutionaryGameTheory'

describe('Evolutionary Game Theory', () => {
  it('should create environment', () => {
    const env = createEvolutionaryGameTheoryEnv()
    expect(env.has('Population')).toBe(true)
    expect(env.has('Strategy')).toBe(true)
    expect(env.has('Fitness')).toBe(true)
  })

  // Fitness Computation
  describe('Fitness Computation', () => {
    it('should compute fitness against uniform population', () => {
      const hd = hawkDoveGame(4, 8)
      const fitness = computeFitness(hd, [0.5, 0.5], 0)
      expect(fitness).toBeCloseTo(1, 10)
    })

    it('should compute average fitness', () => {
      const hd = hawkDoveGame(4, 8)
      const avgFit = averageFitness(hd, [0.5, 0.5])
      expect(avgFit).toBeCloseTo(1, 10)
    })
  })

  // Replicator Dynamics
  describe('Replicator Dynamics', () => {
    it('should have derivatives sum to zero', () => {
      const hd = hawkDoveGame(4, 8)
      const derivs = replicatorDynamics(hd, [0.3, 0.7])
      const sum = derivs.reduce((s, d) => s + d, 0)
      expect(sum).toBeCloseTo(0, 10)
    })

    it('should simulate population dynamics', () => {
      const pd = prisonersDilemma()
      const history = simulateReplicatorDynamics(pd, [0.5, 0.5], 100, 0.01)
      expect(history.length).toBe(101)
    })

    it('should converge to dominant strategy in Prisoners Dilemma', () => {
      const pd = prisonersDilemma()
      const history = simulateReplicatorDynamics(pd, [0.5, 0.5], 500, 0.01)
      const final = history[history.length - 1]
      expect(final[1]).toBeGreaterThan(0.99)
    })
  })

  // ESS
  describe('Evolutionarily Stable Strategies', () => {
    it('should identify Hawk-Dove mixed ESS', () => {
      const ess = hawkDoveESS(4, 8)
      expect(ess[0]).toBeCloseTo(0.5, 10)
      expect(ess[1]).toBeCloseTo(0.5, 10)
    })

    it('should verify ESS stability against mutants', () => {
      const hd = hawkDoveGame(4, 8)
      const ess = hawkDoveESS(4, 8)
      expect(isESS(hd, ess, [1, 0])).toBe(true)
    })

    it('should identify Defect as ESS in Prisoners Dilemma', () => {
      const pd = prisonersDilemma()
      expect(isPureStrategyESS(pd, 1)).toBe(true)
    })

    it('should identify Cooperate as NOT ESS in Prisoners Dilemma', () => {
      const pd = prisonersDilemma()
      expect(isPureStrategyESS(pd, 0)).toBe(false)
    })

    it('should verify mixed ESS against multiple mutants', () => {
      const hd = hawkDoveGame(4, 8)
      const ess = hawkDoveESS(4, 8)
      const mutants = [[1, 0], [0, 1], [0.6, 0.4], [0.4, 0.6]]
      expect(verifyMixedESS(hd, ess, mutants)).toBe(true)
    })
  })

  // Classic Games
  describe('Classic Games', () => {
    it('should create Hawk-Dove game with correct payoffs', () => {
      const V = 4, C = 8
      const hd = hawkDoveGame(V, C)
      expect(hd[0][0]).toBeCloseTo((V - C) / 2, 10)
      expect(hd[0][1]).toBeCloseTo(V, 10)
      expect(hd[1][0]).toBeCloseTo(0, 10)
      expect(hd[1][1]).toBeCloseTo(V / 2, 10)
    })

    it('should create Prisoners Dilemma with correct structure', () => {
      const pd = prisonersDilemma(5, 3, 1, 0)
      expect(pd[1][0]).toBeGreaterThan(pd[0][0])
      expect(pd[0][0]).toBeGreaterThan(pd[1][1])
      expect(pd[1][1]).toBeGreaterThan(pd[0][1])
    })

    it('should create coordination game', () => {
      const coord = coordinationGame(3, 2)
      expect(coord[0][0]).toBe(3)
      expect(coord[1][1]).toBe(2)
      expect(coord[0][1]).toBe(0)
      expect(coord[1][0]).toBe(0)
    })
  })

  // Nash Equilibrium vs ESS
  describe('Nash Equilibrium vs ESS', () => {
    it('should find Nash equilibria', () => {
      const pd = prisonersDilemma()
      const nash = findPureNashEquilibria(pd)
      expect(nash).toContain(1)
    })

    it('should have both coordination strategies as Nash', () => {
      const coord = coordinationGame(3, 2)
      const nash = findPureNashEquilibria(coord)
      expect(nash.length).toBe(2)
    })
  })

  // Mixed Payoff
  describe('Mixed Payoff', () => {
    it('should compute mixed payoff correctly', () => {
      const hd = hawkDoveGame(6, 12)
      const strategy = [0.5, 0.5]
      const payoff = mixedPayoff(hd, strategy, strategy)
      expect(payoff).toBeCloseTo(1.5, 5)
    })
  })

  // Population Dynamics Analysis
  describe('Population Dynamics Analysis', () => {
    it('should detect convergence', () => {
      expect(hasConverged([1, 0])).toBe(true)
      expect(hasConverged([0, 1])).toBe(true)
      expect(hasConverged([0.5, 0.5])).toBe(false)
    })

    it('should find dominant strategy', () => {
      expect(dominantStrategy([0.2, 0.8])).toBe(1)
      expect(dominantStrategy([0.9, 0.1])).toBe(0)
    })
  })

  // Run all theorems
  it('should pass all evolutionary game theory theorem tests', () => {
    const results = runEvolutionaryGameTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
