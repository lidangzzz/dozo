/**
 * Tests for Bargaining Theory
 */

import { describe, it, expect } from 'vitest'
import {
  createBargainingTheoryEnv,
  type BargainingProblem,
  nashBargainingSolution,
  kalaiSmorodinskySolution,
  egalitarianSolution,
  isParetoOptimal,
  paretoFrontier,
  bargainingPower,
  type CooperativeGame,
  createCooperativeGame,
  shapleyValue,
  computeCore,
  verifyParetoAxiom,
  verifyIndividualRationality,
  verifySymmetryAxiom,
  verifyScaleInvariance,
  runBargainingTheoryTheorems,
} from '../src/GameTheory/BargainingTheory.js'

describe('Bargaining Theory', () => {
  it('should create environment', () => {
    const env = createBargainingTheoryEnv()
    expect(env.has('BargainingProblem')).toBe(true)
    expect(env.has('NashSolution')).toBe(true)
    expect(env.has('ParetoFrontier')).toBe(true)
  })

  it('should compute Nash bargaining solution', () => {
    const problem: BargainingProblem = {
      feasibleSet: [[0, 10], [1, 9], [2, 8], [3, 7], [4, 6], [5, 5], [6, 4], [7, 3], [8, 2], [9, 1], [10, 0]],
      disagreementPoint: [0, 0],
    }
    const nash = nashBargainingSolution(problem)
    expect(nash.isIndividuallyRational).toBe(true)
    expect(nash.nashProduct).toBe(25) // 5*5=25 (max product)
    expect(Math.abs(nash.utilities[0] - 5)).toBeLessThan(1)
    expect(Math.abs(nash.utilities[1] - 5)).toBeLessThan(1)
  })

  it('should compute Kalai-Smorodinsky solution', () => {
    const problem: BargainingProblem = {
      feasibleSet: [[0, 10], [1, 9], [2, 8], [3, 7], [4, 6], [5, 5], [6, 4], [7, 3], [8, 2], [9, 1], [10, 0]],
      disagreementPoint: [0, 0],
    }
    const ks = kalaiSmorodinskySolution(problem)
    expect(ks.isIndividuallyRational).toBe(true)
    expect(ks.isParetoOptimal).toBe(true)
  })

  it('should compute egalitarian solution', () => {
    const problem: BargainingProblem = {
      feasibleSet: [[0, 10], [1, 9], [2, 8], [3, 7], [4, 6], [5, 5], [6, 4], [7, 3], [8, 2], [9, 1], [10, 0]],
      disagreementPoint: [0, 0],
    }
    const egal = egalitarianSolution(problem)
    expect(egal.isIndividuallyRational).toBe(true)
    expect(Math.abs(egal.utilities[0] - egal.utilities[1])).toBeLessThan(1)
  })

  it('should compute pareto frontier', () => {
    const feasibleSet: [number, number][] = [[0, 10], [1, 8], [5, 5], [8, 1], [10, 0], [3, 3]]
    const frontier = paretoFrontier(feasibleSet)
    // (3,3) is dominated by (5,5), (1,8) is dominated by (0,10)
    expect(frontier.length).toBeLessThan(feasibleSet.length)
    expect(frontier.length).toBeGreaterThan(0)
  })

  it('should compute bargaining power', () => {
    const problem: BargainingProblem = {
      feasibleSet: [[0, 10], [5, 5], [10, 0]],
      disagreementPoint: [0, 0],
    }
    const solution = nashBargainingSolution(problem)
    const power = bargainingPower(solution, problem)
    expect(Math.abs(power[0] - 0.5)).toBeLessThan(0.01)
    expect(Math.abs(power[1] - 0.5)).toBeLessThan(0.01)
  })

  it('should compute Shapley value', () => {
    const game = createCooperativeGame([0, 1, 2], (coalition) => {
      if (coalition.length === 0) return 0
      if (coalition.length === 3) return 12
      if (coalition.length === 2) return 6
      return 0
    })
    const sv = shapleyValue(game)
    expect(Math.abs(sv[0] + sv[1] + sv[2] - 12)).toBeLessThan(1)
    expect(Math.abs(sv[0] - sv[1])).toBeLessThan(1)
    expect(Math.abs(sv[1] - sv[2])).toBeLessThan(1)
  })

  it('should compute core', () => {
    const game = createCooperativeGame([0, 1], (coalition) => {
      if (coalition.length === 0) return 0
      if (coalition.length === 2) return 10
      return 0
    })
    const core = computeCore(game)
    expect(core.length).toBeGreaterThan(0)
  })

  it('should verify Pareto axiom', () => {
    const solutions = [
      { utilities: [5, 5] as [number, number], isParetoOptimal: true, isIndividuallyRational: true, nashProduct: 25 },
    ]
    expect(verifyParetoAxiom(solutions)).toBe(true)
  })

  it('should verify individual rationality', () => {
    const solutions = [
      { utilities: [5, 5] as [number, number], isParetoOptimal: true, isIndividuallyRational: true, nashProduct: 25 },
    ]
    expect(verifyIndividualRationality(solutions)).toBe(true)
  })

  it('should verify symmetry axiom', () => {
    const problem: BargainingProblem = {
      feasibleSet: [[5, 5], [10, 0], [0, 10]],
      disagreementPoint: [0, 0],
    }
    const solution = nashBargainingSolution(problem)
    expect(verifySymmetryAxiom(problem, solution)).toBe(true)
  })

  it('should verify scale invariance', () => {
    const problem: BargainingProblem = {
      feasibleSet: [[5, 5], [10, 0], [0, 10]],
      disagreementPoint: [0, 0],
    }
    expect(verifyScaleInvariance(problem, 2, 3)).toBe(true)
  })

  it('should pass all theorem tests', () => {
    const results = runBargainingTheoryTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
