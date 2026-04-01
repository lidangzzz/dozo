/**
 * Tests for Stochastic Processes
 */

import { describe, it, expect } from 'vitest'
import {
  createStochasticProcessesEnv,
  randomWalk1D,
  randomWalk2D,
  gamblersRuin,
  gamblersRuinDuration,
  simulateGamblersRuin,
  poissonProcess,
  poissonPMF,
  brownianMotion,
  isMartingale,
  isSubmartingale,
  stoppingTime,
  expectedStoppingTime,
  waldEquation,
  expectedHittingTime,
  recurrenceProbability,
  lawOfLargeNumbers,
  centralLimitTheorem,
  kolmogorovZeroOneLaw,
  birthDeathProcess,
  extinctionProbability,
  mm1Queue,
  mm1SteadyState,
  mm1MeanQueueLength,
  runStochasticProcessesTheorems,
} from '../src/Probability/StochasticProcesses'

function mulberry32(seed: number): () => number {
  let state = seed | 0
  return () => {
    state = (state + 0x6D2B79F5) | 0
    let t = Math.imul(state ^ (state >>> 15), 1 | state)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296
  }
}

describe('Stochastic Processes', () => {
  it('should create environment with axioms', () => {
    const env = createStochasticProcessesEnv()
    expect(env.has('StochasticProcess')).toBe(true)
    expect(env.has('RandomWalk')).toBe(true)
    expect(env.has('PoissonProcess')).toBe(true)
    expect(env.has('BrownianMotion')).toBe(true)
    expect(env.has('Martingale')).toBe(true)
    expect(env.has('StoppingTime')).toBe(true)
    expect(env.has('BirthDeathProcess')).toBe(true)
    expect(env.has('QueueProcess')).toBe(true)
  })

  // ---- Random Walk 1D ----

  it('should simulate 1D random walk starting at 0', () => {
    const walk = randomWalk1D(1000, 42)
    expect(walk.length).toBe(1001)
    expect(walk[0]).toBe(0)
    for (let i = 1; i < walk.length; i++) {
      expect(Math.abs(walk[i] - walk[i - 1])).toBe(1)
    }
  })

  it('should simulate 1D random walk with custom start', () => {
    const walk = randomWalk1D(100, 42, 5)
    expect(walk[0]).toBe(5)
  })

  it('should have 1D random walk with zero mean', () => {
    const numWalks = 500
    const finals: number[] = []
    for (let i = 0; i < numWalks; i++) {
      const w = randomWalk1D(500, 42 + i * 7)
      finals.push(w[w.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numWalks
    expect(Math.abs(mean)).toBeLessThan(5)
  })

  // ---- Random Walk 2D ----

  it('should simulate 2D random walk', () => {
    const walk = randomWalk2D(100, 42)
    expect(walk.length).toBe(101)
    expect(walk[0]).toEqual({ x: 0, y: 0 })
    for (let i = 1; i < walk.length; i++) {
      const dx = Math.abs(walk[i].x - walk[i - 1].x)
      const dy = Math.abs(walk[i].y - walk[i - 1].y)
      expect(dx + dy).toBe(1) // exactly one coordinate changes by 1
    }
  })

  // ---- Gambler's Ruin ----

  it('should compute exact gambler ruin probability for fair game', () => {
    // Fair: P(ruin) = 1 - start/target
    expect(gamblersRuin(3, 10)).toBeCloseTo(0.7, 10)
    expect(gamblersRuin(5, 10)).toBeCloseTo(0.5, 10)
    expect(gamblersRuin(1, 10)).toBeCloseTo(0.9, 10)
  })

  it('should compute exact gambler ruin probability for biased game', () => {
    const p = 0.4
    const q = 0.6
    const ratio = q / p
    // P(ruin) = (ratio^i - ratio^N) / (1 - ratio^N)
    const prob = gamblersRuin(5, 10, p)
    const expected = (Math.pow(ratio, 5) - Math.pow(ratio, 10)) / (1 - Math.pow(ratio, 10))
    expect(prob).toBeCloseTo(expected, 10)
  })

  it('should compute expected duration of gambler ruin', () => {
    // Fair game: E[T] = i * (N - i)
    expect(gamblersRuinDuration(3, 10)).toBeCloseTo(21, 10)
    expect(gamblersRuinDuration(5, 10)).toBeCloseTo(25, 10)
  })

  it('should simulate gambler ruin', () => {
    const result = simulateGamblersRuin(5, 10, 0.5, 42)
    expect([0, 10]).toContain(result.winner)
    expect(result.duration).toBeGreaterThan(0)
  })

  it('should have simulation match theory for gambler ruin', () => {
    const start = 3
    const target = 10
    const theoretical = gamblersRuin(start, target)
    let ruins = 0
    const numSims = 2000
    for (let i = 0; i < numSims; i++) {
      const result = simulateGamblersRuin(start, target, 0.5, 42 + i * 3)
      if (result.winner === 0) ruins++
    }
    const empirical = ruins / numSims
    expect(Math.abs(empirical - theoretical)).toBeLessThan(0.05)
  })

  // ---- Poisson Process ----

  it('should simulate Poisson process', () => {
    const events = poissonProcess(2, 10, 42)
    expect(events.length).toBeGreaterThan(0)
    for (let i = 1; i < events.length; i++) {
      expect(events[i]).toBeGreaterThan(events[i - 1])
    }
    events.forEach(e => {
      expect(e).toBeGreaterThan(0)
      expect(e).toBeLessThanOrEqual(10)
    })
  })

  it('should have Poisson process with correct mean', () => {
    const lambda = 3
    const T = 5
    const numSims = 1000
    const counts: number[] = []
    for (let i = 0; i < numSims; i++) {
      const events = poissonProcess(lambda, T, 42 + i * 13)
      counts.push(events.length)
    }
    const mean = counts.reduce((s, v) => s + v, 0) / numSims
    expect(mean).toBeCloseTo(lambda * T, 0)
  })

  it('should compute Poisson PMF correctly', () => {
    // P(X=0) = e^{-lambda}
    expect(poissonPMF(0, 1)).toBeCloseTo(Math.exp(-1), 10)
    // P(X=1) = lambda * e^{-lambda}
    expect(poissonPMF(1, 1)).toBeCloseTo(Math.exp(-1), 10)
    // PMF sums to 1 (for small k, approximate)
    let sum = 0
    for (let k = 0; k <= 20; k++) sum += poissonPMF(k, 3)
    expect(sum).toBeCloseTo(1, 6)
  })

  // ---- Brownian Motion ----

  it('should simulate Brownian motion', () => {
    const path = brownianMotion(1000, 1, 42)
    expect(path.length).toBe(1001)
    expect(path[0]).toBe(0)
  })

  it('should have Brownian motion with correct variance', () => {
    const numPaths = 500
    const finals: number[] = []
    for (let i = 0; i < numPaths; i++) {
      const path = brownianMotion(1000, 1, 42 + i * 11)
      finals.push(path[path.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numPaths
    const variance = finals.reduce((s, v) => s + (v - mean) ** 2, 0) / numPaths
    expect(Math.abs(mean)).toBeLessThan(0.15)
    expect(variance).toBeGreaterThan(0.6)
    expect(variance).toBeLessThan(1.5)
  })

  // ---- Martingale ----

  it('should verify martingale property for symmetric random walk', () => {
    const samples: [number, number][] = []
    for (let s = 0; s < 200; s++) {
      const walk = randomWalk1D(50, 42 + s * 17)
      for (let t = 0; t < walk.length - 1; t++) {
        samples.push([walk[t], walk[t + 1]])
      }
    }
    expect(isMartingale(samples)).toBe(true)
  })

  it('should detect non-martingale', () => {
    const samples: [number, number][] = []
    for (let s = 0; s < 200; s++) {
      const rng = mulberry32(42 + s * 17)
      let pos = 0
      for (let t = 0; t < 50; t++) {
        const step = rng() < 0.5 ? 2 : -1
        const nextPos = pos + step
        samples.push([pos, nextPos])
        pos = nextPos
      }
    }
    expect(isMartingale(samples, 0.1, 20)).toBe(false)
  })

  it('should verify submartingale for biased walk with positive drift', () => {
    const samples: [number, number][] = []
    for (let s = 0; s < 100; s++) {
      const rng = mulberry32(42 + s * 13)
      let pos = 0
      for (let t = 0; t < 100; t++) {
        const step = rng() < 0.6 ? 1 : -1
        const nextPos = pos + step
        samples.push([pos, nextPos])
        pos = nextPos
      }
    }
    expect(isSubmartingale(samples, 0.1, 20)).toBe(true)
  })

  // ---- Stopping Time ----

  it('should compute stopping time', () => {
    const walk = randomWalk1D(1000, 42)
    const tau = stoppingTime(walk, (v) => v >= 5)
    expect(tau).toBeGreaterThan(0)
    expect(tau).toBeLessThanOrEqual(1000)
  })

  it('should compute expected stopping time', () => {
    const paths: number[][] = []
    for (let i = 0; i < 100; i++) {
      paths.push(randomWalk1D(500, 42 + i * 7))
    }
    const est = expectedStoppingTime(paths, (v) => Math.abs(v) >= 5)
    expect(est).toBeGreaterThan(0)
    expect(isFinite(est)).toBe(true)
  })

  // ---- Wald's Equation ----

  it('should verify Wald equation for symmetric walk', () => {
    const paths: number[][] = []
    for (let i = 0; i < 500; i++) {
      paths.push(randomWalk1D(200, 42 + i * 23))
    }
    const wald = waldEquation(paths, (path, t) => Math.abs(path[t]) >= 5)
    // For symmetric walk E[X] = 0, so E[S_N] should be near 0
    expect(Math.abs(wald.expectedSum)).toBeLessThan(1.5)
  })

  // ---- Expected Hitting Time ----

  it('should compute expected hitting time for bounded walk', () => {
    // On {0,...,10} starting at 5, target 0
    const ht = expectedHittingTime(5, 0, 10)
    expect(ht).toBeGreaterThan(0)
    expect(isFinite(ht)).toBe(true)
  })

  // ---- Recurrence vs Transience ----

  it('should show high recurrence probability for 1D walk', () => {
    const prob = recurrenceProbability(1, 300, 300)
    expect(prob).toBeGreaterThan(0.9)
  })

  it('should show high recurrence probability for 2D walk', () => {
    const prob = recurrenceProbability(2, 200, 200)
    expect(prob).toBeGreaterThan(0.5)
  })

  it('should show lower return probability for 3D vs 1D walk', () => {
    const prob3d = recurrenceProbability(3, 200, 200)
    const prob1d = recurrenceProbability(1, 200, 200)
    expect(prob3d).toBeLessThan(prob1d)
  })

  // ---- Law of Large Numbers ----

  it('should verify law of large numbers', () => {
    const lln = lawOfLargeNumbers(
      (seed) => {
        const rng = mulberry32(seed)
        return rng()
      },
      0.5,
      10000,
      0.1
    )
    expect(lln.converges).toBe(true)
  })

  // ---- Central Limit Theorem ----

  it('should verify central limit theorem', () => {
    const sampleGen = (seed: number): number[] => {
      const rng = mulberry32(seed)
      return Array.from({ length: 30 }, () => rng())
    }
    expect(centralLimitTheorem(sampleGen, 30, 500, 0.5, Math.sqrt(1 / 12), 0.1)).toBe(true)
  })

  // ---- Kolmogorov 0-1 Law ----

  it('should demonstrate Kolmogorov 0-1 law', () => {
    const kolm = kolmogorovZeroOneLaw(500, 1000, 42)
    expect(kolm.probabilityEstimate).toBeGreaterThan(0.5)
  })

  // ---- Birth-Death Process ----

  it('should simulate birth-death process', () => {
    const path = birthDeathProcess(
      { birthRate: 0.5, deathRate: 0.5, maxPopulation: 50, initialPopulation: 10 },
      1000,
      42
    )
    expect(path.length).toBe(1001)
    expect(path[0]).toBe(10)
    path.forEach(p => {
      expect(p).toBeGreaterThanOrEqual(0)
      expect(p).toBeLessThanOrEqual(50)
    })
  })

  it('should have certain extinction when death rate >= birth rate', () => {
    let extinctCount = 0
    const numSims = 300
    for (let i = 0; i < numSims; i++) {
      const path = birthDeathProcess(
        { birthRate: 0.3, deathRate: 0.7, maxPopulation: 50, initialPopulation: 5 },
        2000,
        42 + i * 7
      )
      if (path[path.length - 1] === 0) extinctCount++
    }
    expect(extinctCount / numSims).toBeGreaterThan(0.95)
  })

  it('should compute extinction probability', () => {
    expect(extinctionProbability(0.5, 0.5)).toBe(1)
    expect(extinctionProbability(0.3, 0.7)).toBe(1)
    expect(extinctionProbability(0.7, 0.3)).toBeCloseTo(3 / 7, 10)
  })

  // ---- M/M/1 Queue ----

  it('should simulate M/M/1 queue', () => {
    const path = mm1Queue(
      { arrivalRate: 0.5, serviceRate: 1.0, maxQueue: 30 },
      10000,
      42
    )
    expect(path.length).toBe(10001)
    path.forEach(q => {
      expect(q).toBeGreaterThanOrEqual(0)
      expect(q).toBeLessThanOrEqual(30)
    })
  })

  it('should have M/M/1 queue converge to steady state mean', () => {
    const rho = 0.5
    const theoreticalMean = mm1MeanQueueLength(rho)
    const path = mm1Queue(
      { arrivalRate: 0.5, serviceRate: 1.0, maxQueue: 30 },
      50000,
      42
    )
    const burnIn = 5000
    const meanLength = path.slice(burnIn).reduce((s, v) => s + v, 0) / (path.length - burnIn)
    expect(Math.abs(meanLength - theoreticalMean)).toBeLessThan(0.5)
  })

  it('should compute M/M/1 steady state probabilities', () => {
    const pi = mm1SteadyState(0.5)
    // pi[0] = 0.5, pi[1] = 0.25, pi[2] = 0.125, ...
    expect(pi[0]).toBeCloseTo(0.5, 10)
    expect(pi[1]).toBeCloseTo(0.25, 10)
    expect(pi[2]).toBeCloseTo(0.125, 10)
    const sum = pi.reduce((s, v) => s + v, 0)
    expect(sum).toBeCloseTo(1, 4)
  })

  // ---- Run all theorems ----

  it('should pass all stochastic processes theorem tests', () => {
    const results = runStochasticProcessesTheorems()
    expect(results.length).toBeGreaterThanOrEqual(10)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) {
      console.log('Failed theorems:', failed.map(f => f.name))
    }
    for (const r of results) {
      expect(r.result, `Theorem "${r.name}" failed`).toBe(true)
    }
  })
})
