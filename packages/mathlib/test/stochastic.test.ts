/**
 * Tests for Stochastic Processes
 */

import { describe, it, expect } from 'vitest'
import {
  createStochasticEnv,
  createMarkovChain,
  simulateMarkovChain,
  stationaryDistribution,
  isErgodic,
  hittingTime,
  randomWalk,
  poissonProcess,
  brownianMotion,
  isMartingale,
  optionalStopping,
  monteCarloIntegration,
  importanceSampling,
  markovInequality,
  chebyshevInequality,
  centralLimitTheorem,
  runStochasticTheorems,
} from '../src/Probability/Stochastic'

describe('Stochastic Processes', () => {
  it('should create stochastic environment with axioms', () => {
    const env = createStochasticEnv()
    expect(env.has('StochasticProcess')).toBe(true)
    expect(env.has('MarkovChain')).toBe(true)
    expect(env.has('Martingale')).toBe(true)
  })

  // ---- Markov Chain ----

  it('should simulate a Markov chain', () => {
    const chain = createMarkovChain([
      [0.7, 0.3],
      [0.4, 0.6],
    ])
    const path = simulateMarkovChain(chain, 0, 100, 42)
    expect(path.length).toBe(101)
    expect(path[0]).toBe(0)
    // All states should be valid
    path.forEach(s => {
      expect(s).toBeGreaterThanOrEqual(0)
      expect(s).toBeLessThan(2)
    })
  })

  it('should find stationary distribution', () => {
    const chain = createMarkovChain([
      [0.7, 0.3],
      [0.4, 0.6],
    ])
    const pi = stationaryDistribution(chain)
    // Analytical: pi = (0.4/0.7, 0.3/0.7) but let's solve:
    // pi0 * 0.7 + pi1 * 0.4 = pi0 => pi1 * 0.4 = pi0 * 0.3 => pi0/pi1 = 4/3
    // pi0 + pi1 = 1 => pi0 = 4/7, pi1 = 3/7
    expect(pi[0]).toBeCloseTo(4 / 7, 4)
    expect(pi[1]).toBeCloseTo(3 / 7, 4)
    expect(pi.reduce((s, v) => s + v, 0)).toBeCloseTo(1, 6)
  })

  it('should verify stationary distribution is invariant', () => {
    const chain = createMarkovChain([
      [0.5, 0.3, 0.2],
      [0.2, 0.6, 0.2],
      [0.1, 0.3, 0.6],
    ])
    const pi = stationaryDistribution(chain)
    // Check pi * P = pi
    for (let i = 0; i < chain.n; i++) {
      let piPi = 0
      for (let j = 0; j < chain.n; j++) {
        piPi += pi[j] * chain.P[j][i]
      }
      expect(piPi).toBeCloseTo(pi[i], 4)
    }
  })

  it('should detect ergodic and non-ergodic chains', () => {
    // Ergodic: fully connected, aperiodic
    const ergodic = createMarkovChain([
      [0.5, 0.5],
      [0.5, 0.5],
    ])
    expect(isErgodic(ergodic)).toBe(true)

    // Non-ergodic: absorbing states
    const nonErgodic = createMarkovChain([
      [1, 0],
      [0, 1],
    ])
    expect(isErgodic(nonErgodic)).toBe(false)

    // Ergodic: 3-state with self-loops
    const ergodic3 = createMarkovChain([
      [0.5, 0.3, 0.2],
      [0.2, 0.6, 0.2],
      [0.1, 0.3, 0.6],
    ])
    expect(isErgodic(ergodic3)).toBe(true)
  })

  it('should compute hitting time', () => {
    const chain = createMarkovChain([
      [0.5, 0.5, 0],
      [0.3, 0.4, 0.3],
      [0, 0, 1],
    ])
    // Hitting time from state 0 to itself is 0
    expect(hittingTime(chain, 0, 0)).toBe(0)
    // Hitting time from 0 to 2 should be positive and finite
    const ht = hittingTime(chain, 0, 2)
    expect(ht).toBeGreaterThan(0)
    expect(isFinite(ht)).toBe(true)
  })

  // ---- Random Walk ----

  it('should simulate 1D random walk', () => {
    const walk = randomWalk(1000, 42)
    expect(walk.length).toBe(1001)
    expect(walk[0]).toBe(0)
    // Adjacent positions differ by exactly 1
    for (let i = 1; i < walk.length; i++) {
      expect(Math.abs(walk[i] - walk[i - 1])).toBe(1)
    }
  })

  it('should have random walk with zero expected position', () => {
    // Simulate many walks and check mean
    const numWalks = 500
    const steps = 500
    const finals: number[] = []
    for (let i = 0; i < numWalks; i++) {
      const w = randomWalk(steps, 42 + i * 7)
      finals.push(w[w.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numWalks
    // Mean should be close to 0
    expect(Math.abs(mean)).toBeLessThan(5)
  })

  // ---- Poisson Process ----

  it('should simulate Poisson process', () => {
    const events = poissonProcess(2, 10, 42)
    expect(events.length).toBeGreaterThan(0)
    // Events should be sorted
    for (let i = 1; i < events.length; i++) {
      expect(events[i]).toBeGreaterThan(events[i - 1])
    }
    // All events should be within [0, T]
    events.forEach(e => {
      expect(e).toBeGreaterThan(0)
      expect(e).toBeLessThanOrEqual(10)
    })
  })

  it('should have Poisson process with correct rate', () => {
    const lambda = 3
    const T = 5
    const numSims = 1000
    const counts: number[] = []
    for (let i = 0; i < numSims; i++) {
      const events = poissonProcess(lambda, T, 42 + i * 13)
      counts.push(events.length)
    }
    const meanCount = counts.reduce((s, v) => s + v, 0) / numSims
    expect(meanCount).toBeCloseTo(lambda * T, 0)
  })

  // ---- Brownian Motion ----

  it('should simulate Brownian motion', () => {
    const path = brownianMotion(1000, 1, 42)
    expect(path.length).toBe(1001)
    expect(path[0]).toBe(0)
  })

  it('should have Brownian motion with correct variance', () => {
    const numPaths = 500
    const steps = 1000
    const T = 1
    const finals: number[] = []
    for (let i = 0; i < numPaths; i++) {
      const path = brownianMotion(steps, T, 42 + i * 11)
      finals.push(path[path.length - 1])
    }
    const mean = finals.reduce((s, v) => s + v, 0) / numPaths
    const variance = finals.reduce((s, v) => s + (v - mean) ** 2, 0) / numPaths
    expect(Math.abs(mean)).toBeLessThan(0.15)
    // Variance should be close to T = 1
    expect(variance).toBeGreaterThan(0.6)
    expect(variance).toBeLessThan(1.5)
  })

  // ---- Martingale ----

  it('should verify martingale property for fair game', () => {
    // Fair random walk is a martingale
    const samples: [number, number][] = []
    for (let s = 0; s < 200; s++) {
      const walk = randomWalk(50, 42 + s * 17)
      for (let t = 0; t < walk.length - 1; t++) {
        samples.push([walk[t], walk[t + 1]])
      }
    }
    expect(isMartingale(samples)).toBe(true)
  })

  it('should detect non-martingale', () => {
    // Biased random walk is NOT a martingale: step = +2 or -1
    // Use a deterministic biased walk to create samples with discrete X_t values
    function mulberry32(seed: number) {
      let state = seed | 0
      return () => {
        state = (state + 0x6D2B79F5) | 0
        let t = Math.imul(state ^ (state >>> 15), 1 | state)
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
        return ((t ^ (t >>> 14)) >>> 0) / 4294967296
      }
    }
    const samples: [number, number][] = []
    for (let s = 0; s < 200; s++) {
      const rng = mulberry32(42 + s * 17)
      let pos = 0
      for (let t = 0; t < 50; t++) {
        const step = rng() < 0.5 ? 2 : -1 // E[step] = 0.5, not 0
        const nextPos = pos + step
        samples.push([pos, nextPos])
        pos = nextPos
      }
    }
    expect(isMartingale(samples, 0.1, 20)).toBe(false)
  })

  // ---- Optional Stopping ----

  it('should verify optional stopping theorem', () => {
    const paths: number[][] = []
    for (let i = 0; i < 300; i++) {
      paths.push(randomWalk(200, 42 + i * 23))
    }
    const stopOk = optionalStopping(
      paths,
      (path, t) => Math.abs(path[t]) >= 5,
      0.5
    )
    expect(stopOk).toBe(true)
  })

  // ---- Monte Carlo Integration ----

  it('should integrate x^2 via Monte Carlo', () => {
    const estimate = monteCarloIntegration(
      (x: number) => x * x,
      0,
      1,
      100000,
      42
    )
    expect(estimate).toBeCloseTo(1 / 3, 2)
  })

  it('should integrate sin(x) via Monte Carlo', () => {
    const estimate = monteCarloIntegration(
      (x: number) => Math.sin(x),
      0,
      Math.PI,
      100000,
      42
    )
    expect(estimate).toBeCloseTo(2, 1)
  })

  // ---- Importance Sampling ----

  it('should integrate with importance sampling', () => {
    // Integrate f(x) = exp(-x) on [0, 10] = 1 - exp(-10) ~ 1
    // Use g(x) = 1/10 (uniform) on [0, 10]
    const rng = () => Math.random() * 10
    const g = (_x: number) => 1 / 10
    const estimate = importanceSampling(
      (x: number) => Math.exp(-x),
      g,
      rng,
      10000
    )
    expect(Math.abs(estimate - (1 - Math.exp(-10)))).toBeLessThan(0.1) // Increased tolerance for stochastic
  })

  // ---- Markov Inequality ----

  it('should verify Markov inequality', () => {
    // Generate non-negative samples from Exp(1)
    const seed = 99
    let state = seed | 0
    const rng = () => {
      state = (state + 0x6D2B79F5) | 0
      let t = Math.imul(state ^ (state >>> 15), 1 | state)
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296
    }
    const samples: number[] = []
    for (let i = 0; i < 10000; i++) {
      samples.push(-Math.log(1 - rng()))
    }
    expect(markovInequality(samples, 3)).toBe(true)
    expect(markovInequality(samples, 1)).toBe(true)
  })

  // ---- Chebyshev Inequality ----

  it('should verify Chebyshev inequality', () => {
    // Standard normal samples
    let state = 77 | 0
    const rng = () => {
      state = (state + 0x6D2B79F5) | 0
      let t = Math.imul(state ^ (state >>> 15), 1 | state)
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296
    }
    const samples: number[] = []
    for (let i = 0; i < 10000; i++) {
      const u1 = rng()
      const u2 = rng()
      samples.push(Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2))
    }
    expect(chebyshevInequality(samples, 2)).toBe(true)
    expect(chebyshevInequality(samples, 3)).toBe(true)
  })

  // ---- Central Limit Theorem ----

  it('should verify central limit theorem', () => {
    // Sample means of Uniform[0,1]: E = 0.5, Std = sqrt(1/12)
    const sampleGen = (seed: number): number[] => {
      let state = seed | 0
      const rng = () => {
        state = (state + 0x6D2B79F5) | 0
        let t = Math.imul(state ^ (state >>> 15), 1 | state)
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
        return ((t ^ (t >>> 14)) >>> 0) / 4294967296
      }
      return Array.from({ length: 30 }, () => rng())
    }
    expect(centralLimitTheorem(sampleGen, 30, 500, 0.5, Math.sqrt(1 / 12), 0.1)).toBe(true)
  })

  // ---- Run all theorems ----

  it('should pass all stochastic theorem tests', () => {
    const results = runStochasticTheorems()
    expect(results.length).toBeGreaterThanOrEqual(12)
    const failed = results.filter(r => !r.result)
    if (failed.length > 0) {
      console.log('Failed theorems:', failed.map(f => f.name))
    }
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
