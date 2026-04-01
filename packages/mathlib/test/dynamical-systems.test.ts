/**
 * Tests for Dynamical Systems
 */

import { describe, it, expect } from 'vitest'
import {
  createDynamicalSystemsEnv,
  iterate,
  fixedPoints,
  isStableFixedPoint,
  lyapunovExponent,
  isChaotic,
  logisticMap,
  findPeriod,
  henonMap,
  lorenzSystem,
  bifurcationDiagram,
  cobwebData,
  poincareSection,
  runDynamicalSystemsTheorems
} from '../src/Analysis/DynamicalSystems'

describe('Dynamical Systems', () => {
  it('should create environment', () => {
    const env = createDynamicalSystemsEnv()
    expect(env.has('DynamicalSystem')).toBe(true)
    expect(env.has('Attractor')).toBe(true)
    expect(env.has('Bifurcation')).toBe(true)
  })

  it('should iterate a map', () => {
    const orbit = iterate(x => x * x, 2, 5)
    expect(orbit).toEqual([2, 4, 16, 256, 65536, 4294967296])
  })

  it('should find fixed points of logistic map', () => {
    const f = logisticMap(2.5)
    const fps = fixedPoints(f, 0, 1)
    expect(fps.some(p => Math.abs(p - 0.6) < 0.01)).toBe(true)
  })

  it('should check stability of fixed points', () => {
    const f = logisticMap(2)
    expect(isStableFixedPoint(f, 0.5)).toBe(true)
  })

  it('should compute Lyapunov exponent', () => {
    const le = lyapunovExponent(logisticMap(2.5), 0.3)
    expect(le).toBeLessThan(0) // stable => negative
  })

  it('should detect chaos', () => {
    expect(isChaotic(logisticMap(4), 0.1)).toBe(true)
  })

  it('should find period', () => {
    expect(findPeriod(logisticMap(2.5), 0.3)).toBe(1)
    expect(findPeriod(logisticMap(3.2), 0.3)).toBe(2)
  })

  it('should simulate Lorenz system', () => {
    const traj = lorenzSystem(10, 28, 8/3, [1, 1, 1], 0.01, 100)
    expect(traj.length).toBe(101)
    expect(traj.every(([x, y, z]) => isFinite(x) && isFinite(y) && isFinite(z))).toBe(true)
  })

  it('should generate bifurcation diagram', () => {
    const diagram = bifurcationDiagram(2.5, 3.0, 10)
    expect(diagram.length).toBeGreaterThan(0)
  })

  it('should generate cobweb data', () => {
    const data = cobwebData(logisticMap(2.5), 0.3, 10)
    expect(data.x.length).toBeGreaterThan(0)
  })

  it('should compute Poincare section', () => {
    const traj = lorenzSystem(10, 28, 8/3, [1, 1, 1], 0.01, 2000)
    const section = poincareSection(traj, 2, 25) // z = 25 plane
    expect(section.length).toBeGreaterThan(0)
  })

  it('should create Henon map', () => {
    const henon = henonMap(1.4, 0.3)
    const [x, y] = henon([0, 0])
    expect(x).toBe(1)
    expect(y).toBe(0)
  })

  it('should pass all dynamical systems theorem tests', () => {
    const results = runDynamicalSystemsTheorems()
    expect(results.length).toBeGreaterThan(0)
    results.forEach(r => {
      expect(r.result).toBe(true)
    })
  })
})
