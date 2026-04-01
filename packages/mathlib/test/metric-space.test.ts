/**
 * Tests for Metric Spaces
 */

import { describe, it, expect } from 'vitest'
import {
  createMetricSpaceEnv,
  euclideanMetric,
  manhattanMetric,
  discreteMetric,
  supremumMetric,
  isMetricSpace,
  openBall,
  closedBall,
  hausdorffDistance,
  isContraction,
  findFixedPoint,
  diameter,
  radius,
  runMetricSpaceTheorems
} from '../src/Topology/MetricSpace'

const EPS = 1e-8

describe('Metric Space', () => {
  it('should create environment', () => {
    const env = createMetricSpaceEnv()
    expect(env.has('MetricSpace')).toBe(true)
    expect(env.has('Ball')).toBe(true)
    expect(env.has('Sphere')).toBe(true)
  })

  it('should verify Euclidean metric axioms', () => {
    const samples = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 1], [2, 3, 1]]
    expect(isMetricSpace(euclideanMetric, samples)).toBe(true)
  })

  it('should verify Manhattan metric axioms', () => {
    const samples = [[0, 0], [1, 0], [0, 1], [1, 1], [2, 3]]
    expect(isMetricSpace(manhattanMetric, samples)).toBe(true)
  })

  it('should verify discrete metric axioms', () => {
    const samples = [1, 'a', 'b', 'c', 1, 'a', true, null]
    expect(isMetricSpace(discreteMetric, samples)).toBe(true)
  })

  it('should verify supremum metric axioms', () => {
    const samples = [[0, 0], [1, 0], [0, 1], [1, 1], [2, 3]]
    expect(isMetricSpace(supremumMetric, samples)).toBe(true)
  })

  it('should compute open ball', () => {
    const points = [[0, 0], [0.5, 0], [1, 0], [1.5, 0], [2, 0]]
    const ob = openBall(euclideanMetric, [0, 0], 1.5, points)
    expect(ob).toEqual([[0, 0], [0.5, 0], [1, 0]])
  })

  it('should compute closed ball', () => {
    const points = [[0, 0], [0.5, 0], [1, 0], [1.5, 0], [2, 0]]
    const cb = closedBall(euclideanMetric, [0, 0], 1.5, points)
    expect(cb).toEqual([[0, 0], [0.5, 0], [1, 0], [1.5, 0]])
  })

  it('should compute Hausdorff distance', () => {
    const setA = [[0, 0], [1, 0]]
    const setB = [[0, 1], [1, 1]]
    const h = hausdorffDistance(euclideanMetric, setA, setB)
    expect(h).toBeCloseTo(1)
  })

  it('should have zero Hausdorff distance for identical sets', () => {
    const setA = [[0, 0], [1, 0]]
    expect(hausdorffDistance(euclideanMetric, setA, setA)).toBe(0)
  })

  it('should identify contraction', () => {
    const f = (x: number[]) => x.map(v => v * 0.5)
    const samples = [[1, 0], [0, 1], [2, 0], [0, 2], [1, 1]]
    const { isContraction: ic, lipschitzConstant } = isContraction(euclideanMetric, f, samples)
    expect(ic).toBe(true)
    expect(lipschitzConstant).toBeLessThanOrEqual(0.5)
  })

  it('should find fixed point of contraction', () => {
    const f = (x: number[]) => x.map(v => v * 0.5)
    const fixed = findFixedPoint(euclideanMetric, f, [4, 4], 100)
    expect(fixed.every(v => Math.abs(v) < 1e-8)).toBe(true)
  })

  it('should compute diameter', () => {
    const pts = [[0, 0], [1, 0], [0, 1]]
    const d = diameter(euclideanMetric, pts)
    expect(d).toBeCloseTo(Math.SQRT2)
  })

  it('should compute Euclidean distance', () => {
    expect(euclideanMetric.distance([0, 0], [3, 4])).toBeCloseTo(5)
  })

  it('should compute Manhattan distance', () => {
    expect(manhattanMetric.distance([0, 0], [3, 4])).toBe(7)
  })

  it('should compute supremum distance', () => {
    expect(supremumMetric.distance([0, 0], [3, 4])).toBe(4)
  })

  it('should pass all metric space theorem tests', () => {
    const results = runMetricSpaceTheorems()
    expect(results.length).toBeGreaterThan(0)
    for (const r of results) {
      expect(r.result).toBe(true)
    }
  })
})
