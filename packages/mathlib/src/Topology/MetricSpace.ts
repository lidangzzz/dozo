/**
 * Metric Spaces: axioms, completeness, contractions, Hausdorff distance
 * Inspired by mathlib4's Topology.MetricSpace.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createMetricSpaceEnv(): Environment {
  const env = Environment.empty()
  env.axiom('MetricSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('Ball', eSort(lvlSucc(lvlZero)))
  env.axiom('Sphere', eSort(lvlSucc(lvlZero)))
  return env
}

export interface MetricSpace<T> {
  distance: (a: T, b: T) => number
}

export const euclideanMetric: MetricSpace<number[]> = {
  distance: (a, b) => {
    let sum = 0
    for (let i = 0; i < Math.max(a.length, b.length); i++) {
      const d = (a[i] || 0) - (b[i] || 0)
      sum += d * d
    }
    return Math.sqrt(sum)
  }
}

export const manhattanMetric: MetricSpace<number[]> = {
  distance: (a, b) => {
    let sum = 0
    for (let i = 0; i < Math.max(a.length, b.length); i++) {
      sum += Math.abs((a[i] || 0) - (b[i] || 0))
    }
    return sum
  }
}

export const discreteMetric: MetricSpace<any> = {
  distance: (a, b) => a === b ? 0 : 1
}

export const supremumMetric: MetricSpace<number[]> = {
  distance: (a, b) => {
    let max = 0
    for (let i = 0; i < Math.max(a.length, b.length); i++) {
      max = Math.max(max, Math.abs((a[i] || 0) - (b[i] || 0)))
    }
    return max
  }
}

export function isMetricSpace<T>(m: MetricSpace<T>, samples: T[]): boolean {
  for (const x of samples) {
    for (const y of samples) {
      const d = m.distance(x, y)
      if (d < 0) return false
      if ((d === 0) !== (JSON.stringify(x) === JSON.stringify(y))) return false
      if (m.distance(x, y) !== m.distance(y, x)) return false
      for (const z of samples) {
        if (m.distance(x, z) > d + m.distance(y, z) + 1e-12) return false
      }
    }
  }
  return true
}

export function openBall<T>(m: MetricSpace<T>, center: T, radius: number, points: T[]): T[] {
  return points.filter(p => m.distance(center, p) < radius)
}

export function closedBall<T>(m: MetricSpace<T>, center: T, radius: number, points: T[]): T[] {
  return points.filter(p => m.distance(center, p) <= radius)
}

export function hausdorffDistance<T>(m: MetricSpace<T>, setA: T[], setB: T[]): number {
  if (setA.length === 0 || setB.length === 0) return Infinity
  const hAB = Math.max(...setA.map(a => Math.min(...setB.map(b => m.distance(a, b)))))
  const hBA = Math.max(...setB.map(b => Math.min(...setA.map(a => m.distance(b, a)))))
  return Math.max(hAB, hBA)
}

export function isCauchySequence<T>(m: MetricSpace<T>, seq: T[], epsilon: number = 1e-8): boolean {
  for (let n = 0; n < seq.length; n++) {
    for (let nn = n + 1; nn < seq.length; nn++) {
      if (m.distance(seq[n], seq[nn]) >= epsilon) return false
    }
  }
  return true
}

export function isContraction<T>(
  m: MetricSpace<T>,
  f: (x: T) => T,
  samples: T[],
  tolerance: number = 1e-6
): { isContraction: boolean; lipschitzConstant: number } {
  let maxRatio = 0
  for (const x of samples) {
    for (const y of samples) {
      const dxy = m.distance(x, y)
      if (dxy < tolerance) continue
      const dfxy = m.distance(f(x), f(y))
      const ratio = dfxy / dxy
      if (ratio > maxRatio) maxRatio = ratio
    }
  }
  return { isContraction: maxRatio < 1, lipschitzConstant: maxRatio }
}

export function findFixedPoint<T>(
  m: MetricSpace<T>,
  f: (x: T) => T,
  initial: T,
  iterations: number = 100,
  tolerance: number = 1e-10
): T {
  let current = initial
  for (let i = 0; i < iterations; i++) {
    const next = f(current)
    if (m.distance(current, next) < tolerance) return next
    current = next
  }
  return current
}

export function diameter<T>(m: MetricSpace<T>, points: T[]): number {
  let max = 0
  for (const a of points) {
    for (const b of points) {
      max = Math.max(max, m.distance(a, b))
    }
  }
  return max
}

export function radius<T>(m: MetricSpace<T>, center: T, points: T[]): number {
  let max = 0
  for (const p of points) {
    max = Math.max(max, m.distance(center, p))
  }
  return max
}

// Theorems
export function runMetricSpaceTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []
  const EPS = 1e-8

  const eucSamples = [
    [0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1],
    [1, 0, 1], [0, 1, 1], [1, 1, 1], [2, 3, 1], [1, 2, 3],
    [-1, 0, 0], [0, -1, 0], [0, 0, -1]
  ]

  // 1. Euclidean metric axioms
  results.push({ name: 'euclidean_metric_axioms', result: isMetricSpace(euclideanMetric, eucSamples) })

  // 2. Manhattan metric axioms
  results.push({ name: 'manhattan_metric_axioms', result: isMetricSpace(manhattanMetric, eucSamples) })

  // 3. Discrete metric axioms
  results.push({ name: 'discrete_metric_axioms', result: isMetricSpace(discreteMetric, [1, 'a', 'b', 1, 'a']) })

  // 4. Supremum metric axioms
  results.push({ name: 'supremum_metric_axioms', result: isMetricSpace(supremumMetric, eucSamples) })

  // 5. Open ball is subset of closed ball
  {
    const ob = openBall(euclideanMetric, [0, 0, 0], 1.5, eucSamples)
    const cb = closedBall(euclideanMetric, [0, 0, 0], 1.5, eucSamples)
    results.push({ name: 'open_ball_subset_closed_ball', result: ob.every(p => cb.includes(p)) })
  }

  // 6. Hausdorff distance properties
  {
    const setA = [[0, 0, 0], [1, 0, 0]]
    const setB = [[0, 1, 0], [0, 0, 1]]
    const h = hausdorffDistance(euclideanMetric, setA, setB)
    results.push({ name: 'hausdorff_nonnegative', result: h >= 0 })
    results.push({ name: 'hausdorff_same_set_zero', result: hausdorffDistance(euclideanMetric, setA, setA) === 0 })
    results.push({ name: 'hausdorff_symmetric', result: Math.abs(hausdorffDistance(euclideanMetric, setA, setB) - hausdorffDistance(euclideanMetric, setB, setA)) < EPS })
  }

  // 7. Contraction mapping: f(x) = x/2 is a contraction
  {
    const f = (x: number[]) => x.map(v => v * 0.5)
    const { isContraction: ic, lipschitzConstant } = isContraction(euclideanMetric, f, eucSamples)
    results.push({ name: 'contraction_mapping', result: ic && lipschitzConstant < 1 })
  }

  // 8. Fixed point of contraction mapping
  {
    const f = (x: number[]) => x.map(v => v * 0.5)
    const fixed = findFixedPoint(euclideanMetric, f, [3, 3, 3], 50)
    results.push({ name: 'fixed_point_found', result: fixed.every(v => Math.abs(v) < 0.1) })
  }

  // 9. Diameter
  {
    const pts = [[0, 0, 0], [1, 0, 0], [0, 1, 0]]
    const d = diameter(euclideanMetric, pts)
    results.push({ name: 'diameter_correct', result: Math.abs(d - Math.SQRT2) < EPS })
  }

  // 10. Triangle inequality
  {
    const a = [1, 2, 3], b = [4, 5, 6], c = [2, 3, 4]
    results.push({ name: 'triangle_inequality_euclidean', result: euclideanMetric.distance(a, c) <= euclideanMetric.distance(a, b) + euclideanMetric.distance(b, c) })
    results.push({ name: 'triangle_inequality_manhattan', result: manhattanMetric.distance(a, c) <= manhattanMetric.distance(a, b) + manhattanMetric.distance(b, c) })
  }

  // 11. Specific distance values
  results.push({ name: 'euclidean_distance_correct', result: Math.abs(euclideanMetric.distance([0, 0], [3, 4]) - 5) < EPS })
  results.push({ name: 'manhattan_distance_correct', result: manhattanMetric.distance([0, 0], [3, 4]) === 7 })

  return results
}
