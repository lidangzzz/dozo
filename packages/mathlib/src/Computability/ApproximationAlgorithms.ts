/**
 * Approximation Algorithms: approximation algorithms, polynomial approximation, numerical optimization
 * Inspired by mathlib4's optimization and approximation theory
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createApproximationAlgorithmsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Approximation', eSort(lvlSucc(lvlZero)))
  env.axiom('OptimizationProblem', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Polynomial Approximation
// ============================================================================

// Taylor series approximation for e^x
export function taylorExp(x: number, terms: number = 10): number {
  let result = 0
  let factorial = 1
  for (let n = 0; n < terms; n++) {
    if (n > 0) factorial *= n
    result += Math.pow(x, n) / factorial
  }
  return result
}

// Taylor series approximation for sin(x)
export function taylorSin(x: number, terms: number = 10): number {
  let result = 0
  let factorial = 1
  for (let n = 0; n < terms; n++) {
    const power = 2 * n + 1
    if (n === 0) factorial = 1
    else {
      factorial *= (2 * n) * (2 * n + 1)
    }
    result += Math.pow(-1, n) * Math.pow(x, power) / factorial
  }
  return result
}

// Taylor series approximation for cos(x)
export function taylorCos(x: number, terms: number = 10): number {
  let result = 0
  let factorial = 1
  for (let n = 0; n < terms; n++) {
    const power = 2 * n
    if (n === 0) factorial = 1
    else {
      factorial *= (2 * n - 1) * (2 * n)
    }
    result += Math.pow(-1, n) * Math.pow(x, power) / factorial
  }
  return result
}

// Taylor series approximation for ln(1+x)
export function taylorLn(x: number, terms: number = 10): number {
  if (x <= -1 || x > 1) {
    // Use log properties for values outside convergence radius
    if (x > 1) {
      return taylorLn(x / 2, terms) + Math.LN2
    }
    throw new Error('ln approximation requires -1 < x <= 1')
  }
  let result = 0
  for (let n = 1; n <= terms; n++) {
    result += Math.pow(-1, n - 1) * Math.pow(x, n) / n
  }
  return result
}

// Lagrange interpolation polynomial
export function lagrangeInterpolation(
  points: Array<{ x: number; y: number }>,
  x: number
): number {
  let result = 0
  const n = points.length

  for (let i = 0; i < n; i++) {
    let basis = points[i].y
    for (let j = 0; j < n; j++) {
      if (i !== j) {
        basis *= (x - points[j].x) / (points[i].x - points[j].x)
      }
    }
    result += basis
  }

  return result
}

// Newton's divided difference interpolation
export function newtonInterpolation(
  points: Array<{ x: number; y: number }>,
  x: number
): number {
  const n = points.length
  const dividedDiff: number[][] = []

  // Initialize with y values
  for (let i = 0; i < n; i++) {
    dividedDiff[i] = [points[i].y]
  }

  // Compute divided differences
  for (let j = 1; j < n; j++) {
    for (let i = 0; i < n - j; i++) {
      dividedDiff[i][j] =
        (dividedDiff[i + 1][j - 1] - dividedDiff[i][j - 1]) /
        (points[i + j].x - points[i].x)
    }
  }

  // Evaluate polynomial
  let result = dividedDiff[0][0]
  let product = 1

  for (let i = 1; i < n; i++) {
    product *= x - points[i - 1].x
    result += dividedDiff[0][i] * product
  }

  return result
}

// Chebyshev polynomial of the first kind T_n(x)
export function chebyshevT(n: number, x: number): number {
  if (n === 0) return 1
  if (n === 1) return x
  return 2 * x * chebyshevT(n - 1, x) - chebyshevT(n - 2, x)
}

// Chebyshev nodes for interpolation
export function chebyshevNodes(n: number, a: number = -1, b: number = 1): number[] {
  const nodes: number[] = []
  for (let k = 1; k <= n; k++) {
    const theta = (2 * k - 1) * Math.PI / (2 * n)
    const x = Math.cos(theta)
    // Map from [-1, 1] to [a, b]
    nodes.push((b - a) / 2 * x + (b + a) / 2)
  }
  return nodes
}

// ============================================================================
// Numerical Optimization
// ============================================================================

// Golden section search for unimodal functions
export function goldenSectionSearch(
  f: (x: number) => number,
  a: number,
  b: number,
  tol: number = 1e-6,
  maximize: boolean = false
): number {
  const phi = (1 + Math.sqrt(5)) / 2
  const resphi = 2 - phi

  let x1 = a + resphi * (b - a)
  let x2 = b - resphi * (b - a)
  let f1 = f(x1)
  let f2 = f(x2)

  while (Math.abs(b - a) > tol) {
    const condition = maximize ? f1 > f2 : f1 < f2
    if (condition) {
      b = x2
      x2 = x1
      f2 = f1
      x1 = a + resphi * (b - a)
      f1 = f(x1)
    } else {
      a = x1
      x1 = x2
      f1 = f2
      x2 = b - resphi * (b - a)
      f2 = f(x2)
    }
  }

  return (a + b) / 2
}

// Gradient descent
export function gradientDescent(
  f: (x: number[]) => number,
  grad: (x: number[]) => number[],
  x0: number[],
  learningRate: number = 0.01,
  maxIter: number = 1000,
  tol: number = 1e-6
): { x: number[]; value: number; iterations: number } {
  let x = [...x0]
  let iter = 0

  for (; iter < maxIter; iter++) {
    const g = grad(x)
    const gradNorm = Math.sqrt(g.reduce((sum, gi) => sum + gi * gi, 0))

    if (gradNorm < tol) break

    for (let i = 0; i < x.length; i++) {
      x[i] -= learningRate * g[i]
    }
  }

  return { x, value: f(x), iterations: iter }
}

// Newton's method for optimization (single variable)
export function newtonOptimize(
  f: (x: number) => number,
  df: (x: number) => number,
  d2f: (x: number) => number,
  x0: number,
  maxIter: number = 100,
  tol: number = 1e-6
): { x: number; value: number; iterations: number } {
  let x = x0
  let iter = 0

  for (; iter < maxIter; iter++) {
    const derivative = df(x)
    const secondDerivative = d2f(x)

    if (Math.abs(secondDerivative) < 1e-12) break

    const step = derivative / secondDerivative
    x -= step

    if (Math.abs(step) < tol) break
  }

  return { x, value: f(x), iterations: iter }
}

// Nelder-Mead simplex method (simplified 2D version)
export function nelderMead(
  f: (x: number[]) => number,
  x0: number[],
  maxIter: number = 200,
  tol: number = 1e-6
): { x: number[]; value: number; iterations: number } {
  const n = x0.length
  const alpha = 1  // reflection
  const gamma = 2  // expansion
  const rho = 0.5  // contraction
  const sigma = 0.5  // shrink

  // Initialize simplex
  const simplex: number[][] = [x0]
  for (let i = 0; i < n; i++) {
    const point = [...x0]
    point[i] += 1
    simplex.push(point)
  }

  let iter = 0
  for (; iter < maxIter; iter++) {
    // Sort by function value
    simplex.sort((a, b) => f(a) - f(b))

    // Check convergence
    const bestVal = f(simplex[0])
    const worstVal = f(simplex[n])
    if (Math.abs(worstVal - bestVal) < tol) break

    // Centroid of all points except worst
    const centroid: number[] = Array(n).fill(0)
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        centroid[j] += simplex[i][j]
      }
    }
    for (let j = 0; j < n; j++) {
      centroid[j] /= n
    }

    // Reflection
    const reflected: number[] = centroid.map((c, i) =>
      c + alpha * (c - simplex[n][i])
    )

    if (f(reflected) < f(simplex[n - 1]) && f(reflected) >= f(simplex[0])) {
      simplex[n] = reflected
      continue
    }

    // Expansion
    if (f(reflected) < f(simplex[0])) {
      const expanded: number[] = centroid.map((c, i) =>
        c + gamma * (reflected[i] - c)
      )
      simplex[n] = f(expanded) < f(reflected) ? expanded : reflected
      continue
    }

    // Contraction
    const contracted: number[] = centroid.map((c, i) =>
      c + rho * (simplex[n][i] - c)
    )

    if (f(contracted) < f(simplex[n])) {
      simplex[n] = contracted
      continue
    }

    // Shrink
    for (let i = 1; i <= n; i++) {
      for (let j = 0; j < n; j++) {
        simplex[i][j] = simplex[0][j] + sigma * (simplex[i][j] - simplex[0][j])
      }
    }
  }

  return { x: simplex[0], value: f(simplex[0]), iterations: iter }
}

// Simulated annealing
export function simulatedAnnealing(
  f: (x: number[]) => number,
  neighbor: (x: number[]) => number[],
  x0: number[],
  T0: number = 1.0,
  alpha: number = 0.99,
  maxIter: number = 1000
): { x: number[]; value: number } {
  let x = [...x0]
  let currentVal = f(x)
  let best = [...x]
  let bestVal = currentVal
  let T = T0

  for (let i = 0; i < maxIter; i++) {
    const xNew = neighbor(x)
    const newVal = f(xNew)
    const delta = newVal - currentVal

    if (delta < 0 || Math.random() < Math.exp(-delta / T)) {
      x = xNew
      currentVal = newVal

      if (currentVal < bestVal) {
        best = [...x]
        bestVal = currentVal
      }
    }

    T *= alpha
  }

  return { x: best, value: bestVal }
}

// ============================================================================
// Graph Approximation Algorithms
// ============================================================================

// Approximation algorithm for Vertex Cover (greedy)
export function approximateVertexCover(
  edges: Array<[number, number]>
): number[] {
  const cover: Set<number> = new Set()
  const remainingEdges = [...edges]

  while (remainingEdges.length > 0) {
    const [u, v] = remainingEdges.shift()!
    if (!cover.has(u) && !cover.has(v)) {
      cover.add(u)
      cover.add(v)
      // Remove all edges incident to u or v
      for (let i = remainingEdges.length - 1; i >= 0; i--) {
        const [a, b] = remainingEdges[i]
        if (a === u || a === v || b === u || b === v) {
          remainingEdges.splice(i, 1)
        }
      }
    }
  }

  return Array.from(cover)
}

// Approximation algorithm for Set Cover (greedy)
export function approximateSetCover<T>(
  universe: Set<T>,
  sets: Map<number, Set<T>>
): number[] {
  const cover: number[] = []
  const covered = new Set<T>()

  while (covered.size < universe.size) {
    let bestSet = -1
    let bestGain = 0

    for (const [idx, s] of sets) {
      if (cover.includes(idx)) continue

      let gain = 0
      for (const elem of s) {
        if (!covered.has(elem)) gain++
      }

      if (gain > bestGain) {
        bestGain = gain
        bestSet = idx
      }
    }

    if (bestSet === -1 || bestGain === 0) break

    cover.push(bestSet)
    for (const elem of sets.get(bestSet)!) {
      covered.add(elem)
    }
  }

  return cover
}

// 2-approximation for Metric TSP (MST-based)
export function approximateTSP(
  distances: Map<string, Map<string, number>>,
  cities: string[]
): { tour: string[]; cost: number } {
  // Kruskal's MST (simplified)
  const edges: Array<{ u: string; v: string; w: number }> = []
  for (let i = 0; i < cities.length; i++) {
    for (let j = i + 1; j < cities.length; j++) {
      edges.push({
        u: cities[i],
        v: cities[j],
        w: distances.get(cities[i])?.get(cities[j]) || 0
      })
    }
  }

  edges.sort((a, b) => a.w - b.w)

  // Union-Find for Kruskal
  const parent = new Map<string, string>()
  const rank = new Map<string, number>()

  for (const city of cities) {
    parent.set(city, city)
    rank.set(city, 0)
  }

  function find(x: string): string {
    if (parent.get(x) !== x) {
      parent.set(x, find(parent.get(x)!))
    }
    return parent.get(x)!
  }

  function union(x: string, y: string): boolean {
    const px = find(x)
    const py = find(y)
    if (px === py) return false

    const rx = rank.get(px)!
    const ry = rank.get(py)!

    if (rx < ry) parent.set(px, py)
    else if (rx > ry) parent.set(py, px)
    else {
      parent.set(py, px)
      rank.set(px, rx + 1)
    }
    return true
  }

  // Build MST adjacency list
  const mst = new Map<string, string[]>()
  for (const city of cities) {
    mst.set(city, [])
  }

  for (const edge of edges) {
    if (union(edge.u, edge.v)) {
      mst.get(edge.u)!.push(edge.v)
      mst.get(edge.v)!.push(edge.u)
    }
  }

  // DFS preorder for Hamiltonian path approximation
  const visited = new Set<string>()
  const tour: string[] = []

  function dfs(city: string) {
    visited.add(city)
    tour.push(city)
    for (const neighbor of mst.get(city) || []) {
      if (!visited.has(neighbor)) {
        dfs(neighbor)
      }
    }
  }

  dfs(cities[0])

  // Calculate tour cost
  let cost = 0
  for (let i = 0; i < tour.length; i++) {
    const from = tour[i]
    const to = tour[(i + 1) % tour.length]
    cost += distances.get(from)?.get(to) || 0
  }

  return { tour, cost }
}

// ============================================================================
// Scheduling Approximation
// ============================================================================

// 2-approximation for makespan scheduling (LPT - Longest Processing Time first)
export function approximateMakespan(
  jobs: number[],  // processing times
  m: number        // number of machines
): { makespan: number; assignment: number[][] } {
  // Sort jobs in decreasing order
  const sortedJobs = jobs
    .map((time, idx) => ({ time, idx }))
    .sort((a, b) => b.time - a.time)

  // Machine loads
  const loads = Array(m).fill(0)
  const assignment: number[][] = Array(m).fill(null).map(() => [])

  // Assign each job to least loaded machine
  for (const { time, idx } of sortedJobs) {
    let minLoad = Infinity
    let minMachine = 0

    for (let i = 0; i < m; i++) {
      if (loads[i] < minLoad) {
        minLoad = loads[i]
        minMachine = i
      }
    }

    loads[minMachine] += time
    assignment[minMachine].push(idx)
  }

  return {
    makespan: Math.max(...loads),
    assignment
  }
}

// ============================================================================
// Knapsack Approximation
// ============================================================================

// FPTAS for 0/1 knapsack (polynomial time approximation scheme)
export function approximateKnapsack(
  weights: number[],
  values: number[],
  capacity: number,
  epsilon: number = 0.1
): { maxValue: number; items: number[] } {
  const n = weights.length
  if (n === 0) return { maxValue: 0, items: [] }

  // Find maximum value
  const V = Math.max(...values)

  // Scale factor
  const K = Math.max(1, Math.floor((epsilon * V) / n))

  // Scaled dynamic programming
  const scaledValues = values.map(v => Math.floor(v / K))
  const maxScaledValue = scaledValues.reduce((a, b) => a + b, 0)

  // dp[i] = minimum weight to achieve value i
  const dp: number[] = Array(maxScaledValue + 1).fill(Infinity)
  const choice: number[][] = Array(maxScaledValue + 1).fill(null).map(() => [])

  dp[0] = 0

  for (let item = 0; item < n; item++) {
    const v = scaledValues[item]
    const w = weights[item]

    for (let j = maxScaledValue; j >= v; j--) {
      if (dp[j - v] + w < dp[j] && dp[j - v] !== Infinity) {
        dp[j] = dp[j - v] + w
        choice[j] = [...choice[j - v], item]
      }
    }
  }

  // Find best achievable value within capacity
  let bestValue = 0
  let bestItems: number[] = []

  for (let v = maxScaledValue; v >= 0; v--) {
    if (dp[v] <= capacity && v * K > bestValue) {
      bestValue = v * K
      bestItems = choice[v]
      break
    }
  }

  return { maxValue: bestValue, items: bestItems }
}

// ============================================================================
// Numerical Integration
// ============================================================================

// Simpson's rule for numerical integration
export function simpsonsRule(
  f: (x: number) => number,
  a: number,
  b: number,
  n: number = 100  // must be even
): number {
  if (n % 2 !== 0) n++
  const h = (b - a) / n

  let sum = f(a) + f(b)

  for (let i = 1; i < n; i++) {
    const x = a + i * h
    sum += (i % 2 === 0 ? 2 : 4) * f(x)
  }

  return (h / 3) * sum
}

// Gaussian quadrature (3-point)
export function gaussianQuadrature(
  f: (x: number) => number,
  a: number,
  b: number
): number {
  // 3-point Gauss-Legendre nodes and weights
  const nodes = [0, -Math.sqrt(3/5), Math.sqrt(3/5)]
  const weights = [8/9, 5/9, 5/9]

  // Transform from [-1, 1] to [a, b]
  const scale = (b - a) / 2
  const shift = (a + b) / 2

  let sum = 0
  for (let i = 0; i < nodes.length; i++) {
    const x = scale * nodes[i] + shift
    sum += weights[i] * f(x)
  }

  return scale * sum
}

// ============================================================================
// Root Finding
// ============================================================================

// Bisection method
export function bisection(
  f: (x: number) => number,
  a: number,
  b: number,
  tol: number = 1e-6,
  maxIter: number = 100
): { root: number; iterations: number } {
  let iterations = 0

  while (b - a > tol && iterations < maxIter) {
    const c = (a + b) / 2
    const fc = f(c)

    if (fc === 0) {
      return { root: c, iterations }
    }

    if (f(a) * fc < 0) {
      b = c
    } else {
      a = c
    }
    iterations++
  }

  return { root: (a + b) / 2, iterations }
}

// Secant method
export function secantMethod(
  f: (x: number) => number,
  x0: number,
  x1: number,
  tol: number = 1e-6,
  maxIter: number = 100
): { root: number; iterations: number } {
  let x_prev = x0
  let x_curr = x1
  let iterations = 0

  for (; iterations < maxIter; iterations++) {
    const f_prev = f(x_prev)
    const f_curr = f(x_curr)

    if (Math.abs(f_curr) < tol) {
      return { root: x_curr, iterations }
    }

    const x_next = x_curr - f_curr * (x_curr - x_prev) / (f_curr - f_prev)
    x_prev = x_curr
    x_curr = x_next
  }

  return { root: x_curr, iterations }
}

// ============================================================================
// Theorems / Verification Functions
// ============================================================================

export function taylorExpAccuracy(x: number, tolerance: number = 0.01): boolean {
  const approx = taylorExp(x, 15)
  const exact = Math.exp(x)
  return Math.abs(approx - exact) < tolerance
}

export function taylorSinAccuracy(x: number, tolerance: number = 0.01): boolean {
  const approx = taylorSin(x, 10)
  const exact = Math.sin(x)
  return Math.abs(approx - exact) < tolerance
}

export function taylorCosAccuracy(x: number, tolerance: number = 0.01): boolean {
  const approx = taylorCos(x, 10)
  const exact = Math.cos(x)
  return Math.abs(approx - exact) < tolerance
}

export function lagrangeInterpolationExact(
  points: Array<{ x: number; y: number }>
): boolean {
  // Polynomial should pass exactly through all points
  for (const p of points) {
    const interp = lagrangeInterpolation(points, p.x)
    if (Math.abs(interp - p.y) > 1e-10) return false
  }
  return true
}

export function newtonInterpolationExact(
  points: Array<{ x: number; y: number }>
): boolean {
  for (const p of points) {
    const interp = newtonInterpolation(points, p.x)
    if (Math.abs(interp - p.y) > 1e-10) return false
  }
  return true
}

export function chebyshevTProperty(n: number): boolean {
  // T_n(1) = 1 for all n
  // T_n(-1) = (-1)^n for all n
  const t1 = chebyshevT(n, 1)
  const tneg1 = chebyshevT(n, -1)
  return Math.abs(t1 - 1) < 1e-10 &&
         Math.abs(tneg1 - Math.pow(-1, n)) < 1e-10
}

export function goldenSectionConverges(): boolean {
  // Find minimum of x^2
  const result = goldenSectionSearch(x => x * x, -2, 2)
  return Math.abs(result) < 1e-4
}

export function gradientDescentConverges(): boolean {
  // Minimize (x-3)^2 + (y+2)^2
  const f = (x: number[]) => Math.pow(x[0] - 3, 2) + Math.pow(x[1] + 2, 2)
  const grad = (x: number[]) => [2 * (x[0] - 3), 2 * (x[1] + 2)]

  const result = gradientDescent(f, grad, [0, 0], 0.1)
  return Math.abs(result.x[0] - 3) < 0.1 && Math.abs(result.x[1] + 2) < 0.1
}

export function vertexCoverApproximation(
  edges: Array<[number, number]>
): boolean {
  const cover = approximateVertexCover(edges)
  const coverSet = new Set(cover)

  // Check that every edge has at least one endpoint in cover
  for (const [u, v] of edges) {
    if (!coverSet.has(u) && !coverSet.has(v)) {
      return false
    }
  }
  return true
}

export function makespanApproximation(jobs: number[], m: number): boolean {
  const result = approximateMakespan(jobs, m)

  // Lower bound on optimal makespan
  const totalWork = jobs.reduce((a, b) => a + b, 0)
  const maxJob = Math.max(...jobs)
  const lowerBound = Math.max(totalWork / m, maxJob)

  // LPT is a 4/3 - 1/(3m) approximation
  const approxRatio = result.makespan / lowerBound
  return approxRatio <= 4/3 + 0.1  // Allow small tolerance
}

export function simpsonsRuleAccuracy(): boolean {
  // Integrate x^2 from 0 to 1, should be 1/3
  const result = simpsonsRule(x => x * x, 0, 1, 100)
  return Math.abs(result - 1/3) < 1e-6
}

export function gaussianQuadratureAccuracy(): boolean {
  // Integrate x^3 from 0 to 1, should be 1/4
  const result = gaussianQuadrature(x => x * x * x, 0, 1)
  return Math.abs(result - 0.25) < 0.01
}

export function bisectionFindsRoot(): boolean {
  // Find root of x^2 - 4 = 0, should be 2
  const result = bisection(x => x * x - 4, 0, 3)
  return Math.abs(result.root - 2) < 1e-5
}

export function secantMethodFindsRoot(): boolean {
  const result = secantMethod(x => x * x - 4, 0, 3)
  return Math.abs(result.root - 2) < 1e-5
}

export function knapsackApproximationValid(): boolean {
  const weights = [2, 3, 4, 5]
  const values = [3, 4, 5, 6]
  const capacity = 5

  const result = approximateKnapsack(weights, values, capacity, 0.5)

  // Check validity
  let totalWeight = 0
  let totalValue = 0
  for (const idx of result.items) {
    totalWeight += weights[idx]
    totalValue += values[idx]
  }

  return totalWeight <= capacity && totalValue === result.maxValue
}

export function runApproximationAlgorithmsTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'taylor_exp_accuracy', result: taylorExpAccuracy(1) },
    { name: 'taylor_sin_accuracy', result: taylorSinAccuracy(0.5) },
    { name: 'taylor_cos_accuracy', result: taylorCosAccuracy(0.5) },
    { name: 'lagrange_interpolation_exact', result: lagrangeInterpolationExact([
      { x: 0, y: 1 },
      { x: 1, y: 2 },
      { x: 2, y: 5 }
    ])},
    { name: 'newton_interpolation_exact', result: newtonInterpolationExact([
      { x: 0, y: 1 },
      { x: 1, y: 3 },
      { x: 3, y: 9 }
    ])},
    { name: 'chebyshev_T_property', result: chebyshevTProperty(5) },
    { name: 'golden_section_converges', result: goldenSectionConverges() },
    { name: 'gradient_descent_converges', result: gradientDescentConverges() },
    { name: 'vertex_cover_valid', result: vertexCoverApproximation([[0, 1], [1, 2], [2, 3]]) },
    { name: 'makespan_approximation', result: makespanApproximation([3, 2, 4, 1, 3], 3) },
    { name: 'simpsons_rule_accuracy', result: simpsonsRuleAccuracy() },
    { name: 'gaussian_quadrature_accuracy', result: gaussianQuadratureAccuracy() },
    { name: 'bisection_finds_root', result: bisectionFindsRoot() },
    { name: 'secant_method_finds_root', result: secantMethodFindsRoot() },
    { name: 'knapsack_approximation_valid', result: knapsackApproximationValid() },
  ]
}
