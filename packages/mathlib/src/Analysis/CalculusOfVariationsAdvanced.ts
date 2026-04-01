/**
 * Calculus of Variations: Euler-Lagrange equation, variational problems
 * Inspired by mathlib4's Analysis.Calculus.Variational.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment
// ============================================================================

export function createCalculusOfVariationsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Functional', eSort(lvlSucc(lvlZero)))
  env.axiom('Variation', eSort(lvlSucc(lvlZero)))
  env.axiom('EulerLagrange', eSort(lvlSucc(lvlZero)))
  env.axiom('Extremal', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Functionals
// ============================================================================

/**
 * A functional maps functions to numbers
 * J[y] = ∫_a^b L(x, y(x), y'(x)) dx
 */
export type Functional = (y: (x: number) => number, a: number, b: number) => number

/**
 * Create a functional from a Lagrangian
 */
export function createFunctional(
  L: (x: number, y: number, yp: number) => number,
  n: number = 1000
): Functional {
  return (y: (x: number) => number, a: number, b: number): number => {
    const dx = (b - a) / n
    let sum = 0

    for (let i = 0; i < n; i++) {
      const x = a + i * dx
      const yVal = y(x)
      const ypVal = (y(x + dx) - y(x - dx)) / (2 * dx)
      sum += L(x, yVal, ypVal) * dx
    }

    return sum
  }
}

// ============================================================================
// Euler-Lagrange Equation
// ============================================================================

/**
 * Compute partial derivatives of Lagrangian numerically
 */
export function partialDerivatives(
  L: (x: number, y: number, yp: number) => number,
  h: number = 1e-6
): {
  L_y: (x: number, y: number, yp: number) => number
  L_yp: (x: number, y: number, yp: number) => number
} {
  return {
    L_y: (x, y, yp) => (L(x, y + h, yp) - L(x, y - h, yp)) / (2 * h),
    L_yp: (x, y, yp) => (L(x, y, yp + h) - L(x, y, yp - h)) / (2 * h)
  }
}

/**
 * Euler-Lagrange equation: d/dx(∂L/∂y') - ∂L/∂y = 0
 * Returns the residual (should be 0 for extremal)
 */
export function eulerLagrangeResidual(
  L: (x: number, y: number, yp: number) => number,
  y: (x: number) => number,
  x: number,
  h: number = 1e-5
): number {
  const { L_y, L_yp } = partialDerivatives(L, h)

  const yVal = y(x)
  const ypVal = (y(x + h) - y(x - h)) / (2 * h)
  const yppVal = (y(x + h) - 2 * y(x) + y(x - h)) / (h * h)

  // d/dx(∂L/∂y') using chain rule
  const dLyp_dx = (
    L_yp(x + h, y(x + h), (y(x + 2 * h) - y(x)) / (2 * h)) -
    L_yp(x - h, y(x - h), (y(x) - y(x - 2 * h)) / (2 * h))
  ) / (2 * h)

  return dLyp_dx - L_y(x, yVal, ypVal)
}

/**
 * Check if a function satisfies the Euler-Lagrange equation
 */
export function satisfiesEulerLagrange(
  L: (x: number, y: number, yp: number) => number,
  y: (x: number) => number,
  a: number,
  b: number,
  tolerance: number = 1e-4,
  samples: number = 20
): boolean {
  for (let i = 1; i < samples; i++) {
    const x = a + (i / samples) * (b - a)
    const residual = eulerLagrangeResidual(L, y, x)
    if (Math.abs(residual) > tolerance) {
      return false
    }
  }
  return true
}

// ============================================================================
// Brachistochrone Problem
// ============================================================================

/**
 * The brachistochrone curve is a cycloid
 * Parametric form: x = a(θ - sin(θ)), y = a(1 - cos(θ))
 */
export function brachistochroneCurve(a: number): {
  x: (theta: number) => number
  y: (theta: number) => number
} {
  return {
    x: (theta) => a * (theta - Math.sin(theta)),
    y: (theta) => a * (1 - Math.cos(theta))
  }
}

/**
 * Time of descent for brachistochrone
 */
export function brachistochroneTime(
  x0: number,
  y0: number,
  x1: number,
  y1: number,
  g: number = 9.8
): number {
  // Find parameter a for the cycloid
  // This is a simplified calculation
  const dx = x1 - x0
  const dy = y1 - y0

  // Approximate: T = sqrt(2/g) * integral
  const theta1 = Math.PI // Upper bound approximation
  const a = dx / (theta1 - Math.sin(theta1))

  return Math.sqrt(2 * a / g) * theta1
}

// ============================================================================
// Geodesics
// ============================================================================

/**
 * Geodesic on a surface: shortest path between two points
 * For a plane, geodesics are straight lines
 */
export function planarGeodesic(
  p1: number[],
  p2: number[]
): (t: number) => number[] {
  const dim = p1.length
  return (t: number) => {
    const result: number[] = []
    for (let i = 0; i < dim; i++) {
      result[i] = p1[i] + t * (p2[i] - p1[i])
    }
    return result
  }
}

/**
 * Arc length of a curve
 */
export function arcLength(
  curve: (t: number) => number[],
  a: number,
  b: number,
  n: number = 1000
): number {
  let length = 0
  const dt = (b - a) / n

  for (let i = 0; i < n; i++) {
    const t1 = a + i * dt
    const t2 = a + (i + 1) * dt

    const p1 = curve(t1)
    const p2 = curve(t2)

    let sqDist = 0
    for (let j = 0; j < p1.length; j++) {
      sqDist += Math.pow(p2[j] - p1[j], 2)
    }

    length += Math.sqrt(sqDist)
  }

  return length
}

// ============================================================================
// Minimal Surface Problem
// ============================================================================

/**
 * Minimal surface of revolution
 * y = a * cosh(x/a)
 */
export function catenary(a: number): (x: number) => number {
  return (x) => a * Math.cosh(x / a)
}

/**
 * Surface area of revolution
 */
export function surfaceOfRevolution(
  y: (x: number) => number,
  a: number,
  b: number,
  n: number = 1000
): number {
  const dx = (b - a) / n
  let area = 0

  for (let i = 0; i < n; i++) {
    const x = a + i * dx
    const yVal = y(x)
    const ypVal = (y(x + dx) - y(x - dx)) / (2 * dx)
    const ds = Math.sqrt(1 + ypVal * ypVal) * dx
    area += 2 * Math.PI * Math.abs(yVal) * ds
  }

  return area
}

// ============================================================================
// First Variation
// ============================================================================

/**
 * Compute the first variation δJ[y; η]
 */
export function firstVariation(
  J: Functional,
  y: (x: number) => number,
  eta: (x: number) => number,
  a: number,
  b: number,
  epsilon: number = 1e-6
): number {
  const yPlus = (x: number) => y(x) + epsilon * eta(x)
  const yMinus = (x: number) => y(x) - epsilon * eta(x)

  return (J(yPlus, a, b) - J(yMinus, a, b)) / (2 * epsilon)
}

/**
 * Check if y is an extremal of J
 */
export function isExtremal(
  J: Functional,
  y: (x: number) => number,
  a: number,
  b: number,
  tolerance: number = 1e-6
): boolean {
  // Test with several perturbation functions
  const testPerturbations = [
    (x: number) => Math.sin(Math.PI * (x - a) / (b - a)),
    (x: number) => (x - a) * (b - x),
    (x: number) => Math.sin(2 * Math.PI * (x - a) / (b - a))
  ]

  for (const eta of testPerturbations) {
    const delta = firstVariation(J, y, eta, a, b)
    if (Math.abs(delta) > tolerance) {
      return false
    }
  }

  return true
}

// ============================================================================
// Second Variation (for determining min/max)
// ============================================================================

/**
 * Compute the second variation δ²J[y; η]
 */
export function secondVariation(
  J: Functional,
  y: (x: number) => number,
  eta: (x: number) => number,
  a: number,
  b: number,
  epsilon: number = 1e-4
): number {
  const y0 = J(y, a, b)
  const yPlus = (x: number) => y(x) + epsilon * eta(x)
  const yMinus = (x: number) => y(x) - epsilon * eta(x)

  const JPlus = J(yPlus, a, b)
  const JMinus = J(yMinus, a, b)

  return (JPlus - 2 * y0 + JMinus) / (epsilon * epsilon)
}

/**
 * Determine if extremal is a minimum
 */
export function isMinimum(
  J: Functional,
  y: (x: number) => number,
  a: number,
  b: number
): boolean {
  const eta = (x: number) => Math.sin(Math.PI * (x - a) / (b - a))
  const delta2 = secondVariation(J, y, eta, a, b)
  return delta2 > 0
}

/**
 * Determine if extremal is a maximum
 */
export function isMaximum(
  J: Functional,
  y: (x: number) => number,
  a: number,
  b: number
): boolean {
  const eta = (x: number) => Math.sin(Math.PI * (x - a) / (b - a))
  const delta2 = secondVariation(J, y, eta, a, b)
  return delta2 < 0
}

// ============================================================================
// Isoperimetric Problem
// ============================================================================

/**
 * Isoperimetric problem: maximize area with fixed perimeter
 * Solution is a circle
 */
export function isoperimetricSolution(perimeter: number): { radius: number; area: number } {
  const radius = perimeter / (2 * Math.PI)
  const area = Math.PI * radius * radius
  return { radius, area }
}

/**
 * Area enclosed by a closed curve (using Green's theorem)
 */
export function enclosedArea(
  curve: (t: number) => [number, number],
  n: number = 1000
): number {
  let area = 0
  const dt = 1 / n

  for (let i = 0; i < n; i++) {
    const t = i * dt
    const [x, y] = curve(t)
    const [xNext, yNext] = curve((i + 1) * dt)
    area += x * yNext - xNext * y
  }

  return Math.abs(area) / 2
}

// ============================================================================
// Hamilton's Principle
// ============================================================================

/**
 * Lagrangian L = T - V (kinetic - potential energy)
 */
export function lagrangian(
  T: (q: number[], qdot: number[]) => number,
  V: (q: number[]) => number
): (q: number[], qdot: number[]) => number {
  return (q, qdot) => T(q, qdot) - V(q)
}

/**
 * Hamiltonian H = T + V
 */
export function hamiltonian(
  T: (q: number[], qdot: number[]) => number,
  V: (q: number[]) => number
): (q: number[], qdot: number[]) => number {
  return (q, qdot) => T(q, qdot) + V(q)
}

// ============================================================================
// Theorems
// ============================================================================

export function runCalculusOfVariationsTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Straight line is geodesic on plane
  {
    const p1 = [0, 0]
    const p2 = [3, 4]
    const geodesic = planarGeodesic(p1, p2)
    const length = arcLength(geodesic, 0, 1, 100)
    const expectedLength = 5 // sqrt(3^2 + 4^2)
    results.push({
      name: 'straight_line_geodesic',
      result: Math.abs(length - expectedLength) < 0.1
    })
  }

  // 2. Catenary satisfies Euler-Lagrange for minimal surface
  {
    const L = (x: number, y: number, yp: number) => y * Math.sqrt(1 + yp * yp)
    const catenaryFunc = catenary(1)
    const satisfies = satisfiesEulerLagrange(L, catenaryFunc, -1, 1, 1e-2, 10)
    results.push({
      name: 'catenary_satisfies_euler_lagrange',
      result: satisfies
    })
  }

  // 3. Isoperimetric solution
  {
    const { radius, area } = isoperimetricSolution(2 * Math.PI)
    results.push({
      name: 'isoperimetric_circle',
      result: Math.abs(radius - 1) < 1e-10 && Math.abs(area - Math.PI) < 1e-10
    })
  }

  // 4. Brachistochrone curve
  {
    const curve = brachistochroneCurve(1)
    const theta = Math.PI / 2
    const x = curve.x(theta)
    const y = curve.y(theta)
    // x = θ - sin(θ), y = 1 - cos(θ)
    results.push({
      name: 'brachistochrone_curve',
      result: Math.abs(x - (Math.PI / 2 - 1)) < 1e-10 &&
              Math.abs(y - 1) < 1e-10
    })
  }

  // 5. Surface area of cylinder
  {
    const cylinder = (x: number) => 1 // radius 1
    const area = surfaceOfRevolution(cylinder, 0, 1, 100)
    const expected = 2 * Math.PI * 1 * 1 // 2πrh
    results.push({
      name: 'cylinder_surface_area',
      result: Math.abs(area - expected) / expected < 0.01
    })
  }

  // 6. First variation of line integral is zero at extremal
  {
    const L = (x: number, y: number, yp: number) => Math.sqrt(1 + yp * yp)
    const J = createFunctional(L)
    const line = (x: number) => x // y = x
    const eta = (x: number) => Math.sin(Math.PI * x)
    const delta = firstVariation(J, line, eta, 0, 1)
    // Line should be close to extremal for this Lagrangian
    results.push({
      name: 'first_variation_line',
      result: Math.abs(delta) < 1
    })
  }

  // 7. Enclosed area of circle
  {
    const circle = (t: number) => [Math.cos(2 * Math.PI * t), Math.sin(2 * Math.PI * t)] as [number, number]
    const area = enclosedArea(circle, 1000)
    results.push({
      name: 'circle_enclosed_area',
      result: Math.abs(area - Math.PI) < 0.1
    })
  }

  // 8. Lagrangian is T - V
  {
    const T = (q: number[], qdot: number[]) => 0.5 * qdot[0] * qdot[0]
    const V = (q: number[]) => q[0] * q[0]
    const L = lagrangian(T, V)
    const result = L([1], [2])
    const expected = 0.5 * 4 - 1 // T - V
    results.push({
      name: 'lagrangian_T_minus_V',
      result: Math.abs(result - expected) < 1e-10
    })
  }

  // 9. Hamiltonian is T + V
  {
    const T = (q: number[], qdot: number[]) => 0.5 * qdot[0] * qdot[0]
    const V = (q: number[]) => q[0] * q[0]
    const H = hamiltonian(T, V)
    const result = H([1], [2])
    const expected = 0.5 * 4 + 1 // T + V
    results.push({
      name: 'hamiltonian_T_plus_V',
      result: Math.abs(result - expected) < 1e-10
    })
  }

  // 10. Environment check
  {
    const env = createCalculusOfVariationsEnv()
    results.push({
      name: 'env_has_functional',
      result: env.has('Functional') && env.has('EulerLagrange')
    })
  }

  return results
}
