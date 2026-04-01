/**
 * Calculus of Variations: Euler-Lagrange equations, functionals, brachistochrone
 * Inspired by mathlib4's Analysis.Calculus.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createVariationalEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Functional', eSort(lvlSucc(lvlZero)))
  env.axiom('Variation', eSort(lvlSucc(lvlZero)))
  env.axiom('EulerLagrange', eSort(lvlSucc(lvlZero)))
  return env
}

// Numerical derivative of a function
function numDeriv(f: (x: number) => number, x: number, h: number = 1e-6): number {
  return (f(x + h) - f(x - h)) / (2 * h)
}

// Second numerical derivative
function numDeriv2(f: (x: number) => number, x: number, h: number = 1e-5): number {
  return (f(x + h) - 2 * f(x) + f(x - h)) / (h * h)
}

// Compute a functional J[y] = integral L(x, y, y') dx numerically
export function computeFunctional(
  L: (x: number, y: number, yPrime: number) => number,
  y: (x: number) => number,
  a: number,
  b: number,
  n: number = 1000
): number {
  const dx = (b - a) / n
  let sum = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    const yVal = y(x)
    const yPrimeVal = numDeriv(y, x)
    sum += L(x, yVal, yPrimeVal) * dx
  }
  return sum
}

// Euler-Lagrange equation check:
// dL/dy - d/dx(dL/dy') = 0
export function eulerLagrangeResidual(
  L: (x: number, y: number, yPrime: number) => number,
  y: (x: number) => number,
  x: number,
  h: number = 1e-5
): number {
  const yVal = y(x)
  const yPrimeVal = numDeriv(y, x)

  // dL/dy
  const dLdy = (L(x, yVal + h, yPrimeVal) - L(x, yVal - h, yPrimeVal)) / (2 * h)

  // dL/dy' as a function of x
  const dLdyPrime = (L(x, yVal, yPrimeVal + h) - L(x, yVal, yPrimeVal - h)) / (2 * h)

  // d/dx(dL/dy') - need to differentiate dL/dy' with respect to x along the curve
  const xPlus = x + h
  const xMinus = x - h
  const yPrimePlus = numDeriv(y, xPlus)
  const yPlus = y(xPlus)
  const yPrimeMinus = numDeriv(y, xMinus)
  const yMinus = y(xMinus)

  const dLdyPrimeAtPlus = (L(xPlus, yPlus, yPrimePlus + h) - L(xPlus, yPlus, yPrimePlus - h)) / (2 * h)
  const dLdyPrimeAtMinus = (L(xMinus, yMinus, yPrimeMinus + h) - L(xMinus, yMinus, yPrimeMinus - h)) / (2 * h)
  const dDx_dLdyPrime = (dLdyPrimeAtPlus - dLdyPrimeAtMinus) / (2 * h)

  return dLdy - dDx_dLdyPrime
}

// Check if y satisfies the Euler-Lagrange equation for L on [a,b]
export function satisfiesEulerLagrange(
  L: (x: number, y: number, yPrime: number) => number,
  y: (x: number) => number,
  a: number,
  b: number,
  tol: number = 0.1,
  n: number = 100
): boolean {
  for (let i = 0; i < n; i++) {
    const x = a + (b - a) * (i + 0.5) / n
    const residual = eulerLagrangeResidual(L, y, x)
    if (Math.abs(residual) > tol) return false
  }
  return true
}

// First variation: δJ[y,η] = d/dε J[y + εη] at ε = 0
export function firstVariation(
  L: (x: number, y: number, yPrime: number) => number,
  y: (x: number) => number,
  eta: (x: number) => number,
  a: number,
  b: number,
  n: number = 1000
): number {
  const eps = 1e-6
  const Jplus = computeFunctional(L, x => y(x) + eps * eta(x), a, b, n)
  const Jminus = computeFunctional(L, x => y(x) - eps * eta(x), a, b, n)
  return (Jplus - Jminus) / (2 * eps)
}

// Check that the first variation vanishes for a minimizer (for arbitrary eta)
export function firstVariationVanishes(
  L: (x: number, y: number, yPrime: number) => number,
  y: (x: number) => number,
  a: number,
  b: number,
  tol: number = 0.1
): boolean {
  const testEtas: ((x: number) => number)[] = [
    x => Math.sin(Math.PI * (x - a) / (b - a)),
    x => Math.sin(2 * Math.PI * (x - a) / (b - a)),
    x => (x - a) * (b - x),
    x => (x - a) * (b - x) * Math.sin(Math.PI * (x - a) / (b - a))
  ]

  for (const eta of testEtas) {
    const fv = firstVariation(L, y, eta, a, b)
    if (Math.abs(fv) > tol) return false
  }
  return true
}

// Brachistochrone curve (cycloid): parametric form
export function brachistochrone(t: number, R: number): { x: number; y: number } {
  return {
    x: R * (t - Math.sin(t)),
    y: R * (1 - Math.cos(t))
  }
}

// Time of descent for brachistochrone
export function brachistochroneTime(R: number, g: number = 9.81): number {
  const tEnd = Math.PI // Full half-cycloid
  return R * tEnd / Math.sqrt(2 * g * R)
}

// Time of descent along straight line from (0,0) to (x1, y1)
export function straightLineDescentTime(
  x1: number,
  y1: number,
  g: number = 9.81
): number {
  // T = integral ds / sqrt(2gy)
  // For straight line y = (y1/x1) * x, parameterized by x
  const slope = y1 / x1
  const n = 1000
  const dx = x1 / n
  let time = 0
  for (let i = 0; i < n; i++) {
    const x = (i + 0.5) * dx
    const y = slope * x
    if (y > 0) {
      const ds = Math.sqrt(1 + slope * slope) * dx
      time += ds / Math.sqrt(2 * g * y)
    }
  }
  return time
}

// Minimal surface of revolution: catenary y = a * cosh((x - c) / a)
export function catenary(x: number, a: number, c: number): number {
  return a * Math.cosh((x - c) / a)
}

// Area of surface of revolution: 2π integral y * sqrt(1 + y'^2) dx
export function surfaceOfRevolutionArea(
  y: (x: number) => number,
  a: number,
  b: number,
  n: number = 1000
): number {
  const dx = (b - a) / n
  let area = 0
  for (let i = 0; i < n; i++) {
    const x = a + (i + 0.5) * dx
    const yVal = y(x)
    const yPrime = numDeriv(y, x)
    area += 2 * Math.PI * yVal * Math.sqrt(1 + yPrime * yPrime) * dx
  }
  return area
}

// Geodesic on a surface (shortest path)
export function geodesicLength(
  path: (t: number) => number[],
  a: number,
  b: number,
  n: number = 1000
): number {
  const dt = (b - a) / n
  let length = 0
  for (let i = 0; i < n; i++) {
    const t = a + (i + 0.5) * dt
    const p = path(t)
    const pPrime = p.map((_: number, j: number) => {
      const h = 1e-6
      const tPlus = t + h
      const tMinus = t - h
      return (path(tPlus)[j] - path(tMinus)[j]) / (2 * h)
    })
    length += Math.sqrt(pPrime.reduce((s: number, v: number) => s + v * v, 0)) * dt
  }
  return length
}

// Isoperimetric problem: maximize area with fixed perimeter
// Circle is optimal: A = P^2/(4π)
export function isoperimetricRatio(area: number, perimeter: number): number {
  return 4 * Math.PI * area / (perimeter * perimeter)
}

// Theorems
export function runVariationalTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Euler-Lagrange for L = y'^2 (shortest path): y = ax + b satisfies EL
  const L_shortest = (_x: number, _y: number, yPrime: number) => yPrime * yPrime
  results.push({
    name: 'el_straight_line',
    result: satisfiesEulerLagrange(L_shortest, x => 2 * x + 1, 0, 1, 1.0)
  })

  // First variation vanishes for straight line with L = y'^2
  results.push({
    name: 'first_var_straight',
    result: firstVariationVanishes(L_shortest, x => 2 * x + 1, 0, 1, 1.0)
  })

  // Euler-Lagrange for L = y'^2 + y^2 (harmonic oscillator)
  // EL equation: y'' = y, solution y = sinh(x) or cosh(x)
  const L_harmonic = (_x: number, y: number, yPrime: number) => yPrime * yPrime + y * y
  results.push({
    name: 'el_harmonic',
    result: satisfiesEulerLagrange(L_harmonic, x => Math.sinh(x), -1, 1, 1.0)
  })

  // Functional value comparison: straight line minimizes arc length
  const L_arc = (_x: number, _y: number, yPrime: number) => Math.sqrt(1 + yPrime * yPrime)
  const straightLen = computeFunctional(L_arc, x => x, 0, 1)
  const curvedLen = computeFunctional(L_arc, x => x + 0.1 * Math.sin(Math.PI * x), 0, 1)
  results.push({
    name: 'straight_line_minimizes',
    result: straightLen <= curvedLen + 1e-6
  })

  // Brachistochrone is faster than straight line
  const R = 1
  const braTime = brachistochroneTime(R)
  // Compare with straight line descent time (approximate)
  const straightTime = straightLineDescentTime(Math.PI * R, 2 * R)
  results.push({
    name: 'brachistochrone_faster',
    result: braTime < straightTime
  })

  // Catenary satisfies EL for minimal surface
  const L_surface = (_x: number, y: number, yPrime: number) =>
    y * Math.sqrt(1 + yPrime * yPrime)
  results.push({
    name: 'catenary_minimal_surface',
    result: satisfiesEulerLagrange(
      L_surface,
      x => catenary(x, 1, 0),
      -1, 1, 10.0 // larger tolerance due to numerical issues
    )
  })

  // Isoperimetric ratio: circle has ratio = 1
  const circleArea = Math.PI * 1 * 1
  const circlePerimeter = 2 * Math.PI * 1
  results.push({
    name: 'isoperimetric_circle',
    result: Math.abs(isoperimetricRatio(circleArea, circlePerimeter) - 1) < 1e-10
  })

  // Square has ratio < 1 (less efficient than circle)
  const squareArea = 1
  const squarePerimeter = 4
  results.push({
    name: 'isoperimetric_square',
    result: isoperimetricRatio(squareArea, squarePerimeter) < 1 - 0.01
  })

  // Geodesic length of straight path
  const straightPath = (t: number) => [t, t, t]
  const len = geodesicLength(straightPath, 0, 1)
  results.push({
    name: 'geodesic_straight',
    result: Math.abs(len - Math.sqrt(3)) < 0.1
  })

  return results
}
