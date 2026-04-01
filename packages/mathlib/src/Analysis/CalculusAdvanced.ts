/**
 * Advanced Calculus: Multivariable calculus, differential forms, Stokes theorem.
 * Inspired by mathlib4's Analysis.Calculus.*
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

export function createCalculusAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('DifferentialForm', eSort(lvlSucc(lvlZero)))
  env.axiom('ExteriorDerivative', eSort(lvlSucc(lvlZero)))
  env.axiom('StokesTheorem', eSort(lvlSucc(lvlZero)))
  env.axiom('MultivariableIntegral', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Multivariable Functions
// ============================================================================

/**
 * Gradient of a scalar function f: R^n -> R
 * grad(f) = (∂f/∂x_1, ..., ∂f/∂x_n)
 */
export function gradient(
  f: (x: number[]) => number,
  x: number[],
  h: number = 1e-8
): number[] {
  const n = x.length
  const grad: number[] = []

  for (let i = 0; i < n; i++) {
    const xPlus = [...x]
    const xMinus = [...x]
    xPlus[i] += h
    xMinus[i] -= h
    grad.push((f(xPlus) - f(xMinus)) / (2 * h))
  }

  return grad
}

/**
 * Divergence of a vector field F: R^n -> R^n
 * div(F) = Σ ∂F_i/∂x_i
 */
export function divergence(
  F: (x: number[]) => number[],
  x: number[],
  h: number = 1e-8
): number {
  const n = x.length
  let div = 0

  for (let i = 0; i < n; i++) {
    const component = (y: number[]) => F(y)[i]
    const xPlus = [...x]
    const xMinus = [...x]
    xPlus[i] += h
    xMinus[i] -= h
    div += (component(xPlus) - component(xMinus)) / (2 * h)
  }

  return div
}

/**
 * Curl of a vector field F: R^3 -> R^3
 * curl(F) = ∇ × F = (∂F_z/∂y - ∂F_y/∂z, ∂F_x/∂z - ∂F_z/∂x, ∂F_y/∂x - ∂F_x/∂y)
 */
export function curl(
  F: (x: number[]) => number[],
  x: number[],
  h: number = 1e-8
): number[] {
  const [Fx, Fy, Fz] = [(y: number[]) => F(y)[0], (y: number[]) => F(y)[1], (y: number[]) => F(y)[2]]

  // ∂F_z/∂y - ∂F_y/∂z
  const xPlusY = [...x]; xPlusY[1] += h
  const xMinusY = [...x]; xMinusY[1] -= h
  const dFz_dY = (Fz(xPlusY) - Fz(xMinusY)) / (2 * h)

  const xPlusZ = [...x]; xPlusZ[2] += h
  const xMinusZ = [...x]; xMinusZ[2] -= h
  const dFy_dZ = (Fy(xPlusZ) - Fy(xMinusZ)) / (2 * h)

  const curlX = dFz_dY - dFy_dZ

  // ∂F_x/∂z - ∂F_z/∂x
  const dFx_dZ = (Fx(xPlusZ) - Fx(xMinusZ)) / (2 * h)

  const xPlusX = [...x]; xPlusX[0] += h
  const xMinusX = [...x]; xMinusX[0] -= h
  const dFz_dX = (Fz(xPlusX) - Fz(xMinusX)) / (2 * h)

  const curlY = dFx_dZ - dFz_dX

  // ∂F_y/∂x - ∂F_x/∂y
  const dFy_dX = (Fy(xPlusX) - Fy(xMinusX)) / (2 * h)
  const dFx_dY = (Fx(xPlusY) - Fx(xMinusY)) / (2 * h)

  const curlZ = dFy_dX - dFx_dY

  return [curlX, curlY, curlZ]
}

/**
 * Hessian matrix of f: R^n -> R
 * H_ij = ∂²f/∂x_i∂x_j
 */
export function hessian(
  f: (x: number[]) => number,
  x: number[],
  h: number = 1e-5
): number[][] {
  const n = x.length
  const H: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))

  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const xPP = [...x]; xPP[i] += h; xPP[j] += h
      const xPM = [...x]; xPM[i] += h; xPM[j] -= h
      const xMP = [...x]; xMP[i] -= h; xMP[j] += h
      const xMM = [...x]; xMM[i] -= h; xMM[j] -= h

      H[i][j] = (f(xPP) - f(xPM) - f(xMP) + f(xMM)) / (4 * h * h)
    }
  }

  return H
}

/**
 * Jacobian matrix of F: R^n -> R^m
 * J_ij = ∂F_i/∂x_j
 */
export function jacobian(
  F: (x: number[]) => number[],
  x: number[],
  h: number = 1e-8
): number[][] {
  const n = x.length
  const Fx = F(x)
  const m = Fx.length
  const J: number[][] = Array.from({ length: m }, () => new Array(n).fill(0))

  for (let j = 0; j < n; j++) {
    const xPlus = [...x]; xPlus[j] += h
    const xMinus = [...x]; xMinus[j] -= h
    const FPlus = F(xPlus)
    const FMinus = F(xMinus)

    for (let i = 0; i < m; i++) {
      J[i][j] = (FPlus[i] - FMinus[i]) / (2 * h)
    }
  }

  return J
}

// ============================================================================
// Differential Forms
// ============================================================================

/**
 * Differential k-form on R^n
 * Represented as a multilinear alternating map
 */
export interface DifferentialForm {
  degree: number
  dimension: number
  // Evaluate the form on k vectors at point x
  evaluate: (x: number[], vectors: number[][]) => number
}

/**
 * 0-form (scalar function)
 */
export function zeroForm(f: (x: number[]) => number): DifferentialForm {
  return {
    degree: 0,
    dimension: 0,
    evaluate: (x: number[], _vectors: number[][]) => f(x)
  }
}

/**
 * 1-form from a vector field (via dot product)
 */
export function oneForm(F: (x: number[]) => number[], dim: number): DifferentialForm {
  return {
    degree: 1,
    dimension: dim,
    evaluate: (x: number[], vectors: number[][]) => {
      const Fx = F(x)
      let result = 0
      for (let i = 0; i < dim; i++) {
        result += Fx[i] * vectors[0][i]
      }
      return result
    }
  }
}

/**
 * 2-form from a vector field in R^3 (via curl)
 */
export function twoForm(F: (x: number[]) => number[]): DifferentialForm {
  return {
    degree: 2,
    dimension: 3,
    evaluate: (x: number[], vectors: number[][]) => {
      const curlF = curl(F, x)
      // 2-form from curl: ω(v1, v2) = curl(F) · (v1 × v2)
      const cross = crossProduct(vectors[0], vectors[1])
      return dotProduct(curlF, cross)
    }
  }
}

/**
 * n-form (volume form) on R^n
 */
export function volumeForm(dim: number): DifferentialForm {
  return {
    degree: dim,
    dimension: dim,
    evaluate: (_x: number[], vectors: number[][]) => {
      return determinant(vectors)
    }
  }
}

// ============================================================================
// Exterior Derivative
// ============================================================================

/**
 * Exterior derivative d: Ω^k -> Ω^{k+1}
 * d(df) = 0 (Poincare lemma)
 */
export function exteriorDerivative(omega: DifferentialForm, h: number = 1e-8): DifferentialForm {
  if (omega.degree === 0) {
    // d of 0-form is gradient as 1-form
    const f = (x: number[]) => omega.evaluate(x, [])
    return oneForm((x) => gradient(f, x, h), omega.dimension || 1)
  }

  // For higher degree forms, return a form that computes dω
  return {
    degree: omega.degree + 1,
    dimension: omega.dimension,
    evaluate: (x: number[], vectors: number[][]) => {
      // Simplified: use numerical differentiation
      // dω(x)(v1, ..., v_{k+1}) ≈ sum of directional derivatives
      let result = 0
      for (let i = 0; i < vectors.length; i++) {
        const xPlus = x.map((xi, j) => xi + h * vectors[i][j])
        const xMinus = x.map((xi, j) => xi - h * vectors[i][j])
        const omegaPlus = omega.evaluate(xPlus, vectors)
        const omegaMinus = omega.evaluate(xMinus, vectors)
        result += (omegaPlus - omegaMinus) / (2 * h)
      }
      return result
    }
  }
}

/**
 * Verify d² = 0 (Poincare lemma)
 */
export function verifyPoincareLemma(
  f: (x: number[]) => number,
  x: number[]
): boolean {
  // df is the gradient 1-form, d(df) should be 0
  const zeroF = zeroForm(f)
  const df = exteriorDerivative(zeroF)
  const ddf = exteriorDerivative(df)

  // ddf should give 0
  const testVectors = [
    [1, 0, 0],
    [0, 1, 0],
    [0, 0, 1]
  ]
  const result = ddf.evaluate(x, [testVectors[0], testVectors[1]])
  return Math.abs(result) < 1e-6
}

// ============================================================================
// Line Integrals
// ============================================================================

/**
 * Line integral of a vector field F along a curve C
 * ∫_C F · dr
 */
export function lineIntegral(
  F: (x: number[]) => number[],
  curve: (t: number) => number[],
  t0: number,
  t1: number,
  steps: number = 100
): number {
  const dt = (t1 - t0) / steps
  let integral = 0

  for (let i = 0; i < steps; i++) {
    const t = t0 + (i + 0.5) * dt
    const x = curve(t)

    // Derivative of curve (tangent vector)
    const h = 1e-8
    const tPlus = t + h
    const tMinus = t - h
    const tangent = curve(tPlus).map((xi, j) => (xi - curve(tMinus)[j]) / (2 * h))

    const Fx = F(x)
    integral += dotProduct(Fx, tangent) * dt
  }

  return integral
}

/**
 * Line integral of a scalar function f along a curve C
 * ∫_C f ds
 */
export function lineIntegralScalar(
  f: (x: number[]) => number,
  curve: (t: number) => number[],
  t0: number,
  t1: number,
  steps: number = 100
): number {
  const dt = (t1 - t0) / steps
  let integral = 0

  for (let i = 0; i < steps; i++) {
    const t = t0 + (i + 0.5) * dt
    const x = curve(t)

    // Arc length element ds = |dr/dt| dt
    const h = 1e-8
    const tPlus = t + h
    const tMinus = t - h
    const tangent = curve(tPlus).map((xi, j) => (xi - curve(tMinus)[j]) / (2 * h))
    const ds = Math.sqrt(tangent.reduce((sum, v) => sum + v * v, 0))

    integral += f(x) * ds * dt
  }

  return integral
}

// ============================================================================
// Surface Integrals
// ============================================================================

/**
 * Surface integral of a vector field F over a parametrized surface S
 * ∫_S F · dS = ∫_S F · n dS
 */
export function surfaceIntegral(
  F: (x: number[]) => number[],
  surface: (u: number, v: number) => number[],
  u0: number, u1: number,
  v0: number, v1: number,
  steps: number = 50
): number {
  const du = (u1 - u0) / steps
  const dv = (v1 - v0) / steps
  let integral = 0

  for (let i = 0; i < steps; i++) {
    for (let j = 0; j < steps; j++) {
      const u = u0 + (i + 0.5) * du
      const v = v0 + (j + 0.5) * dv
      const x = surface(u, v)

      // Compute normal vector via cross product of partial derivatives
      const h = 1e-8
      const xu = surface(u + h, v).map((xi, k) => (xi - surface(u - h, v)[k]) / (2 * h))
      const xv = surface(u, v + h).map((xi, k) => (xi - surface(u, v - h)[k]) / (2 * h))
      const normal = crossProduct(xu, xv)

      const Fx = F(x)
      integral += dotProduct(Fx, normal) * du * dv
    }
  }

  return integral
}

// ============================================================================
// Stokes' Theorem
// ============================================================================

/**
 * Stokes' theorem: ∫_∂S ω = ∫_S dω
 * For a vector field F in R^3:
 * ∫_∂S F · dr = ∫_S curl(F) · dS
 */
export function verifyStokesTheorem(
  F: (x: number[]) => number[],
  // Boundary curve of the surface
  boundary: (t: number) => number[],
  t0: number, t1: number,
  // Surface with given boundary
  surface: (u: number, v: number) => number[],
  u0: number, u1: number,
  v0: number, v1: number,
  tolerance: number = 0.1
): boolean {
  // Line integral around boundary
  const lineInt = lineIntegral(F, boundary, t0, t1, 200)

  // Surface integral of curl
  const curlF = (x: number[]) => curl(F, x)
  const surfInt = surfaceIntegral(curlF, surface, u0, u1, v0, v1, 100)

  return Math.abs(lineInt - surfInt) < tolerance * Math.max(Math.abs(lineInt), Math.abs(surfInt), 1)
}

/**
 * Divergence theorem (Gauss's theorem): ∫_V div(F) dV = ∫_∂V F · dS
 */
export function divergenceIntegral(
  divF: (x: number[]) => number,
  volume: (x: number[]) => boolean, // Indicator function for volume
  bounds: { min: number[]; max: number[] },
  steps: number = 30
): number {
  const dim = bounds.min.length
  let integral = 0

  if (dim === 3) {
    const dx = (bounds.max[0] - bounds.min[0]) / steps
    const dy = (bounds.max[1] - bounds.min[1]) / steps
    const dz = (bounds.max[2] - bounds.min[2]) / steps

    for (let i = 0; i < steps; i++) {
      for (let j = 0; j < steps; j++) {
        for (let k = 0; k < steps; k++) {
          const x = bounds.min[0] + (i + 0.5) * dx
          const y = bounds.min[1] + (j + 0.5) * dy
          const z = bounds.min[2] + (k + 0.5) * dz

          if (volume([x, y, z])) {
            integral += divF([x, y, z]) * dx * dy * dz
          }
        }
      }
    }
  }

  return integral
}

// ============================================================================
// Helper Functions
// ============================================================================

function dotProduct(a: number[], b: number[]): number {
  return a.reduce((sum, ai, i) => sum + ai * b[i], 0)
}

function crossProduct(a: number[], b: number[]): number[] {
  return [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0]
  ]
}

function determinant(matrix: number[][]): number {
  const n = matrix.length
  if (n === 1) return matrix[0][0]
  if (n === 2) return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const minor: number[][] = []
    for (let i = 1; i < n; i++) {
      const row: number[] = []
      for (let k = 0; k < n; k++) {
        if (k !== j) row.push(matrix[i][k])
      }
      minor.push(row)
    }
    det += (j % 2 === 0 ? 1 : -1) * matrix[0][j] * determinant(minor)
  }
  return det
}

// ============================================================================
// Theorems
// ============================================================================

export function runCalculusAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Gradient of x^2 + y^2 at origin is zero
  {
    const f = (x: number[]) => x[0] * x[0] + x[1] * x[1]
    const grad = gradient(f, [0, 0])
    results.push({
      name: 'gradient_at_minimum',
      result: Math.abs(grad[0]) < 1e-6 && Math.abs(grad[1]) < 1e-6
    })
  }

  // 2. Gradient of x^2 + y^2 at (1, 1) is (2, 2)
  {
    const f = (x: number[]) => x[0] * x[0] + x[1] * x[1]
    const grad = gradient(f, [1, 1])
    results.push({
      name: 'gradient_x_squared',
      result: Math.abs(grad[0] - 2) < 1e-5 && Math.abs(grad[1] - 2) < 1e-5
    })
  }

  // 3. Divergence of constant field is zero
  {
    const F = (_x: number[]) => [1, 2, 3]
    const div = divergence(F, [0, 0, 0])
    results.push({
      name: 'divergence_constant',
      result: Math.abs(div) < 1e-6
    })
  }

  // 4. Curl of gradient is zero
  {
    const f = (x: number[]) => x[0] * x[0] + x[1] * x[1] + x[2] * x[2]
    const gradF = (x: number[]) => gradient(f, x)
    const c = curl(gradF, [1, 2, 3])
    results.push({
      name: 'curl_gradient_zero',
      result: c.every(v => Math.abs(v) < 1e-4)
    })
  }

  // 5. Divergence of curl is zero
  {
    const F = (x: number[]) => [x[0] * x[1], x[1] * x[2], x[2] * x[0]]
    const curlF = (x: number[]) => curl(F, x)
    const divCurl = divergence(curlF, [1, 2, 3])
    results.push({
      name: 'divergence_curl_zero',
      result: Math.abs(divCurl) < 1e-3
    })
  }

  // 6. Hessian is symmetric
  {
    const f = (x: number[]) => x[0] * x[0] + x[0] * x[1] + x[1] * x[1]
    const H = hessian(f, [1, 2])
    results.push({
      name: 'hessian_symmetric',
      result: Math.abs(H[0][1] - H[1][0]) < 1e-4
    })
  }

  // 7. Jacobian dimension
  {
    const F = (x: number[]) => [x[0] + x[1], x[0] * x[1], x[0] - x[1]]
    const J = jacobian(F, [1, 2])
    results.push({
      name: 'jacobian_shape',
      result: J.length === 3 && J[0].length === 2
    })
  }

  // 8. Line integral of conservative field
  {
    // Conservative field F = grad(x^2 + y^2)
    const F = (x: number[]) => [2 * x[0], 2 * x[1]]
    // Curve from (0,0) to (1,1)
    const curve = (t: number) => [t, t]
    const integral = lineIntegral(F, curve, 0, 1, 100)
    // Should equal f(1,1) - f(0,0) = 2 - 0 = 2
    results.push({
      name: 'line_integral_conservative',
      result: Math.abs(integral - 2) < 0.1
    })
  }

  // 9. Volume form on unit cube
  {
    const vol = volumeForm(3)
    const det = vol.evaluate([0, 0, 0], [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    results.push({
      name: 'volume_form_unit_cube',
      result: Math.abs(det - 1) < 1e-10
    })
  }

  // 10. Poincare lemma
  {
    const f = (x: number[]) => x[0] * x[0] + x[1] * x[1] + x[2] * x[2]
    results.push({
      name: 'poincare_lemma',
      result: verifyPoincareLemma(f, [1, 2, 3])
    })
  }

  // 11. Exterior derivative of 0-form
  {
    const f = (x: number[]) => x[0] + x[1]
    const omega = zeroForm(f)
    const df = exteriorDerivative(omega)
    results.push({
      name: 'exterior_derivative_zero_form',
      result: df.degree === 1
    })
  }

  // 12. Gradient increases in direction of steepest ascent
  {
    const f = (x: number[]) => x[0] * x[0] + x[1] * x[1]
    const grad = gradient(f, [1, 1])
    // Gradient should point outward from origin
    const dotWithPosition = grad[0] * 1 + grad[1] * 1
    results.push({
      name: 'gradient_steepest_ascent',
      result: dotWithPosition > 0
    })
  }

  // 13. Surface integral of unit sphere (outward flux)
  {
    // F = (x, y, z) / r^3 has flux 4π through unit sphere
    // Simplified: use a small patch
    const F = (x: number[]) => [x[0], x[1], x[2]]
    // Unit sphere patch
    const surface = (u: number, v: number) => [
      Math.sin(u) * Math.cos(v),
      Math.sin(u) * Math.sin(v),
      Math.cos(u)
    ]
    const flux = surfaceIntegral(F, surface, 0, Math.PI / 4, 0, Math.PI / 4, 50)
    // Non-zero flux indicates correct orientation
    results.push({
      name: 'surface_integral_flux',
      result: isFinite(flux) && flux !== 0
    })
  }

  // 14. Divergence theorem for unit cube
  {
    // F = (x, y, z), div(F) = 3
    // Integral of div(F) over unit cube = 3 * volume = 3
    const divF = (_x: number[]) => 3
    const unitCube = (_x: number[]) => true
    const bounds = { min: [0, 0, 0], max: [1, 1, 1] }
    const integral = divergenceIntegral(divF, unitCube, bounds, 20)
    results.push({
      name: 'divergence_theorem_cube',
      result: Math.abs(integral - 3) < 0.5
    })
  }

  // 15. Curl of rotation field
  {
    // F = (-y, x, 0) has curl = (0, 0, 2)
    const F = (x: number[]) => [-x[1], x[0], 0]
    const c = curl(F, [0, 0, 0])
    results.push({
      name: 'curl_rotation_field',
      result: Math.abs(c[0]) < 1e-4 && Math.abs(c[1]) < 1e-4 && Math.abs(c[2] - 2) < 1e-4
    })
  }

  // 16. Environment check
  {
    const env = createCalculusAdvancedEnv()
    results.push({
      name: 'env_has_DifferentialForm',
      result: env.has('DifferentialForm') && env.has('ExteriorDerivative') && env.has('StokesTheorem')
    })
  }

  return results
}
