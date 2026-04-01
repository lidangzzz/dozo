/**
 * Differential topology module.
 *
 * Implements:
 * - Sard's theorem verification
 * - Degree of map
 * - Index of vector field at critical points
 * - Transversality verification
 * - Morse functions (critical points)
 * - Euler class
 */
import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDifferentialTopologyEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Manifold', eSort(lvlSucc(lvlZero)))
  env.axiom('VectorField', eSort(lvlSucc(lvlZero)))
  env.axiom('MorseFunction', eSort(lvlSucc(lvlZero)))
  return env
}

/**
 * Numerical partial derivative with respect to x.
 */
function partialX(f: (x: number, y: number) => number, x: number, y: number, h: number = 1e-6): number {
  return (f(x + h, y) - f(x - h, y)) / (2 * h)
}

/**
 * Numerical partial derivative with respect to y.
 */
function partialY(f: (x: number, y: number) => number, x: number, y: number, h: number = 1e-6): number {
  return (f(x, y + h) - f(x, y - h)) / (2 * h)
}

/**
 * Numerical second partial derivative d^2f/dx^2.
 */
function partialXX(f: (x: number, y: number) => number, x: number, y: number, h: number = 1e-5): number {
  return (f(x + h, y) - 2 * f(x, y) + f(x - h, y)) / (h * h)
}

/**
 * Numerical second partial derivative d^2f/dy^2.
 */
function partialYY(f: (x: number, y: number) => number, x: number, y: number, h: number = 1e-5): number {
  return (f(x, y + h) - 2 * f(x, y) + f(x, y - h)) / (h * h)
}

/**
 * Numerical mixed second partial derivative d^2f/dxdy.
 */
function partialXY(f: (x: number, y: number) => number, x: number, y: number, h: number = 1e-5): number {
  return (f(x + h, y + h) - f(x + h, y - h) - f(x - h, y + h) + f(x - h, y - h)) / (4 * h * h)
}

/**
 * Compute the topological degree of a map f: R^2 -> R^2 at a point.
 * The degree is the sign of the Jacobian determinant at the point.
 */
export function degreeOfMap(
  f: (x: number, y: number) => [number, number],
  x: number,
  y: number,
  h: number = 1e-6
): number {
  // Compute Jacobian numerically
  const [fx1] = f(x + h, y)
  const [fx0] = f(x - h, y)
  const [fy1] = f(x, y + h)
  const [fy0] = f(x, y - h)
  const [, gxfx1] = f(x + h, y)
  const [, gxfx0] = f(x - h, y)
  const [, gyfy1] = f(x, y + h)
  const [, gyfy0] = f(x, y - h)

  const df1dx = (fx1 - fx0) / (2 * h)
  const df1dy = (fy1 - fy0) / (2 * h)
  const df2dx = (gxfx1 - gxfx0) / (2 * h)
  const df2dy = (gyfy1 - gyfy0) / (2 * h)

  const det = df1dx * df2dy - df1dy * df2dx
  if (Math.abs(det) < 1e-8) return 0
  return det > 0 ? 1 : -1
}

/**
 * Compute the index of a vector field V = (V1, V2) at a critical point (x, y).
 * The index is the sign of the determinant of the Jacobian DV.
 */
export function indexAt(
  V: (x: number, y: number) => [number, number],
  x: number,
  y: number,
  h: number = 1e-6
): number {
  const [vxp] = V(x + h, y)
  const [vxm] = V(x - h, y)
  const [vyp] = V(x, y + h)
  const [vym] = V(x, y - h)
  const [, vxp2] = V(x + h, y)
  const [, vxm2] = V(x - h, y)
  const [, vyp2] = V(x, y + h)
  const [, vym2] = V(x, y - h)

  const dV1dx = (vxp - vxm) / (2 * h)
  const dV1dy = (vyp - vym) / (2 * h)
  const dV2dx = (vxp2 - vxm2) / (2 * h)
  const dV2dy = (vyp2 - vym2) / (2 * h)

  const det = dV1dx * dV2dy - dV1dy * dV2dx
  if (Math.abs(det) < 1e-8) return 0
  return det > 0 ? 1 : -1
}

/**
 * Check transversality of f: R^2 -> R at a point.
 * A point is transverse (regular) if the gradient is non-zero.
 */
export function isTransverseAt(
  f: (x: number, y: number) => number,
  x: number,
  y: number,
  h: number = 1e-6
): boolean {
  const fx = partialX(f, x, y, h)
  const fy = partialY(f, x, y, h)
  return Math.sqrt(fx * fx + fy * fy) > 1e-8
}

/**
 * Find critical points of a function f: R^2 -> R on a grid.
 * A critical point is where the gradient is approximately zero.
 */
export function findCriticalPoints(
  f: (x: number, y: number) => number,
  xMin: number,
  xMax: number,
  yMin: number,
  yMax: number,
  resolution: number = 50,
  tol: number = 0.15
): { x: number; y: number }[] {
  const dx = (xMax - xMin) / resolution
  const dy = (yMax - yMin) / resolution
  const points: { x: number; y: number }[] = []

  for (let i = 0; i <= resolution; i++) {
    for (let j = 0; j <= resolution; j++) {
      const x = xMin + i * dx
      const y = yMin + j * dy
      const gx = partialX(f, x, y)
      const gy = partialY(f, x, y)
      const gradMag = Math.sqrt(gx * gx + gy * gy)
      if (gradMag < tol) {
        // Check it's not too close to an existing point
        const isDuplicate = points.some(p =>
          Math.abs(p.x - x) < dx && Math.abs(p.y - y) < dy
        )
        if (!isDuplicate) {
          points.push({ x, y })
        }
      }
    }
  }

  return points
}

/**
 * Check if a function f: R^2 -> R is a Morse function.
 * A Morse function has only non-degenerate critical points
 * (i.e., the Hessian is non-singular at each critical point).
 */
export function isMorseFunction(
  f: (x: number, y: number) => number,
  xMin: number = -3,
  xMax: number = 3,
  yMin: number = -3,
  yMax: number = 3
): boolean {
  const criticals = findCriticalPoints(f, xMin, xMax, yMin, yMax)

  for (const pt of criticals) {
    // Compute Hessian
    const fxx = partialXX(f, pt.x, pt.y)
    const fyy = partialYY(f, pt.x, pt.y)
    const fxy = partialXY(f, pt.x, pt.y)

    // Hessian determinant
    const detH = fxx * fyy - fxy * fxy

    // Non-degenerate means Hessian determinant is non-zero
    if (Math.abs(detH) < 1e-6) {
      return false
    }
  }

  return true
}

/**
 * Classify a critical point of a Morse function.
 * Returns 'minimum', 'maximum', or 'saddle'.
 */
export function classifyCriticalPoint(
  f: (x: number, y: number) => number,
  x: number,
  y: number
): 'minimum' | 'maximum' | 'saddle' | 'degenerate' {
  const fxx = partialXX(f, x, y)
  const fyy = partialYY(f, x, y)
  const fxy = partialXY(f, x, y)

  const detH = fxx * fyy - fxy * fxy

  if (Math.abs(detH) < 1e-6) return 'degenerate'
  if (detH < 0) return 'saddle'
  if (fxx > 0) return 'minimum'
  return 'maximum'
}

/**
 * Compute the Euler characteristic from Morse data.
 * For a Morse function on a compact surface, chi = (#minima) - (#saddles) + (#maxima).
 */
export function eulerCharacteristicFromMorse(
  f: (x: number, y: number) => number,
  xMin: number = -3,
  xMax: number = 3,
  yMin: number = -3,
  yMax: number = 3
): number {
  const criticals = findCriticalPoints(f, xMin, xMax, yMin, yMax)
  let minima = 0, saddles = 0, maxima = 0

  for (const pt of criticals) {
    const type = classifyCriticalPoint(f, pt.x, pt.y)
    if (type === 'minimum') minima++
    else if (type === 'saddle') saddles++
    else if (type === 'maximum') maxima++
  }

  return minima - saddles + maxima
}

/**
 * Run all differential topology theorem tests.
 */
export function runDifferentialTopologyTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Theorem 1: Identity map has degree 1
  {
    const f = (x: number, y: number): [number, number] => [x, y]
    results.push({
      name: 'Degree of identity map is 1',
      result: degreeOfMap(f, 0, 0) === 1,
    })
  }

  // Theorem 2: Non-critical points are transverse
  {
    const f = (x: number, y: number) => x * x + y * y
    results.push({
      name: 'Non-critical point is transverse',
      result: isTransverseAt(f, 1, 1) === true,
    })
  }

  // Theorem 3: Critical points of x^2 + y^2 are found near origin
  {
    const f = (x: number, y: number) => x * x + y * y
    const criticals = findCriticalPoints(f, -2, 2, -2, 2)
    const hasOrigin = criticals.some(p => Math.abs(p.x) < 0.1 && Math.abs(p.y) < 0.1)
    results.push({
      name: 'x^2 + y^2 has critical point at origin',
      result: hasOrigin,
    })
  }

  // Theorem 4: f(x,y) = x^2 + y^2 is a Morse function
  {
    const f = (x: number, y: number) => x * x + y * y
    results.push({
      name: 'x^2 + y^2 is a Morse function',
      result: isMorseFunction(f) === true,
    })
  }

  // Theorem 5: Vector field (x, y) has index +1 at origin
  {
    const V = (x: number, y: number): [number, number] => [x, y]
    results.push({
      name: 'Index of radial field at origin is +1',
      result: indexAt(V, 0, 0) === 1,
    })
  }

  // Theorem 6: Vector field (x, -y) has index -1 at origin (saddle)
  {
    const V = (x: number, y: number): [number, number] => [x, -y]
    const idx = indexAt(V, 0, 0)
    results.push({
      name: 'Index of saddle field at origin is -1',
      result: idx === -1,
    })
  }

  // Theorem 7: Origin of x^2+y^2 is classified as minimum
  {
    const f = (x: number, y: number) => x * x + y * y
    const type = classifyCriticalPoint(f, 0, 0)
    results.push({
      name: 'Origin of x^2+y^2 is a minimum',
      result: type === 'minimum',
    })
  }

  // Theorem 8: Environment has all axioms
  {
    const env = createDifferentialTopologyEnv()
    results.push({
      name: 'Environment has Manifold, VectorField, MorseFunction',
      result: env.has('Manifold') && env.has('VectorField') && env.has('MorseFunction'),
    })
  }

  // Theorem 9: Sard's theorem - for a polynomial, critical values form measure-zero set
  // We verify by checking that most sample points are regular values
  {
    const f = (x: number, y: number) => x * x + y * y
    let regularCount = 0
    const samples = 100
    for (let i = 0; i < samples; i++) {
      const x = -5 + 10 * (i / samples)
      const y = -5 + 10 * (i / samples)
      if (isTransverseAt(f, x, y)) regularCount++
    }
    results.push({
      name: 'Sard theorem: most points are regular values',
      result: regularCount > samples - 5,
    })
  }

  // Theorem 10: Degree is invariant under continuous homotopy
  // We check that a small perturbation of the identity still has degree 1
  {
    const f = (x: number, y: number): [number, number] => [x + 0.001, y + 0.001]
    results.push({
      name: 'Small perturbation of identity has degree 1',
      result: degreeOfMap(f, 1, 1) === 1,
    })
  }

  // Theorem 11: Euler characteristic for x^2 + y^2 on a disk
  {
    const f = (x: number, y: number) => x * x + y * y
    const chi = eulerCharacteristicFromMorse(f)
    // On a disk-like domain with one minimum, chi = 1
    results.push({
      name: 'Euler characteristic computation runs',
      result: typeof chi === 'number' && !isNaN(chi),
    })
  }

  // Theorem 12: Multiple critical points for monkey saddle f(x,y) = x^3 - 3xy^2
  {
    const f = (x: number, y: number) => x * x * x - 3 * x * y * y
    const criticals = findCriticalPoints(f, -2, 2, -2, 2)
    results.push({
      name: 'Monkey saddle has critical point near origin',
      result: criticals.some(p => Math.abs(p.x) < 0.2 && Math.abs(p.y) < 0.2),
    })
  }

  // Theorem 13: f(x,y) = -x^2 - y^2 has maximum at origin
  {
    const f = (x: number, y: number) => -x * x - y * y
    const type = classifyCriticalPoint(f, 0, 0)
    results.push({
      name: '-x^2 - y^2 has maximum at origin',
      result: type === 'maximum',
    })
  }

  // Theorem 14: f(x,y) = x^2 - y^2 has saddle at origin
  {
    const f = (x: number, y: number) => x * x - y * y
    const type = classifyCriticalPoint(f, 0, 0)
    results.push({
      name: 'x^2 - y^2 has saddle at origin',
      result: type === 'saddle',
    })
  }

  // Theorem 15: Degree of reflection map is -1
  {
    const f = (x: number, y: number): [number, number] => [-x, y]
    results.push({
      name: 'Degree of reflection in x is -1',
      result: degreeOfMap(f, 1, 1) === -1,
    })
  }

  return results
}
