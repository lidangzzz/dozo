/**
 * Projective Geometry: homogeneous coordinates, cross ratio, duality,
 * Pappus' theorem, Desargues' theorem, perspective transforms
 * Inspired by mathlib4's Geometry.Projective.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// Tolerance for floating-point comparisons
const TOL = 1e-8

export function createProjectiveGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ProjectiveSpace', eSort(lvlSucc(lvlZero)))
  env.axiom('Incidence', eSort(lvlSucc(lvlZero)))
  env.axiom('CrossRatio', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Coordinate Conversions
// ---------------------------------------------------------------------------

/**
 * Convert homogeneous coordinates [x1, x2, ..., xn, w] to affine
 * by dividing each component by the last coordinate w.
 */
export function homogeneousToAffine(coords: number[]): number[] {
  const w = coords[coords.length - 1]
  if (Math.abs(w) < TOL) {
    throw new Error('Cannot convert point at infinity to affine coordinates')
  }
  return coords.slice(0, -1).map(c => c / w)
}

/**
 * Convert affine point [x1, x2, ..., xn] to homogeneous [x1, x2, ..., xn, w].
 * Default weight w = 1.
 */
export function affineToHomogeneous(point: number[], w: number = 1): number[] {
  return [...point, w]
}

// ---------------------------------------------------------------------------
// Projective Line and Meet (P^2 only)
// ---------------------------------------------------------------------------

/**
 * Line through two points in P^2.
 * Points are [x, y, w]; the line [a, b, c] satisfies ax + by + cw = 0.
 * Computed as the cross product p1 x p2.
 */
export function projectiveLine(p1: number[], p2: number[]): number[] {
  return [
    p1[1] * p2[2] - p1[2] * p2[1],
    p1[2] * p2[0] - p1[0] * p2[2],
    p1[0] * p2[1] - p1[1] * p2[0],
  ]
}

/**
 * Intersection (meet) of two lines in P^2.
 * Lines are [a, b, c]; the intersection point is l1 x l2.
 */
export function projectiveMeet(l1: number[], l2: number[]): number[] {
  return [
    l1[1] * l2[2] - l1[2] * l2[1],
    l1[2] * l2[0] - l1[0] * l2[2],
    l1[0] * l2[1] - l1[1] * l2[0],
  ]
}

// ---------------------------------------------------------------------------
// Cross Ratio
// ---------------------------------------------------------------------------

/**
 * Cross ratio (p1, p2; p3, p4) of four collinear points.
 * Works for P^1 points [x, w] or P^2 points [x, y, w].
 *
 * Converts to affine parameter t = x/w (last component is weight).
 * For the point at infinity [1, 0] the affine parameter is Infinity.
 *
 * Formula: (p1, p2; p3, p4) = (a1-a3)(a2-a4) / ((a1-a4)(a2-a3))
 *
 * When one point is at infinity (a = Infinity), we use the limit:
 *   if a1 = inf:  (a2-a4) / (a2-a3)
 *   if a2 = inf:  (a1-a3) / (a1-a4)
 *   if a3 = inf:  (a1-a4) / (a2-a4)
 *   if a4 = inf:  (a2-a3) / (a1-a3)
 */
export function crossRatio(
  p1: number[],
  p2: number[],
  p3: number[],
  p4: number[]
): number {
  const w = (p: number[]): number => p[p.length - 1]
  const toAffine = (p: number[]): number | null => {
    const wt = w(p)
    return Math.abs(wt) < TOL ? null : p[0] / wt
  }

  const a1 = toAffine(p1)
  const a2 = toAffine(p2)
  const a3 = toAffine(p3)
  const a4 = toAffine(p4)

  // Handle point-at-infinity cases
  if (a1 === null) {
    // (a2-a4)/(a2-a3)
    return (a2! - a4!) / (a2! - a3!)
  }
  if (a2 === null) {
    // (a1-a3)/(a1-a4)
    return (a1! - a3!) / (a1! - a4!)
  }
  if (a3 === null) {
    // (a1-a4)/(a2-a4)
    return (a1! - a4!) / (a2! - a4!)
  }
  if (a4 === null) {
    // (a2-a3)/(a1-a3)
    return (a2! - a3!) / (a1! - a3!)
  }

  return ((a1 - a3) * (a2 - a4)) / ((a1 - a4) * (a2 - a3))
}

// ---------------------------------------------------------------------------
// Collinearity and Concurrency
// ---------------------------------------------------------------------------

/**
 * Check whether a set of points in P^2 are collinear by testing that every
 * triple has zero determinant.
 */
export function isCollinear(points: number[][]): boolean {
  if (points.length < 3) return true
  for (let i = 2; i < points.length; i++) {
    const det =
      points[0][0] * (points[1][1] * points[i][2] - points[1][2] * points[i][1]) -
      points[0][1] * (points[1][0] * points[i][2] - points[1][2] * points[i][0]) +
      points[0][2] * (points[1][0] * points[i][1] - points[1][1] * points[i][0])
    if (Math.abs(det) > TOL) return false
  }
  return true
}

/**
 * Check whether a set of lines in P^2 are concurrent (pass through a common
 * point) by testing that every triple of lines has zero determinant.
 */
export function isConcurrent(lines: number[][]): boolean {
  if (lines.length < 3) return true
  for (let i = 2; i < lines.length; i++) {
    const det =
      lines[0][0] * (lines[1][1] * lines[i][2] - lines[1][2] * lines[i][1]) -
      lines[0][1] * (lines[1][0] * lines[i][2] - lines[1][2] * lines[i][0]) +
      lines[0][2] * (lines[1][0] * lines[i][1] - lines[1][1] * lines[i][0])
    if (Math.abs(det) > TOL) return false
  }
  return true
}

// ---------------------------------------------------------------------------
// Perspective Transform
// ---------------------------------------------------------------------------

/**
 * Perspective projection of a point onto an image plane through a center.
 * All inputs are homogeneous coordinates [x, y, w] in P^2.
 * The image plane is a line [a, b, c] in P^2.
 * The result is the intersection of the line (center -> point) with the image plane.
 */
export function perspectiveTransform(
  point: number[],
  center: number[],
  imagePlane: number[]
): number[] {
  // Line through center and point
  const ray = projectiveLine(center, point)
  // Intersection with image plane
  return projectiveMeet(ray, imagePlane)
}

// ---------------------------------------------------------------------------
// Pappus' Theorem
// ---------------------------------------------------------------------------

/**
 * Verify Pappus' theorem: given two lines in P^2, with points a1,a2,a3 on
 * one line and b1,b2,b3 on the other, the three intersection points
 *   c1 = line(a1,b2) x line(a2,b1)
 *   c2 = line(a1,b3) x line(a3,b1)
 *   c3 = line(a2,b3) x line(a3,b2)
 * are collinear.
 */
export function pappusTheorem(
  a1: number[], a2: number[], a3: number[],
  b1: number[], b2: number[], b3: number[]
): boolean {
  const c1 = projectiveMeet(projectiveLine(a1, b2), projectiveLine(a2, b1))
  const c2 = projectiveMeet(projectiveLine(a1, b3), projectiveLine(a3, b1))
  const c3 = projectiveMeet(projectiveLine(a2, b3), projectiveLine(a3, b2))
  return isCollinear([c1, c2, c3])
}

// ---------------------------------------------------------------------------
// Desargues' Theorem
// ---------------------------------------------------------------------------

/**
 * Verify Desargues' theorem: two triangles a1a2a3 and b1b2b3 are in
 * perspective from a point iff they are in perspective from a line.
 *
 * Perspective from a point: lines a1-b1, a2-b2, a3-b3 are concurrent.
 * Perspective from a line: the intersection points of corresponding sides
 *   p12 = line(a1,a2) x line(b1,b2)
 *   p23 = line(a2,a3) x line(b2,b3)
 *   p13 = line(a1,a3) x line(b1,b3)
 * are collinear.
 *
 * Returns true iff both conditions agree (both true or both false).
 */
export function desarguesTheorem(
  a1: number[], a2: number[], a3: number[],
  b1: number[], b2: number[], b3: number[]
): boolean {
  // Perspective from a point
  const l1 = projectiveLine(a1, b1)
  const l2 = projectiveLine(a2, b2)
  const l3 = projectiveLine(a3, b3)
  const fromPoint = isConcurrent([l1, l2, l3])

  // Perspective from a line
  const p12 = projectiveMeet(projectiveLine(a1, a2), projectiveLine(b1, b2))
  const p23 = projectiveMeet(projectiveLine(a2, a3), projectiveLine(b2, b3))
  const p13 = projectiveMeet(projectiveLine(a1, a3), projectiveLine(b1, b3))
  const fromLine = isCollinear([p12, p23, p13])

  return fromPoint === fromLine
}

// ---------------------------------------------------------------------------
// Theorem Runner
// ---------------------------------------------------------------------------

export function runProjectiveGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Homogeneous <-> Affine round-trip
  const affine = [2, 3]
  const homo = affineToHomogeneous(affine, 1)
  const roundTrip = homogeneousToAffine(homo)
  results.push({
    name: 'homogeneous_affine_roundtrip',
    result: Math.abs(roundTrip[0] - affine[0]) < TOL &&
            Math.abs(roundTrip[1] - affine[1]) < TOL,
  })

  // 2. Homogeneous scaling does not change affine point
  // [2,3,1] and [10,15,5] represent the same projective point
  const scaled: number[] = [10, 15, 5]
  const scaledAffine = homogeneousToAffine(scaled)
  results.push({
    name: 'homogeneous_scaling_invariance',
    result: Math.abs(scaledAffine[0] - affine[0]) < TOL &&
            Math.abs(scaledAffine[1] - affine[1]) < TOL,
  })

  // 3. Point lies on its own line (incidence)
  const p1: number[] = [1, 2, 1]
  const p2: number[] = [3, 1, 1]
  const line = projectiveLine(p1, p2)
  // ax + by + cw for p1 and p2 should be 0
  const inc1 = line[0] * p1[0] + line[1] * p1[1] + line[2] * p1[2]
  const inc2 = line[0] * p2[0] + line[1] * p2[1] + line[2] * p2[2]
  results.push({
    name: 'incidence_point_on_line',
    result: Math.abs(inc1) < TOL && Math.abs(inc2) < TOL,
  })

  // 4. Meet of two lines gives a point on both lines
  const l1: number[] = [1, 0, 0]  // x = 0
  const l2: number[] = [0, 1, 0]  // y = 0
  const meet = projectiveMeet(l1, l2)
  // meet should be [0, 0, *] i.e. origin
  const mInc1 = l1[0] * meet[0] + l1[1] * meet[1] + l1[2] * meet[2]
  const mInc2 = l2[0] * meet[0] + l2[1] * meet[1] + l2[2] * meet[2]
  results.push({
    name: 'meet_lies_on_both_lines',
    result: Math.abs(mInc1) < TOL && Math.abs(mInc2) < TOL,
  })

  // 5. Cross ratio invariance under projective transform
  // Standard cross ratio (0, inf; 1, t) = 1/t
  // With a2=inf: (a1-a3)/(a1-a4) = (0-1)/(0-t) = 1/t
  // Points in P^1: 0 = [0,1], inf = [1,0], 1 = [1,1], t = [t,1]
  const crA: number[] = [0, 1]
  const crB: number[] = [1, 0]
  const crC: number[] = [1, 1]
  const t = 3
  const crD: number[] = [t, 1]
  const cr = crossRatio(crA, crB, crC, crD)
  results.push({
    name: 'cross_ratio_standard',
    result: Math.abs(cr - 1 / t) < TOL,
  })

  // 6. Cross ratio of harmonic conjugates = -1
  // For harmonic conjugates: (a, b; c, d) = -1
  // Using a=0=[0,1], b=2=[2,1], c=1=[1,1], d must satisfy crossRatio = -1
  // (-1)(2-d)/(0-d) = -1 => (2-d)/d = 1 => d = 1 ... no.
  // Actually (a,b;c,d) = (a-c)(b-d)/((a-d)(b-c)). Set a=0,b=2,c=1:
  // (-1)(2-d)/((-d)(1)) = -1 => (2-d)/d = 1 => d=1 (same as c, degenerate).
  // Let's use a=0=[0,1], b=inf=[1,0], c=1=[1,1], d=-1=[-1,1]
  // (0-1)/(0-(-1)) : (inf-1)/(inf-(-1)) = (-1/1)/(1/1) = -1
  const ha: number[] = [0, 1]
  const hb: number[] = [1, 0]
  const hc: number[] = [1, 1]
  const hd: number[] = [-1, 1]
  const crHarm = crossRatio(ha, hb, hc, hd)
  results.push({
    name: 'cross_ratio_harmonic',
    result: Math.abs(crHarm - (-1)) < TOL,
  })

  // 7. Collinearity: three points on y = x should be collinear
  const colP1: number[] = [0, 0, 1]
  const colP2: number[] = [1, 1, 1]
  const colP3: number[] = [2, 2, 1]
  results.push({
    name: 'collinear_points',
    result: isCollinear([colP1, colP2, colP3]),
  })

  // 8. Non-collinearity: origin, (1,0), (0,1) are not collinear
  const nonColP1: number[] = [0, 0, 1]
  const nonColP2: number[] = [1, 0, 1]
  const nonColP3: number[] = [0, 1, 1]
  results.push({
    name: 'non_collinear_points',
    result: !isCollinear([nonColP1, nonColP2, nonColP3]),
  })

  // 9. Concurrency: three lines through the origin are concurrent
  const conL1: number[] = [0, 1, 0]   // y = 0
  const conL2: number[] = [1, 0, 0]   // x = 0
  const conL3: number[] = [1, -1, 0]  // x - y = 0 (all through origin)
  results.push({
    name: 'concurrent_lines',
    result: isConcurrent([conL1, conL2, conL3]),
  })

  // 10. Pappus' theorem
  // Line 1 through (0,0) and (1,0) i.e. y=0, points: (0,0), (1,0), (2,0)
  // Line 2 through (0,1) and (1,1) i.e. y=1, points: (0,1), (2,1), (3,1)
  const pa1: number[] = [0, 0, 1]
  const pa2: number[] = [1, 0, 1]
  const pa3: number[] = [2, 0, 1]
  const pb1: number[] = [0, 1, 1]
  const pb2: number[] = [2, 1, 1]
  const pb3: number[] = [3, 1, 1]
  results.push({
    name: 'pappus_theorem',
    result: pappusTheorem(pa1, pa2, pa3, pb1, pb2, pb3),
  })

  // 11. Desargues' theorem with perspective triangles
  // Triangle 1: (0,0), (1,0), (0,1); center of perspective at (0,0,1)
  // Triangle 2: (0,0), (2,0), (0,2) — scaled from (0,0)
  const da1: number[] = [0, 0, 1]
  const da2: number[] = [1, 0, 1]
  const da3: number[] = [0, 1, 1]
  const db1: number[] = [0, 0, 1]
  const db2: number[] = [2, 0, 1]
  const db3: number[] = [0, 2, 1]
  results.push({
    name: 'desargues_theorem',
    result: desarguesTheorem(da1, da2, da3, db1, db2, db3),
  })

  // 12. Duality: join and meet are dual operations
  // line through p1,p2 then meet with l should give a point on l
  const dp1: number[] = [1, 0, 1]
  const dp2: number[] = [0, 1, 1]
  const dLine = projectiveLine(dp1, dp2)
  const axis: number[] = [1, 1, 0] // x + y = 0 -> line at infinity variant
  // Actually let's use a concrete line: y = 0 => [0,1,0]
  const axis2: number[] = [0, 1, 0]
  const meetPt = projectiveMeet(dLine, axis2)
  const onAxis = axis2[0] * meetPt[0] + axis2[1] * meetPt[1] + axis2[2] * meetPt[2]
  results.push({
    name: 'duality_meet_on_line',
    result: Math.abs(onAxis) < TOL,
  })

  // 13. Perspective transform maps points correctly
  const center: number[] = [0, 0, 1]
  const imgPoint: number[] = [2, 3, 1]
  const imgPlane: number[] = [1, 0, -1] // x = 1
  const proj = perspectiveTransform(imgPoint, center, imgPlane)
  // Line from (0,0) to (2,3): parametric (2t, 3t), meets x=1 at t=0.5 => (1, 1.5)
  results.push({
    name: 'perspective_transform',
    result: Math.abs(proj[0] / proj[2] - 1) < TOL &&
            Math.abs(proj[1] / proj[2] - 1.5) < TOL,
  })

  // 14. Pappus with non-degenerate configuration
  // Two lines through origin at different angles
  const pa2a1: number[] = [1, 0, 1]
  const pa2a2: number[] = [2, 0, 1]
  const pa2a3: number[] = [3, 0, 1]
  const pa2b1: number[] = [0, 1, 1]
  const pa2b2: number[] = [0, 2, 1]
  const pa2b3: number[] = [0, 3, 1]
  results.push({
    name: 'pappus_theorem_axes',
    result: pappusTheorem(pa2a1, pa2a2, pa2a3, pa2b1, pa2b2, pa2b3),
  })

  // 15. Desargues with non-trivial perspective center
  // Center of perspective: (1, 1)
  // Triangle 1: (0,0), (2,0), (0,2)
  // Triangle 2: (1,1), (3,1), (1,3) — translated by (1,1)
  const da2a1: number[] = [0, 0, 1]
  const da2a2: number[] = [2, 0, 1]
  const da2a3: number[] = [0, 2, 1]
  const da2b1: number[] = [1, 1, 1]
  const da2b2: number[] = [3, 1, 1]
  const da2b3: number[] = [1, 3, 1]
  // Lines through corresponding vertices:
  // (0,0)-(1,1): y=x, (2,0)-(3,1): y=x-2, (0,2)-(1,3): y=x+2
  // These are parallel, hence concurrent at infinity: [1,-1,0]
  results.push({
    name: 'desargues_theorem_parallel',
    result: desarguesTheorem(da2a1, da2a2, da2a3, da2b1, da2b2, da2b3),
  })

  return results
}
