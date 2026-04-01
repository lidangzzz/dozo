/**
 * Discrete Geometry: convex hulls, Delaunay triangulation, Voronoi diagrams,
 * lattice packing, Minkowski's theorem.
 * Inspired by mathlib4's Geometry.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createDiscreteGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('ConvexHull', eSort(lvlSucc(lvlZero)))
  env.axiom('DelaunayTriangulation', eSort(lvlSucc(lvlZero)))
  env.axiom('VoronoiDiagram', eSort(lvlSucc(lvlZero)))
  env.axiom('LatticePacking', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Types
// ============================================================================

export interface Point2D {
  x: number
  y: number
}

export interface Triangle {
  p1: number  // indices into points array
  p2: number
  p3: number
}

export interface VoronoiCell {
  site: number      // index of the site point
  vertices: Point2D[]  // vertices of the cell (polygon)
}

// ============================================================================
// Convex Hull - Andrew's Monotone Chain Algorithm
// ============================================================================

/** Compute the convex hull of a set of 2D points using Andrew's monotone chain */
export function convexHull(points: Point2D[]): Point2D[] {
  if (points.length <= 1) return [...points]

  const sorted = [...points].sort((a, b) => a.x === b.x ? a.y - b.y : a.x - b.x)

  // Build lower hull
  const lower: Point2D[] = []
  for (const p of sorted) {
    while (lower.length >= 2 && cross(lower[lower.length - 2], lower[lower.length - 1], p) <= 0) {
      lower.pop()
    }
    lower.push(p)
  }

  // Build upper hull
  const upper: Point2D[] = []
  for (let i = sorted.length - 1; i >= 0; i--) {
    const p = sorted[i]
    while (upper.length >= 2 && cross(upper[upper.length - 2], upper[upper.length - 1], p) <= 0) {
      upper.pop()
    }
    upper.push(p)
  }

  // Remove last point of each half because it's repeated
  lower.pop()
  upper.pop()

  return [...lower, ...upper]
}

/** Cross product of vectors OA and OB */
function cross(O: Point2D, A: Point2D, B: Point2D): number {
  return (A.x - O.x) * (B.y - O.y) - (A.y - O.y) * (B.x - O.x)
}

/** Compute the area of a polygon */
export function polygonArea(vertices: Point2D[]): number {
  let area = 0
  const n = vertices.length
  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    area += vertices[i].x * vertices[j].y
    area -= vertices[j].x * vertices[i].y
  }
  return Math.abs(area) / 2
}

/** Compute the perimeter of a polygon */
export function polygonPerimeter(vertices: Point2D[]): number {
  let perimeter = 0
  const n = vertices.length
  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    const dx = vertices[j].x - vertices[i].x
    const dy = vertices[j].y - vertices[i].y
    perimeter += Math.sqrt(dx * dx + dy * dy)
  }
  return perimeter
}

/** Check if a point is inside a convex polygon */
export function pointInConvexPolygon(point: Point2D, hull: Point2D[]): boolean {
  const n = hull.length
  if (n < 3) return false
  let sign = 0
  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    const c = cross(hull[i], hull[j], point)
    if (c !== 0) {
      if (sign === 0) sign = c > 0 ? 1 : -1
      else if ((c > 0 ? 1 : -1) !== sign) return false
    }
  }
  return true
}

// ============================================================================
// Delaunay Triangulation - Bowyer-Watson Algorithm
// ============================================================================

/** Compute Delaunay triangulation using Bowyer-Watson algorithm */
export function delaunayTriangulation(points: Point2D[]): Triangle[] {
  const n = points.length
  if (n < 3) return []

  // Create super triangle that contains all points
  const minX = Math.min(...points.map(p => p.x))
  const minY = Math.min(...points.map(p => p.y))
  const maxX = Math.max(...points.map(p => p.x))
  const maxY = Math.max(...points.map(p => p.y))
  const dx = maxX - minX
  const dy = maxY - minY
  const dmax = Math.max(dx, dy)
  const midX = (minX + maxX) / 2
  const midY = (minY + maxY) / 2

  // Super triangle vertices (using indices n, n+1, n+2)
  const allPoints = [...points,
    { x: midX - 20 * dmax, y: midY - dmax },
    { x: midX, y: midY + 20 * dmax },
    { x: midX + 20 * dmax, y: midY - dmax }
  ]

  let triangles: Triangle[] = [{ p1: n, p2: n + 1, p3: n + 2 }]

  for (let i = 0; i < n; i++) {
    const p = allPoints[i]
    const badTriangles: number[] = []

    for (let j = 0; j < triangles.length; j++) {
      const t = triangles[j]
      if (isInCircumcircle(p, allPoints[t.p1], allPoints[t.p2], allPoints[t.p3])) {
        badTriangles.push(j)
      }
    }

    // Find boundary of the polygonal hole
    const polygon: [number, number][] = []
    for (const idx of badTriangles) {
      const t = triangles[idx]
      const edges: [number, number][] = [[t.p1, t.p2], [t.p2, t.p3], [t.p3, t.p1]]
      for (const edge of edges) {
        let shared = false
        for (const idx2 of badTriangles) {
          if (idx2 === idx) continue
          const t2 = triangles[idx2]
          const edges2: [number, number][] = [[t2.p1, t2.p2], [t2.p2, t2.p3], [t2.p3, t2.p1]]
          for (const e2 of edges2) {
            if ((edge[0] === e2[0] && edge[1] === e2[1]) || (edge[0] === e2[1] && edge[1] === e2[0])) {
              shared = true
              break
            }
          }
          if (shared) break
        }
        if (!shared) polygon.push(edge)
      }
    }

    // Remove bad triangles (in reverse order to maintain indices)
    const sortedBad = badTriangles.sort((a, b) => b - a)
    for (const idx of sortedBad) {
      triangles.splice(idx, 1)
    }

    // Create new triangles
    for (const edge of polygon) {
      triangles.push({ p1: edge[0], p2: edge[1], p3: i })
    }
  }

  // Remove triangles that use super triangle vertices
  triangles = triangles.filter(t => t.p1 < n && t.p2 < n && t.p3 < n)

  return triangles
}

/** Check if point D is inside the circumcircle of triangle ABC */
function isInCircumcircle(D: Point2D, A: Point2D, B: Point2D, C: Point2D): boolean {
  const ax = A.x - D.x
  const ay = A.y - D.y
  const bx = B.x - D.x
  const by = B.y - D.y
  const cx = C.x - D.x
  const cy = C.y - D.y

  const det = (ax * ax + ay * ay) * (bx * cy - cx * by) -
              (bx * bx + by * by) * (ax * cy - cx * ay) +
              (cx * cx + cy * cy) * (ax * by - bx * ay)
  // Sign depends on orientation
  const orient = (B.x - A.x) * (C.y - A.y) - (B.y - A.y) * (C.x - A.x)
  return orient > 0 ? det > 0 : det < 0
}

// ============================================================================
// Voronoi Diagram
// ============================================================================

/** Compute Voronoi diagram from Delaunay triangulation (dual) */
export function voronoiDiagram(points: Point2D[]): VoronoiCell[] {
  const triangles = delaunayTriangulation(points)
  const cells: VoronoiCell[] = points.map((_, i) => ({ site: i, vertices: [] as Point2D[] }))

  // For each triangle, its circumcenter is a Voronoi vertex
  for (const tri of triangles) {
    const cc = circumcenter(points[tri.p1], points[tri.p2], points[tri.p3])
    if (cc === null) continue

    // Add circumcenter to the Voronoi cells of the triangle's vertices
    for (const pi of [tri.p1, tri.p2, tri.p3]) {
      cells[pi].vertices.push(cc)
    }
  }

  // Sort vertices of each cell by angle from the site
  for (const cell of cells) {
    const site = points[cell.site]
    cell.vertices.sort((a, b) => {
      return Math.atan2(a.y - site.y, a.x - site.x) - Math.atan2(b.y - site.y, b.x - site.x)
    })
  }

  return cells
}

/** Compute the circumcenter of a triangle */
export function circumcenter(A: Point2D, B: Point2D, C: Point2D): Point2D | null {
  const D = 2 * (A.x * (B.y - C.y) + B.x * (C.y - A.y) + C.x * (A.y - B.y))
  if (Math.abs(D) < 1e-10) return null
  const ux = ((A.x * A.x + A.y * A.y) * (B.y - C.y) +
              (B.x * B.x + B.y * B.y) * (C.y - A.y) +
              (C.x * C.x + C.y * C.y) * (A.y - B.y)) / D
  const uy = ((A.x * A.x + A.y * A.y) * (C.x - B.x) +
              (B.x * B.x + B.y * B.y) * (A.x - C.x) +
              (C.x * C.x + C.y * C.y) * (B.x - A.x)) / D
  return { x: ux, y: uy }
}

// ============================================================================
// Minkowski's Theorem
// ============================================================================

/** Minkowski's theorem: a convex symmetric body of volume > 2^n * det(L)
 * contains a non-zero lattice point.
 * Here we check a simple 2D version.
 */
export function minkowskiTheoremCheck(
  bodyVolume: number,
  latticeDet: number,
  dimension: number
): boolean {
  // Minkowski: if vol(S) > 2^n * det(L), then S contains a non-zero lattice point
  return bodyVolume > Math.pow(2, dimension) * latticeDet
}

/** Compute the determinant of a 2D lattice basis */
export function latticeDeterminant(basis: [Point2D, Point2D]): number {
  return Math.abs(basis[0].x * basis[1].y - basis[0].y * basis[1].x)
}

/** Compute the packing density of spheres in a lattice */
export function spherePackingDensity(
  latticeDet: number,
  sphereRadius: number,
  dimension: number
): number {
  // Packing density = volume of sphere / volume of fundamental domain
  let sphereVol: number
  if (dimension === 2) {
    sphereVol = Math.PI * sphereRadius * sphereRadius
  } else if (dimension === 3) {
    sphereVol = (4 / 3) * Math.PI * Math.pow(sphereRadius, 3)
  } else {
    // General formula using Stirling approximation
    sphereVol = Math.pow(Math.PI, dimension / 2) * Math.pow(sphereRadius, dimension) /
      gamma(dimension / 2 + 1)
  }
  return sphereVol / latticeDet
}

/** Approximate gamma function using Stirling */
function gamma(z: number): number {
  if (z <= 0) return Infinity
  if (z < 0.5) return Math.PI / (Math.sin(Math.PI * z) * gamma(1 - z))
  z -= 1
  const g = 7
  const c = [
    0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.32342877765313, -176.61502916214059, 12.507343278686905,
    -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7
  ]
  let x = c[0]
  for (let i = 1; i < g + 2; i++) x += c[i] / (z + i)
  const t = z + g + 0.5
  return Math.sqrt(2 * Math.PI) * Math.pow(t, z + 0.5) * Math.exp(-t) * x
}

// ============================================================================
// Distance and Utilities
// ============================================================================

/** Euclidean distance between two points */
export function distance(a: Point2D, b: Point2D): number {
  return Math.sqrt((a.x - b.x) ** 2 + (a.y - b.y) ** 2)
}

/** Triangle area from vertices */
export function triangleArea(a: Point2D, b: Point2D, c: Point2D): number {
  return Math.abs((b.x - a.x) * (c.y - a.y) - (c.x - a.x) * (b.y - a.y)) / 2
}

/** Verify Delaunay property: no point is inside any circumcircle */
export function verifyDelaunayProperty(points: Point2D[], triangles: Triangle[]): boolean {
  for (const tri of triangles) {
    const cc = circumcenter(points[tri.p1], points[tri.p2], points[tri.p3])
    if (cc === null) continue
    const r = distance(cc, points[tri.p1])
    for (let i = 0; i < points.length; i++) {
      if (i === tri.p1 || i === tri.p2 || i === tri.p3) continue
      if (distance(cc, points[i]) < r - 1e-10) return false
    }
  }
  return true
}

// ============================================================================
// Theorems
// ============================================================================

export function runDiscreteGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // Convex hull
  results.push({
    name: 'convex_hull_triangle',
    result: (() => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0, y: 1 }, { x: 0.25, y: 0.25 }]
      const hull = convexHull(pts)
      return hull.length === 3
    })()
  })

  results.push({
    name: 'convex_hull_square',
    result: (() => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 1, y: 1 }, { x: 0, y: 1 }, { x: 0.5, y: 0.5 }]
      const hull = convexHull(pts)
      return hull.length === 4
    })()
  })

  results.push({
    name: 'convex_hull_area',
    result: (() => {
      const pts: Point2D[] = [{ x: 0, y: 0 }, { x: 2, y: 0 }, { x: 0, y: 2 }, { x: 1, y: 1 }]
      const hull = convexHull(pts)
      const area = polygonArea(hull)
      return Math.abs(area - 2) < 1e-10
    })()
  })

  results.push({
    name: 'point_in_hull',
    result: (() => {
      const hull: Point2D[] = [{ x: 0, y: 0 }, { x: 2, y: 0 }, { x: 2, y: 2 }, { x: 0, y: 2 }]
      return pointInConvexPolygon({ x: 1, y: 1 }, hull) && !pointInConvexPolygon({ x: 3, y: 3 }, hull)
    })()
  })

  // Delaunay
  results.push({
    name: 'delaunay_basic',
    result: (() => {
      const pts: Point2D[] = [
        { x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0, y: 1 }, { x: 1, y: 1 }
      ]
      const tri = delaunayTriangulation(pts)
      return tri.length === 2
    })()
  })

  results.push({
    name: 'delaunay_property',
    result: (() => {
      const pts: Point2D[] = [
        { x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0.5, y: 1 }, { x: 2, y: 0.5 }
      ]
      const tri = delaunayTriangulation(pts)
      return verifyDelaunayProperty(pts, tri)
    })()
  })

  // Voronoi
  results.push({
    name: 'voronoi_cells_count',
    result: (() => {
      const pts: Point2D[] = [
        { x: 0, y: 0 }, { x: 2, y: 0 }, { x: 1, y: 2 }
      ]
      const cells = voronoiDiagram(pts)
      return cells.length === 3
    })()
  })

  // Minkowski
  results.push({
    name: 'minkowski_positive',
    result: minkowskiTheoremCheck(10, 1, 2) // 10 > 4*1
  })

  results.push({
    name: 'minkowski_negative',
    result: !minkowskiTheoremCheck(3, 1, 2) // 3 < 4*1
  })

  // Lattice
  results.push({
    name: 'lattice_det_unit',
    result: (() => {
      const basis: [Point2D, Point2D] = [{ x: 1, y: 0 }, { x: 0, y: 1 }]
      return Math.abs(latticeDeterminant(basis) - 1) < 1e-10
    })()
  })

  results.push({
    name: 'sphere_packing_2d',
    result: (() => {
      // Hexagonal close packing density in 2D is pi/(2*sqrt(3)) ≈ 0.9069
      const density = spherePackingDensity(Math.sqrt(3) / 2, 0.5, 2)
      return Math.abs(density - Math.PI / (2 * Math.sqrt(3))) < 1e-8
    })()
  })

  // Circumcenter
  results.push({
    name: 'circumcenter_unit_triangle',
    result: (() => {
      const cc = circumcenter({ x: 0, y: 0 }, { x: 1, y: 0 }, { x: 0.5, y: Math.sqrt(3) / 2 })
      if (cc === null) return false
      return Math.abs(cc.x - 0.5) < 1e-10 && Math.abs(cc.y - Math.sqrt(3) / 6) < 1e-10
    })()
  })

  return results
}
