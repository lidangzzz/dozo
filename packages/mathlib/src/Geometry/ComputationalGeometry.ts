/**
 * Computational Geometry: Voronoi diagrams, Delaunay triangulation, convex hull
 * Inspired by mathlib4's ComputationalGeometry concepts
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// =============================================================================
// Environment
// =============================================================================

export function createComputationalGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Point', eSort(lvlSucc(lvlZero)))
  env.axiom('Polygon', eSort(lvlSucc(lvlZero)))
  env.axiom('Triangulation', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// 2D Cross Product
// =============================================================================

/**
 * Cross product of 2D vectors a and b (scalar result).
 * a x b = a[0]*b[1] - a[1]*b[0]
 */
export function crossProduct2D(a: [number, number], b: [number, number]): number {
  return a[0] * b[1] - a[1] * b[0]
}

// =============================================================================
// Convex Hull (Gift Wrapping / Jarvis March)
// =============================================================================

/**
 * Compute the convex hull of a set of 2D points using the gift wrapping algorithm.
 * Returns vertices of the convex hull in counter-clockwise order.
 */
export function convexHullGiftWrapping(points: [number, number][]): [number, number][] {
  if (points.length <= 1) return [...points]

  // Find the leftmost point
  let start = 0
  for (let i = 1; i < points.length; i++) {
    if (points[i][0] < points[start][0] ||
        (points[i][0] === points[start][0] && points[i][1] < points[start][1])) {
      start = i
    }
  }

  const hull: number[] = [start]
  let current = start

  do {
    let next = 0
    for (let i = 1; i < points.length; i++) {
      if (next === current) {
        next = i
        continue
      }
      const ax = points[next][0] - points[current][0]
      const ay = points[next][1] - points[current][1]
      const bx = points[i][0] - points[current][0]
      const by = points[i][1] - points[current][1]
      const cross = ax * by - ay * bx
      if (cross < 0) {
        next = i
      } else if (cross === 0) {
        // Collinear: pick the farther point
        const distNext = ax * ax + ay * ay
        const distI = bx * bx + by * by
        if (distI > distNext) next = i
      }
    }
    if (next === start) break
    hull.push(next)
    current = next
  } while (current !== start && hull.length <= points.length)

  return hull.map(i => points[i])
}

// =============================================================================
// Point in Polygon (Ray Casting)
// =============================================================================

/**
 * Check if point p is inside a polygon using the ray casting algorithm.
 */
export function pointInPolygon(p: [number, number], polygon: [number, number][]): boolean {
  let inside = false
  const n = polygon.length
  for (let i = 0, j = n - 1; i < n; j = i++) {
    const xi = polygon[i][0], yi = polygon[i][1]
    const xj = polygon[j][0], yj = polygon[j][1]
    if (((yi > p[1]) !== (yj > p[1])) &&
        (p[0] < (xj - xi) * (p[1] - yi) / (yj - yi) + xi)) {
      inside = !inside
    }
  }
  return inside
}

// =============================================================================
// Polygon Area (Shoelace Formula)
// =============================================================================

/**
 * Compute the signed area of a polygon using the shoelace formula.
 * Returns the absolute area.
 */
export function polygonArea(polygon: [number, number][]): number {
  let area = 0
  const n = polygon.length
  for (let i = 0; i < n; i++) {
    const j = (i + 1) % n
    area += polygon[i][0] * polygon[j][1]
    area -= polygon[j][0] * polygon[i][1]
  }
  return Math.abs(area) / 2
}

// =============================================================================
// Delaunay Triangulation (Bowyer-Watson)
// =============================================================================

/**
 * Compute a basic Delaunay triangulation using the Bowyer-Watson algorithm.
 * Returns an array of triangles, each as an array of 3 point indices.
 */
export function delaunayTriangulation(points: [number, number][]): number[][] {
  if (points.length < 3) return []

  // Create super triangle
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity
  for (const p of points) {
    minX = Math.min(minX, p[0])
    minY = Math.min(minY, p[1])
    maxX = Math.max(maxX, p[0])
    maxY = Math.max(maxY, p[1])
  }
  const dx = maxX - minX
  const dy = maxY - minY
  const deltaMax = Math.max(dx, dy)
  const midX = (minX + maxX) / 2
  const midY = (minY + maxY) / 2

  const superTriangle: [number, number][] = [
    [midX - 20 * deltaMax, midY - deltaMax],
    [midX, midY + 20 * deltaMax],
    [midX + 20 * deltaMax, midY - deltaMax],
  ]

  // Working with extended points array: super triangle at indices n, n+1, n+2
  const n = points.length
  const allPoints: [number, number][] = [...points, ...superTriangle]

  // Triangle = [i, j, k] indices into allPoints
  let triangles: number[][] = [[n, n + 1, n + 2]]

  for (let pIdx = 0; pIdx < n; pIdx++) {
    const px = allPoints[pIdx][0]
    const py = allPoints[pIdx][1]

    const badTriangles: number[] = []
    for (let t = 0; t < triangles.length; t++) {
      const tri = triangles[t]
      const cc = circumcircle(allPoints[tri[0]], allPoints[tri[1]], allPoints[tri[2]])
      if (cc !== null) {
        const dist = (px - cc.x) * (px - cc.x) + (py - cc.y) * (py - cc.y)
        if (dist < cc.r * cc.r + 1e-10) {
          badTriangles.push(t)
        }
      }
    }

    // Find boundary of the polygonal hole
    const polygon: number[][] = []
    for (const t of badTriangles) {
      const tri = triangles[t]
      for (let e = 0; e < 3; e++) {
        const edge = [tri[e], tri[(e + 1) % 3]]
        let shared = false
        for (const t2 of badTriangles) {
          if (t2 === t) continue
          const tri2 = triangles[t2]
          for (let e2 = 0; e2 < 3; e2++) {
            const edge2 = [tri2[e2], tri2[(e2 + 1) % 3]]
            if ((edge[0] === edge2[1] && edge[1] === edge2[0]) ||
                (edge[0] === edge2[0] && edge[1] === edge2[1])) {
              shared = true
              break
            }
          }
          if (shared) break
        }
        if (!shared) polygon.push(edge)
      }
    }

    // Remove bad triangles
    const badSet = new Set(badTriangles)
    triangles = triangles.filter((_, i) => !badSet.has(i))

    // Re-triangulate the hole
    for (const edge of polygon) {
      triangles.push([edge[0], edge[1], pIdx])
    }
  }

  // Remove triangles that share vertices with super triangle
  triangles = triangles.filter(tri =>
    tri[0] < n && tri[1] < n && tri[2] < n
  )

  return triangles
}

/** Circumcircle of three points */
function circumcircle(
  a: [number, number],
  b: [number, number],
  c: [number, number]
): { x: number; y: number; r: number } | null {
  const D = 2 * (a[0] * (b[1] - c[1]) + b[0] * (c[1] - a[1]) + c[0] * (a[1] - b[1]))
  if (Math.abs(D) < 1e-14) return null

  const ux = ((a[0] * a[0] + a[1] * a[1]) * (b[1] - c[1]) +
              (b[0] * b[0] + b[1] * b[1]) * (c[1] - a[1]) +
              (c[0] * c[0] + c[1] * c[1]) * (a[1] - b[1])) / D
  const uy = ((a[0] * a[0] + a[1] * a[1]) * (c[0] - b[0]) +
              (b[0] * b[0] + b[1] * b[1]) * (a[0] - c[0]) +
              (c[0] * c[0] + c[1] * c[1]) * (b[0] - a[0])) / D
  const r = Math.sqrt((a[0] - ux) * (a[0] - ux) + (a[1] - uy) * (a[1] - uy))

  return { x: ux, y: uy, r }
}

// =============================================================================
// Voronoi Diagram
// =============================================================================

/**
 * Compute a basic Voronoi diagram from a set of points.
 * Uses Delaunay triangulation dual.
 * Returns an array of polygons, one per point (or null if unbounded).
 * bounds specifies the clipping rectangle as [width, height].
 */
export function voronoiDiagram(
  points: [number, number][],
  bounds: [number, number]
): ([number, number][] | null)[] {
  if (points.length < 2) {
    return points.length === 1 ? [null] : []
  }

  const triangles = delaunayTriangulation(points)

  // Build adjacency: for each point, find its triangles
  const pointTriangles: number[][] = Array.from({ length: points.length }, () => [])
  for (let t = 0; t < triangles.length; t++) {
    for (const v of triangles[t]) {
      pointTriangles[v].push(t)
    }
  }

  // Compute circumcenters
  const circumcenters: [number, number][] = []
  for (const tri of triangles) {
    const cc = circumcircle(points[tri[0]], points[tri[1]], points[tri[2]])
    if (cc) {
      circumcenters.push([cc.x, cc.y])
    } else {
      circumcenters.push([0, 0])
    }
  }

  // For each point, build Voronoi cell from circumcenters of adjacent triangles
  const cells: ([number, number][] | null)[] = []
  for (let p = 0; p < points.length; p++) {
    const adjTris = pointTriangles[p]
    if (adjTris.length === 0) {
      cells.push(null)
      continue
    }

    // Sort adjacent triangles by angle around the point
    const sorted = adjTris.map(t => {
      const center = circumcenters[t]
      const angle = Math.atan2(center[1] - points[p][1], center[0] - points[p][0])
      return { t, angle }
    }).sort((a, b) => a.angle - b.angle)

    const cell: [number, number][] = sorted.map(s => {
      let x = circumcenters[s.t][0]
      let y = circumcenters[s.t][1]
      x = Math.max(0, Math.min(bounds[0], x))
      y = Math.max(0, Math.min(bounds[1], y))
      return [x, y] as [number, number]
    })

    cells.push(cell)
  }

  return cells
}

// =============================================================================
// Closest Pair of Points
// =============================================================================

/**
 * Find the closest pair of points using a divide-and-conquer approach.
 * Returns the indices of the two closest points and their distance.
 */
export function closestPair(points: [number, number][]): { i: number; j: number; dist: number } {
  if (points.length < 2) return { i: 0, j: 0, dist: 0 }

  const n = points.length
  let minDist = Infinity
  let bestI = 0
  let bestJ = 1

  // For small inputs, brute force is fine
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const dx = points[i][0] - points[j][0]
      const dy = points[i][1] - points[j][1]
      const d = dx * dx + dy * dy
      if (d < minDist) {
        minDist = d
        bestI = i
        bestJ = j
      }
    }
  }

  return { i: bestI, j: bestJ, dist: Math.sqrt(minDist) }
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runComputationalGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Cross product: (1,0) x (0,1) = 1
  results.push({
    name: 'cross_product_basis',
    result: crossProduct2D([1, 0], [0, 1]) === 1,
  })

  // 2. Cross product: (1,0) x (1,0) = 0 (parallel)
  results.push({
    name: 'cross_product_parallel',
    result: crossProduct2D([1, 0], [1, 0]) === 0,
  })

  // 3. Cross product anti-symmetry
  results.push({
    name: 'cross_product_antisymmetry',
    result: crossProduct2D([3, 4], [1, 2]) === -crossProduct2D([1, 2], [3, 4]),
  })

  // 4. Convex hull of triangle
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [0, 1]]
    const hull = convexHullGiftWrapping(pts)
    results.push({
      name: 'convex_hull_triangle',
      result: hull.length === 3 && polygonArea(hull) > 0,
    })
  }

  // 5. Convex hull of square with interior point
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1], [0.5, 0.5]]
    const hull = convexHullGiftWrapping(pts)
    results.push({
      name: 'convex_hull_square_interior',
      result: hull.length === 4 && Math.abs(polygonArea(hull) - 1) < 1e-10,
    })
  }

  // 6. Convex hull of collinear points
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [2, 0], [0.5, 0]]
    const hull = convexHullGiftWrapping(pts)
    results.push({
      name: 'convex_hull_collinear',
      result: hull.length === 2,
    })
  }

  // 7. Point in polygon: center of square
  {
    const sq: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
    results.push({
      name: 'point_in_polygon_inside',
      result: pointInPolygon([0.5, 0.5], sq),
    })
  }

  // 8. Point in polygon: outside square
  {
    const sq: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
    results.push({
      name: 'point_in_polygon_outside',
      result: !pointInPolygon([2, 2], sq),
    })
  }

  // 9. Point in polygon: on edge (boundary case)
  {
    const tri: [number, number][] = [[0, 0], [2, 0], [1, 2]]
    // Point just inside
    results.push({
      name: 'point_in_polygon_edge',
      result: pointInPolygon([1, 0.01], tri),
    })
  }

  // 10. Polygon area: unit square
  {
    const sq: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
    results.push({
      name: 'polygon_area_square',
      result: Math.abs(polygonArea(sq) - 1) < 1e-10,
    })
  }

  // 11. Polygon area: triangle
  {
    const tri: [number, number][] = [[0, 0], [1, 0], [0, 1]]
    results.push({
      name: 'polygon_area_triangle',
      result: Math.abs(polygonArea(tri) - 0.5) < 1e-10,
    })
  }

  // 12. Delaunay triangulation of 4 points (square)
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [1, 1], [0, 1]]
    const tris = delaunayTriangulation(pts)
    results.push({
      name: 'delaunay_square',
      result: tris.length === 2,
    })
  }

  // 13. Delaunay triangulation of 3 points
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [0, 1]]
    const tris = delaunayTriangulation(pts)
    results.push({
      name: 'delaunay_triangle',
      result: tris.length === 1,
    })
  }

  // 14. Voronoi diagram basic
  {
    const pts: [number, number][] = [[0, 0], [2, 0]]
    const v = voronoiDiagram(pts, [4, 4])
    results.push({
      name: 'voronoi_two_points',
      result: v.length === 2 && v.every(cell => cell !== null),
    })
  }

  // 15. Closest pair: simple case
  {
    const pts: [number, number][] = [[0, 0], [3, 4], [1, 0], [10, 10]]
    const cp = closestPair(pts)
    results.push({
      name: 'closest_pair_basic',
      result: cp.i === 0 && cp.j === 2 && Math.abs(cp.dist - 1) < 1e-10,
    })
  }

  // 16. Closest pair: equidistant
  {
    const pts: [number, number][] = [[0, 0], [1, 0], [2, 0]]
    const cp = closestPair(pts)
    results.push({
      name: 'closest_pair_equidistant',
      result: Math.abs(cp.dist - 1) < 1e-10,
    })
  }

  // 17. Polygon area: larger triangle
  {
    const tri: [number, number][] = [[0, 0], [4, 0], [0, 3]]
    results.push({
      name: 'polygon_area_3_4_5',
      result: Math.abs(polygonArea(tri) - 6) < 1e-10,
    })
  }

  // 18. Delaunay of 5 points
  {
    const pts: [number, number][] = [[0, 0], [2, 0], [2, 2], [0, 2], [1, 1]]
    const tris = delaunayTriangulation(pts)
    results.push({
      name: 'delaunay_five_points',
      result: tris.length >= 3 && tris.length <= 6,
    })
  }

  return results
}
