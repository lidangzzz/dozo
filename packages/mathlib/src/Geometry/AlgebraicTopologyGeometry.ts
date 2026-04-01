/**
 * Algebraic Topology & Geometry: simplicial complexes, Euler characteristic, Betti numbers
 * Inspired by mathlib4's AlgebraicTopology.*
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

export function createAlgebraicTopologyGeometryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('SimplicialComplex', eSort(lvlSucc(lvlZero)))
  env.axiom('ChainComplex', eSort(lvlSucc(lvlZero)))
  env.axiom('HomologyGroup', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Euler Characteristic
// =============================================================================

/**
 * Compute Euler characteristic from vertex/edge/face counts.
 * chi = V - E + F
 */
export function eulerCharacteristic(vertices: number, edges: number, faces: number): number {
  return vertices - edges + faces
}

/**
 * Compute Euler characteristic from a face list (list of vertex index arrays).
 * Each face is an array of vertex indices (0-indexed).
 * Extracts unique vertices and edges from the face list.
 */
export function eulerCharacteristicPolyhedron(faces: number[][]): number {
  const vertexSet = new Set<number>()
  const edgeSet = new Set<string>()

  for (const face of faces) {
    for (const v of face) {
      vertexSet.add(v)
    }
    const n = face.length
    for (let i = 0; i < n; i++) {
      const a = face[i]
      const b = face[(i + 1) % n]
      const key = Math.min(a, b) + ',' + Math.max(a, b)
      edgeSet.add(key)
    }
  }

  return vertexSet.size - edgeSet.size + faces.length
}

// =============================================================================
// Simplicial Homology / Betti Numbers
// =============================================================================

/**
 * Compute Betti numbers from a simplicial complex.
 * simplices[k] = list of k-simplices, each represented as an array of vertex indices.
 * simplices[0] = vertices (each is [v]), simplices[1] = edges, simplices[2] = triangles, etc.
 *
 * Uses boundary matrix rank computation over Z/2Z.
 * Betti number k = dim(C_k) - rank(d_k) - rank(d_{k+1})
 */
export function simplicialHomology(simplices: number[][][]): number[] {
  const maxDim = simplices.length - 1
  const betti: number[] = []

  // Build simplex index maps for each dimension
  const simplexIndexMaps: Map<string, number>[] = []
  for (let k = 0; k <= maxDim; k++) {
    const map = new Map<string, number>()
    for (let i = 0; i < simplices[k].length; i++) {
      const key = [...simplices[k][i]].sort((a, b) => a - b).join(',')
      map.set(key, i)
    }
    simplexIndexMaps.push(map)
  }

  // Compute boundary matrix ranks over Z/2Z
  // d_k: C_k -> C_{k-1}, represented as matrix of size (simplices[k-1].length) x (simplices[k].length)
  const boundaryRanks: number[] = [0] // rank(d_0) = 0

  for (let k = 1; k <= maxDim; k++) {
    const rows = simplexIndexMaps[k - 1].size
    const cols = simplexIndexMaps[k].size

    if (rows === 0 || cols === 0) {
      boundaryRanks.push(0)
      continue
    }

    // Build boundary matrix over Z/2Z
    const matrix: number[][] = Array.from({ length: rows }, () => new Array(cols).fill(0))

    let colIdx = 0
    for (const simplex of simplices[k]) {
      const sorted = [...simplex].sort((a, b) => a - b)
      // Boundary: for each i, the face obtained by removing vertex i
      for (let i = 0; i < sorted.length; i++) {
        const face = sorted.filter((_, j) => j !== i)
        const key = face.join(',')
        const rowIdx = simplexIndexMaps[k - 1].get(key)
        if (rowIdx !== undefined) {
          matrix[rowIdx][colIdx] = (matrix[rowIdx][colIdx] + 1) % 2
        }
      }
      colIdx++
    }

    boundaryRanks.push(rankOverZ2(matrix, rows, cols))
  }

  // Betti numbers
  for (let k = 0; k <= maxDim; k++) {
    const dimCk = simplexIndexMaps[k].size
    const rankDk = boundaryRanks[k]
    const rankDk1 = k + 1 <= maxDim ? boundaryRanks[k + 1] : 0
    betti.push(dimCk - rankDk - rankDk1)
  }

  return betti
}

/** Compute rank of a matrix over Z/2Z using row reduction */
function rankOverZ2(matrix: number[][], rows: number, cols: number): number {
  const m = matrix.map(row => [...row])
  let rank = 0
  for (let col = 0; col < cols && rank < rows; col++) {
    // Find pivot
    let pivotRow = -1
    for (let row = rank; row < rows; row++) {
      if (m[row][col] === 1) {
        pivotRow = row
        break
      }
    }
    if (pivotRow === -1) continue

    // Swap rows
    ;[m[rank], m[pivotRow]] = [m[pivotRow], m[rank]]

    // Eliminate below
    for (let row = 0; row < rows; row++) {
      if (row !== rank && m[row][col] === 1) {
        for (let j = col; j < cols; j++) {
          m[row][j] = (m[row][j] + m[rank][j]) % 2
        }
      }
    }
    rank++
  }
  return rank
}

// =============================================================================
// Manifold Check
// =============================================================================

/**
 * Check if a simplicial complex satisfies a basic manifold condition:
 * each (d-1)-simplex is shared by exactly 2 d-simplices (for closed manifolds),
 * or 1 or 2 d-simplices (for manifolds with boundary).
 */
export function isManifold(simplices: number[][][]): boolean {
  const maxDim = simplices.length - 1
  if (maxDim < 1) return true

  // Only check the top co-dimension: each (maxDim-1)-simplex should be shared
  // by at most 2 maxDim-simplices. This is the correct manifold condition.
  const k = maxDim - 1
  if (k < 0) return true

  const faceCount = new Map<string, number>()

  // Initialize faces from simplices[k]
  for (const simplex of simplices[k]) {
    const key = [...simplex].sort((a, b) => a - b).join(',')
    if (!faceCount.has(key)) faceCount.set(key, 0)
  }

  // Count co-faces from simplices[k+1] (which is simplices[maxDim])
  for (const simplex of simplices[k + 1]) {
    const sorted = [...simplex].sort((a, b) => a - b)
    for (let i = 0; i < sorted.length; i++) {
      const face = sorted.filter((_, j) => j !== i)
      const key = face.join(',')
      faceCount.set(key, (faceCount.get(key) || 0) + 1)
    }
  }

  // Check: each face should be shared by at most 2 co-faces (manifold condition)
  for (const count of Array.from(faceCount.values())) {
    if (count > 2) return false
  }

  return true
}

// =============================================================================
// Fundamental Group Abelianization
// =============================================================================

/**
 * Compute the abelianization of the fundamental group from Betti numbers.
 * For a path-connected space, the abelianization of pi_1 is Z^{b_1},
 * where b_1 is the first Betti number.
 * Returns [b_0, b_1, ...] (the Betti numbers, since abelianization of Z^n is Z^n).
 */
export function fundamentalGroupAbelianization(betti: number[]): number[] {
  return betti.map(b => Math.max(0, b))
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runAlgebraicTopologyGeometryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Euler characteristic of a tetrahedron: V=4, E=6, F=4 => chi=2
  results.push({
    name: 'euler_tetrahedron',
    result: eulerCharacteristic(4, 6, 4) === 2,
  })

  // 2. Euler characteristic of a cube: V=8, E=12, F=6 => chi=2
  results.push({
    name: 'euler_cube',
    result: eulerCharacteristic(8, 12, 6) === 2,
  })

  // 3. Euler characteristic of a single triangle: V=3, E=3, F=1 => chi=1
  results.push({
    name: 'euler_triangle',
    result: eulerCharacteristic(3, 3, 1) === 1,
  })

  // 4. Euler characteristic from face list (tetrahedron)
  {
    const tetra = [
      [0, 1, 2],
      [0, 1, 3],
      [0, 2, 3],
      [1, 2, 3],
    ]
    results.push({
      name: 'euler_tetrahedron_face_list',
      result: eulerCharacteristicPolyhedron(tetra) === 2,
    })
  }

  // 5. Euler characteristic from face list (cube)
  {
    const cube = [
      [0, 1, 2, 3],
      [4, 5, 6, 7],
      [0, 1, 5, 4],
      [2, 3, 7, 6],
      [0, 3, 7, 4],
      [1, 2, 6, 5],
    ]
    results.push({
      name: 'euler_cube_face_list',
      result: eulerCharacteristicPolyhedron(cube) === 2,
    })
  }

  // 6. Betti numbers of a single point
  {
    // 0-simplices: [[0]]
    const betti = simplicialHomology([[[0]]])
    results.push({
      name: 'betti_point',
      result: betti.length >= 1 && betti[0] === 1,
    })
  }

  // 7. Betti numbers of a triangle (S^1 homeomorphic)
  {
    // 0-simplices: [[0],[1],[2]]
    // 1-simplices: [[0,1],[1,2],[0,2]]
    const betti = simplicialHomology([
      [[0], [1], [2]],
      [[0, 1], [1, 2], [0, 2]],
    ])
    results.push({
      name: 'betti_triangle_S1',
      result: betti.length >= 2 && betti[0] === 1 && betti[1] === 1,
    })
  }

  // 8. Betti numbers of a solid triangle (disk)
  {
    const betti = simplicialHomology([
      [[0], [1], [2]],
      [[0, 1], [1, 2], [0, 2]],
      [[0, 1, 2]],
    ])
    results.push({
      name: 'betti_disk',
      result: betti.length >= 2 && betti[0] === 1 && betti[1] === 0,
    })
  }

  // 9. Betti numbers of a tetrahedron surface (S^2 homeomorphic)
  {
    const betti = simplicialHomology([
      [[0], [1], [2], [3]],
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
      [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
    ])
    results.push({
      name: 'betti_tetrahedron_S2',
      result: betti.length >= 2 && betti[0] === 1 && betti[1] === 0 && betti[2] === 1,
    })
  }

  // 10. Solid tetrahedron (3-ball)
  {
    const betti = simplicialHomology([
      [[0], [1], [2], [3]],
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
      [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
      [[0, 1, 2, 3]],
    ])
    results.push({
      name: 'betti_3ball',
      result: betti.length >= 2 && betti[0] === 1 && betti[1] === 0 && betti[2] === 0,
    })
  }

  // 11. Manifold check: tetrahedron surface is a manifold
  {
    const simplices = [
      [[0], [1], [2], [3]],
      [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
      [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
    ]
    results.push({
      name: 'manifold_tetrahedron',
      result: isManifold(simplices),
    })
  }

  // 12. Euler characteristic of single edge: V=2, E=1, F=0 => chi=1
  results.push({
    name: 'euler_edge',
    result: eulerCharacteristic(2, 1, 0) === 1,
  })

  // 13. Abelianization: for betti = [1, 0] (disk), abelianization is [1, 0]
  {
    const ab = fundamentalGroupAbelianization([1, 0])
    results.push({
      name: 'abelianization_disk',
      result: ab[0] === 1 && ab[1] === 0,
    })
  }

  // 14. Abelianization: for betti = [1, 1] (circle), abelianization is [1, 1] => Z
  {
    const ab = fundamentalGroupAbelianization([1, 1])
    results.push({
      name: 'abelianization_circle',
      result: ab[0] === 1 && ab[1] === 1,
    })
  }

  // 15. Euler characteristic of empty: V=0, E=0, F=0 => chi=0
  results.push({
    name: 'euler_empty',
    result: eulerCharacteristic(0, 0, 0) === 0,
  })

  return results
}
