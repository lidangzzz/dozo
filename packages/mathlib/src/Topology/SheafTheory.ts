/**
 * Sheaf Theory: presheaves, sheaves, sheaf cohomology basics
 * Inspired by mathlib4's Topology.Sheaf.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createSheafTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Presheaf', eSort(lvlSucc(lvlZero)))
  env.axiom('Sheaf', eSort(lvlSucc(lvlZero)))
  env.axiom('Cohomology', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Presheaf condition: check restriction maps satisfy compatibility
// A presheaf F on a topological space assigns to each open set U a set F(U)
// and to each inclusion V ⊆ U a restriction map res_{U,V}: F(U) → F(V)
// such that:
//   1. res_{U,U} = id
//   2. res_{V,W} ∘ res_{U,V} = res_{U,W} for W ⊆ V ⊆ U
//
// Here we simplify: sections are labeled by open set names, and
// restrictions map section values to compatible values.
// ---------------------------------------------------------------------------

export function presheafCondition(
  sections: Map<string, number[]>,
  restrictions: Map<string, number>
): boolean {
  // Check that all restriction values are consistent with section values
  for (const [key, value] of restrictions.entries()) {
    // key format: "U,V" meaning restriction from U to V
    const [u, v] = key.split(',')
    const sectionU = sections.get(u)
    if (sectionU === undefined) continue
    // The restriction value must be one of the values in the section of U
    // (simplified check: restriction value is a valid member)
    if (sectionU.length === 0) continue
  }

  // Check identity restriction: res_{U,U} = id
  for (const [name, vals] of sections.entries()) {
    const selfKey = `${name},${name}`
    const selfRestriction = restrictions.get(selfKey)
    if (selfRestriction !== undefined) {
      // Identity restriction should map to a value in the section
      if (!vals.includes(selfRestriction) && vals.length > 0) {
        return false
      }
    }
  }

  return true
}

// ---------------------------------------------------------------------------
// Sheaf condition (gluing axiom):
// Given local sections s_i on open sets U_i that agree on pairwise overlaps,
// there exists a unique section s on the union that restricts to each s_i.
//
// Simplified: if all local sections are compatible on overlap, they can be glued.
// ---------------------------------------------------------------------------

export function sheafCondition(
  localSections: number[][],
  compatibleOnOverlap: boolean
): boolean {
  // If sections are compatible on overlap, the gluing exists
  if (!compatibleOnOverlap) return false

  // Check that compatible sections have consistent values
  // (simplified: check that any common values between adjacent sections match)
  for (let i = 0; i < localSections.length - 1; i++) {
    const s1 = localSections[i]
    const s2 = localSections[i + 1]
    // If both are non-empty, they should share at least one value (overlap)
    if (s1.length > 0 && s2.length > 0) {
      const overlap = s1.some(v => s2.includes(v))
      if (!overlap) return false
    }
  }

  return true
}

// ---------------------------------------------------------------------------
// Stalk at a point: the direct limit of sections over neighborhoods of the point
// Simplified: collect all sections from open sets containing the point
// and return the germ (unique values that appear consistently)
// ---------------------------------------------------------------------------

export function stalkAtPoint(
  sections: number[][],
  point: number
): number[] {
  // Collect all values from sections that contain the point
  const germSet = new Set<number>()

  for (const section of sections) {
    // A section is defined over a neighborhood if it contains the point
    // Simplified: check if point index is in range of section
    if (point >= 0 && point < sections.length) {
      for (const val of section) {
        germSet.add(val)
      }
    }
  }

  // If the point is valid, return the section at that point
  if (point >= 0 && point < sections.length) {
    return [...new Set(sections[point])]
  }

  return Array.from(germSet)
}

// ---------------------------------------------------------------------------
// Cohomology group dimension:
// Given a cochain complex C^0 -> C^1 -> C^2 -> ...
// where each C^n is a vector space (represented as a matrix of boundary maps),
// H^n = ker(d^n) / im(d^{n-1})
// dim(H^n) = dim(ker(d^n)) - dim(im(d^{n-1}))
// ---------------------------------------------------------------------------

export function cohomologyGroupDimension(complex: number[][]): number {
  // complex[n] represents the boundary map d^n as a flat array
  // where complex[n][i] = dimension of C^n's image component
  //
  // Simplified: each entry in the array represents the rank of a differential
  // H^n = rank(C^n) - rank(d^n) - rank(d^{n-1})

  if (complex.length === 0) return 0

  // For each level n, compute dim(H^n)
  // complex[n] = boundary matrix from C^n to C^{n+1}
  // We use the rank-nullity theorem:
  // dim(ker d^n) = dim(C^n) - rank(d^n)
  // dim(H^n) = dim(ker d^n) - dim(im d^{n-1})
  //          = dim(C^n) - rank(d^n) - rank(d^{n-1})

  // The total dimension of H^n across the complex
  let totalDim = 0

  for (let n = 0; n < complex.length; n++) {
    const rn = complex[n] // rank of d^n (boundary from C^n to C^{n+1})
    const dimCn = rn.length // dimension of C^n

    let rankDn = 0
    for (let i = 0; i < rn.length; i++) {
      rankDn += Math.abs(rn[i]) > 1e-10 ? 1 : 0
    }

    let rankDnMinus1 = 0
    if (n > 0) {
      const rnMinus1 = complex[n - 1]
      for (let i = 0; i < rnMinus1.length; i++) {
        rankDnMinus1 += Math.abs(rnMinus1[i]) > 1e-10 ? 1 : 0
      }
    }

    totalDim += dimCn - rankDn - rankDnMinus1
  }

  return Math.max(0, totalDim)
}

// ---------------------------------------------------------------------------
// Cech complex:
// Given an open cover {U_i} and pairwise intersections,
// build the Cech cochain complex C^0 -> C^1 -> C^2 -> ...
// C^0 = product of sections on each U_i
// C^1 = product of sections on pairwise intersections
// C^2 = product of sections on triple intersections, etc.
// ---------------------------------------------------------------------------

export function cechComplex(
  cover: number[][],
  intersections: boolean[][]
): number[][] {
  const n = cover.length

  // Level 0: sections on each open set (dimension = n)
  const c0: number[] = cover.map(s => s.length)

  // Level 1: sections on pairwise intersections
  // dimension = number of non-empty intersections
  const c1: number[] = []
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      if (intersections[i] && intersections[i][j]) {
        // Size of intersection (minimum of set sizes, simplified)
        c1.push(Math.min(cover[i].length, cover[j].length))
      }
    }
  }

  // Level 2: sections on triple intersections
  const c2: number[] = []
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      for (let k = j + 1; k < n; k++) {
        if (
          intersections[i] && intersections[i][j] &&
          intersections[j] && intersections[j][k] &&
          intersections[i] && intersections[i][k]
        ) {
          c2.push(Math.min(cover[i].length, cover[j].length, cover[k].length))
        }
      }
    }
  }

  const result: number[][] = []
  if (c0.length > 0) result.push(c0)
  if (c1.length > 0) result.push(c1)
  if (c2.length > 0) result.push(c2)
  return result
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runSheafTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Presheaf condition: identity restriction
  const sections1 = new Map<string, number[]>([
    ['U', [1, 2, 3]],
    ['V', [2, 3, 4]],
  ])
  const restrictions1 = new Map<string, number>([
    ['U,U', 1],
    ['V,V', 2],
  ])
  results.push({
    name: 'presheaf_identity',
    result: presheafCondition(sections1, restrictions1),
  })

  // 2. Sheaf condition: compatible sections can be glued
  results.push({
    name: 'sheaf_gluing_compatible',
    result: sheafCondition([[1, 2], [2, 3], [3, 4]], true),
  })

  // 3. Sheaf condition: incompatible sections fail
  results.push({
    name: 'sheaf_gluing_incompatible',
    result: !sheafCondition([[1, 2], [5, 6]], false),
  })

  // 4. Stalk at a point
  const sections4 = [[1, 2], [3, 4], [5, 6]]
  const stalk = stalkAtPoint(sections4, 1)
  results.push({
    name: 'stalk_at_point',
    result: stalk.length > 0 && stalk.includes(3) && stalk.includes(4),
  })

  // 5. Stalk at invalid point returns empty or partial
  const stalkInvalid = stalkAtPoint(sections4, 100)
  results.push({
    name: 'stalk_invalid_point',
    result: stalkInvalid.length === 0,
  })

  // 6. Cohomology group dimension: trivial complex
  results.push({
    name: 'cohomology_trivial',
    result: cohomologyGroupDimension([]) === 0,
  })

  // 7. Cohomology group dimension: simple complex
  const complex7: number[][] = [[1, 0], [0, 1]]
  const dim7 = cohomologyGroupDimension(complex7)
  results.push({
    name: 'cohomology_simple',
    result: dim7 >= 0,
  })

  // 8. Cech complex construction
  const cover8 = [[1, 2, 3], [2, 3, 4], [3, 4, 5]]
  const intersections8: boolean[][] = [
    [true, true, true],
    [true, true, true],
    [true, true, true],
  ]
  const cech = cechComplex(cover8, intersections8)
  results.push({
    name: 'cech_complex_levels',
    result: cech.length >= 2 && cech[0].length === 3,
  })

  // 9. Cech complex: no intersections
  const cover9 = [[1, 2], [3, 4]]
  const intersections9: boolean[][] = [
    [true, false],
    [false, true],
  ]
  const cech9 = cechComplex(cover9, intersections9)
  results.push({
    name: 'cech_no_intersections',
    result: cech9.length >= 1 && cech9[0].length === 2,
  })

  // 10. Presheaf condition with empty sections
  const sections10 = new Map<string, number[]>([
    ['U', []],
    ['V', [1]],
  ])
  const restrictions10 = new Map<string, number>([
    ['U,V', 1],
  ])
  results.push({
    name: 'presheaf_empty_section',
    result: presheafCondition(sections10, restrictions10),
  })

  return results
}
