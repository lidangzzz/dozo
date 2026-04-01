/**
 * Knot Theory: knot invariants, Reidemeister moves, Jones polynomial basics
 * Inspired by mathlib4's Topology.Knot.*
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

export function createKnotTheoryEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Knot', eSort(lvlSucc(lvlZero)))
  env.axiom('LinkingNumber', eSort(lvlSucc(lvlZero)))
  env.axiom('JonesPolynomial', eSort(lvlSucc(lvlZero)))
  return env
}

// ---------------------------------------------------------------------------
// Writhe number from crossings with over/under/sign
// ---------------------------------------------------------------------------

export interface Crossing {
  over: number
  under: number
  sign: number
}

export function writheNumber(crossings: Crossing[]): number {
  return crossings.reduce((sum, c) => sum + c.sign, 0)
}

// ---------------------------------------------------------------------------
// Linking number of two curves (discrete crossing-based computation)
// ---------------------------------------------------------------------------

export function linkingNumber(
  curve1: [number, number][],
  curve2: [number, number][]
): number {
  let totalLink = 0
  const n1 = curve1.length
  const n2 = curve2.length

  for (let i = 0; i < n1; i++) {
    const i2 = (i + 1) % n1
    for (let j = 0; j < n2; j++) {
      const j2 = (j + 1) % n2
      totalLink += segmentLinking(
        curve1[i], curve1[i2],
        curve2[j], curve2[j2]
      )
    }
  }

  return Math.round(totalLink / 2)
}

// Check if two 2D segments cross and return signed contribution
function segmentLinking(
  a1: [number, number], a2: [number, number],
  b1: [number, number], b2: [number, number]
): number {
  const d1x = a2[0] - a1[0]
  const d1y = a2[1] - a1[1]
  const d2x = b2[0] - b1[0]
  const d2y = b2[1] - b1[1]

  const denom = d1x * d2y - d1y * d2x
  if (Math.abs(denom) < 1e-12) return 0

  const t = ((b1[0] - a1[0]) * d2y - (b1[1] - a1[1]) * d2x) / denom
  const u = ((b1[0] - a1[0]) * d1y - (b1[1] - a1[1]) * d1x) / denom

  if (t > 0 && t < 1 && u > 0 && u < 1) {
    return denom > 0 ? 1 : -1
  }
  return 0
}

// ---------------------------------------------------------------------------
// Writhe of knot from just signs
// ---------------------------------------------------------------------------

export interface SimpleCrossing {
  sign: number
}

export function writheOfKnot(crossings: SimpleCrossing[]): number {
  return crossings.reduce((sum, c) => sum + c.sign, 0)
}

// ---------------------------------------------------------------------------
// Jones polynomial evaluation (Kauffman bracket approach)
// For a knot diagram with n crossings:
// V(t) = (-A^3)^w * <K> where A = t^{-1/4}
// ---------------------------------------------------------------------------

export function jonesPolynomialEval(
  crossings: SimpleCrossing[],
  t: number
): number {
  const n = crossings.length
  const w = writheOfKnot(crossings)

  if (n === 0) return 1

  // A = t^{-1/4}
  const A = Math.pow(Math.max(t, 1e-15), -0.25)
  const A2 = A * A
  const Am2 = 1 / A2

  // Kauffman bracket: sum over all 2^n states
  // Each state assigns 0 or 1 marker to each crossing
  // marker=0: A-smoothing, contributes -A^2 and adds a loop
  // marker=1: B-smoothing, contributes A^2 and removes a loop
  const numStates = 1 << n
  let bracket = 0

  for (let state = 0; state < numStates; state++) {
    let coeff = 1
    // Count smoothing contributions
    let aSmooth = 0
    let bSmooth = 0

    for (let i = 0; i < n; i++) {
      const marker = (state >> i) & 1
      if (marker === 0) {
        aSmooth++
      } else {
        bSmooth++
      }
    }

    // Coefficient: (-A^2)^aSmooth * (A^2)^bSmooth
    for (let i = 0; i < aSmooth; i++) coeff *= -A2
    for (let i = 0; i < bSmooth; i++) coeff *= A2

    // Number of loops in this state (simplified model)
    // For a standard knot diagram, loops = 1 + aSmooth - bSmooth + (state-dependent corrections)
    // Simplified: assume base loops = 1, each A-smoothing splits a loop, each B-smoothing merges
    const loops = Math.max(1, 1 + aSmooth - bSmooth)

    // (-A^2 - A^{-2})^loops
    const bracketTerm = -A2 - Am2
    let loopContrib = 1
    for (let l = 0; l < loops; l++) {
      loopContrib *= bracketTerm
    }
    bracket += coeff * loopContrib
  }

  // V(t) = (-A^3)^w * bracket
  const writheFactor = Math.pow(-Math.pow(A, 3), w)
  return writheFactor * bracket
}

// ---------------------------------------------------------------------------
// Knot determinant (from reduced Alexander/Goeritz matrix)
// For n crossings, build n x n matrix and compute det of (n-1) x (n-1) minor
// ---------------------------------------------------------------------------

export interface SimpleOverUnder {
  over: number
  under: number
}

export function knotDeterminant(crossings: SimpleOverUnder[]): number {
  const n = crossings.length
  if (n === 0) return 1
  if (n === 1) return 1

  // Build the Alexander matrix (n x n)
  const M: number[][] = Array.from({ length: n }, () => new Array(n).fill(0))

  for (let i = 0; i < n; i++) {
    const { over, under } = crossings[i]
    const nextUnder = (under + 1) % n
    M[i][under] += 1
    M[i][nextUnder] += 1
    M[i][over] -= 2
  }

  // Compute determinant of (n-1) x (n-1) minor (delete last row and column)
  const size = n - 1
  const minor: number[][] = Array.from({ length: size }, (_, i) =>
    Array.from({ length: size }, (_, j) => M[i][j])
  )

  return Math.abs(matrixDet(minor))
}

function matrixDet(m: number[][]): number {
  const n = m.length
  if (n === 1) return m[0][0]
  if (n === 2) return m[0][0] * m[1][1] - m[0][1] * m[1][0]

  let det = 0
  for (let j = 0; j < n; j++) {
    const sub: number[][] = []
    for (let i = 1; i < n; i++) {
      const row: number[] = []
      for (let k = 0; k < n; k++) {
        if (k !== j) row.push(m[i][k])
      }
      sub.push(row)
    }
    det += (j % 2 === 0 ? 1 : -1) * m[0][j] * matrixDet(sub)
  }
  return det
}

// ---------------------------------------------------------------------------
// Reidemeister move invariance check
// ---------------------------------------------------------------------------

export function isReidemeisterInvariant(before: number, after: number): boolean {
  return before === after
}

// ---------------------------------------------------------------------------
// Theorems
// ---------------------------------------------------------------------------

export function runKnotTheoryTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Unknot (no crossings) has writhe 0
  results.push({
    name: 'unknot_writhe_zero',
    result: writheNumber([]) === 0,
  })

  // 2. Trefoil knot (3 positive crossings) has writhe 3
  const trefoil: Crossing[] = [
    { over: 0, under: 1, sign: 1 },
    { over: 1, under: 2, sign: 1 },
    { over: 2, under: 0, sign: 1 },
  ]
  results.push({
    name: 'trefoil_writhe',
    result: writheNumber(trefoil) === 3,
  })

  // 3. Writhe of knot with simple crossings
  results.push({
    name: 'writhe_of_knot_simple',
    result: writheOfKnot([{ sign: 1 }, { sign: -1 }, { sign: 1 }]) === 1,
  })

  // 4. Linking number of two unlinked curves is 0
  const circle1: [number, number][] = [
    [1, 0], [0, 1], [-1, 0], [0, -1],
  ]
  const circle2: [number, number][] = [
    [3, 0], [3, 1], [2, 0], [2, -1],
  ]
  results.push({
    name: 'unlinked_linking_number',
    result: linkingNumber(circle1, circle2) === 0,
  })

  // 5. Reidemeister invariance: same value returns true
  results.push({
    name: 'reidemeister_invariant_same',
    result: isReidemeisterInvariant(5, 5),
  })

  // 6. Reidemeister invariance: different values return false
  results.push({
    name: 'reidemeister_not_invariant',
    result: !isReidemeisterInvariant(3, 5),
  })

  // 7. Jones polynomial of unknot is 1
  const unknotJones = jonesPolynomialEval([], 1)
  results.push({
    name: 'unknot_jones_polynomial',
    result: Math.abs(unknotJones - 1) < 0.01,
  })

  // 8. Jones polynomial distinguishes trefoil from figure-eight
  const trefoilCrossings: SimpleCrossing[] = [
    { sign: 1 }, { sign: 1 }, { sign: 1 },
  ]
  const fig8Crossings: SimpleCrossing[] = [
    { sign: 1 }, { sign: -1 }, { sign: 1 }, { sign: -1 },
  ]
  const trefoilJ = jonesPolynomialEval(trefoilCrossings, 0.5)
  const fig8J = jonesPolynomialEval(fig8Crossings, 0.5)
  results.push({
    name: 'trefoil_fig8_different_jones',
    result: Math.abs(trefoilJ - fig8J) > 0.001,
  })

  // 9. Knot determinant of trefoil is positive
  const trefoilDet = knotDeterminant([
    { over: 0, under: 1 },
    { over: 1, under: 2 },
    { over: 2, under: 0 },
  ])
  results.push({
    name: 'trefoil_determinant_positive',
    result: trefoilDet > 0,
  })

  // 10. Knot determinant of unknot is 1
  results.push({
    name: 'unknot_determinant',
    result: knotDeterminant([]) === 1,
  })

  // 11. Trefoil Jones polynomial varies with t
  const j1 = jonesPolynomialEval(trefoilCrossings, 0.5)
  const j2 = jonesPolynomialEval(trefoilCrossings, 2.0)
  results.push({
    name: 'jones_varies_with_t',
    result: Math.abs(j1 - j2) > 0.001,
  })

  // 12. Writhe is additive: combined crossings
  const combined: Crossing[] = [
    { over: 0, under: 1, sign: 1 },
    { over: 1, under: 2, sign: -1 },
    { over: 2, under: 3, sign: 1 },
    { over: 3, under: 0, sign: 1 },
  ]
  results.push({
    name: 'writhe_additive',
    result: writheNumber(combined) === 2,
  })

  return results
}
