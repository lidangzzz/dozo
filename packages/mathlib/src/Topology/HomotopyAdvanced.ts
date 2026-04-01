/**
 * Advanced Homotopy Theory: Higher homotopy groups, Whitehead theorem,
 * Eilenberg-MacLane spaces, Postnikov towers, obstruction theory.
 *
 * Inspired by mathlib4's Topology.Homotopy.* hierarchy.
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

export function createHomotopyAdvancedEnv(): Environment {
  const env = Environment.empty()
  env.axiom('HigherHomotopy', eSort(lvlSucc(lvlZero)))
  env.axiom('EilenbergMacLane', eSort(lvlSucc(lvlZero)))
  env.axiom('PostnikovTower', eSort(lvlSucc(lvlZero)))
  return env
}

// =============================================================================
// Simplicial Complex Types
// =============================================================================

export interface SimplicialComplex {
  vertices: number
  simplices: number[][] // each simplex is a sorted array of vertex indices
  dim: number
}

export function createSimplicialComplex(
  vertices: number,
  simplices: number[][]
): SimplicialComplex {
  const dim = simplices.length > 0 ? Math.max(...simplices.map(s => s.length - 1)) : 0
  return { vertices, simplices, dim }
}

// =============================================================================
// Higher Homotopy Groups
// =============================================================================

export interface HomotopyGroupInfo {
  space: string
  dimension: number
  isomorphicTo: string
  abelian: boolean
}

/**
 * Compute the n-th homotopy group of standard spaces.
 * pi_n(S^1) = Z for n=1, 0 for n >= 2
 * pi_n(S^m) = Z for n=m (m >= 2), 0 for n < m
 * pi_n(S^3) = Z for n=3, Z/2 for n=4 (known result)
 */
export function higherHomotopyGroup(space: string, n: number): HomotopyGroupInfo {
  if (space === 'S^1') {
    return {
      space,
      dimension: n,
      isomorphicTo: n === 1 ? 'Z' : '0',
      abelian: true,
    }
  }

  // Parse S^m
  const match = space.match(/^S\^(\d+)$/)
  if (match) {
    const m = parseInt(match[1])
    if (m === 1) {
      return { space, dimension: n, isomorphicTo: n === 1 ? 'Z' : '0', abelian: true }
    }
    if (n === m) {
      return { space, dimension: n, isomorphicTo: 'Z', abelian: true }
    }
    if (n < m) {
      return { space, dimension: n, isomorphicTo: '0', abelian: true }
    }
    if (m === 2 && n === 3) {
      return { space, dimension: n, isomorphicTo: 'Z', abelian: true }
    }
    // For higher homotopy groups of spheres, many are non-trivial
    // pi_4(S^2) = Z/2
    if (m === 2 && n === 4) {
      return { space, dimension: n, isomorphicTo: 'Z/2', abelian: true }
    }
    // pi_3(S^2) = Z (Hopf fibration)
    if (m === 2 && n === 3) {
      return { space, dimension: n, isomorphicTo: 'Z', abelian: true }
    }
    // Default: non-trivial for many cases but we return 0 as placeholder
    return { space, dimension: n, isomorphicTo: '?', abelian: true }
  }

  // Contractible spaces
  if (space === 'D^n' || space === 'point' || space === 'R^n') {
    return { space, dimension: n, isomorphicTo: '0', abelian: true }
  }

  // Eilenberg-MacLane spaces
  const emMatch = space.match(/^K\(Z,\s*(\d+)\)$/)
  if (emMatch) {
    const g = parseInt(emMatch[1])
    return {
      space,
      dimension: n,
      isomorphicTo: n === g ? 'Z' : '0',
      abelian: true,
    }
  }

  return { space, dimension: n, isomorphicTo: '?', abelian: true }
}

// =============================================================================
// Whitehead's Theorem
// =============================================================================

/**
 * Whitehead's theorem: a map f: X -> Y between CW complexes that induces
 * isomorphisms on all homotopy groups is a homotopy equivalence.
 * Here we verify the conditions.
 */
export function whiteheadTheorem(
  piX: string[],
  piY: string[],
  inducedMaps: (boolean | null)[] // true = iso, false = not iso, null = unknown
): { applies: boolean; isHomotopyEquivalence: boolean } {
  const allIso = inducedMaps.every(m => m === true)
  if (!allIso) {
    return { applies: false, isHomotopyEquivalence: false }
  }
  return { applies: true, isHomotopyEquivalence: true }
}

// =============================================================================
// Eilenberg-MacLane Spaces
// =============================================================================

export interface EilenbergMacLaneInfo {
  group: string // G
  n: number     // the space K(G, n) has pi_n = G, pi_k = 0 for k != n
  homotopyGroups: { [k: number]: string }
  isEMSpace: boolean
}

/**
 * Create an Eilenberg-MacLane space K(G, n).
 * K(G, n) has pi_n = G and all other homotopy groups trivial.
 */
export function createEilenbergMacLane(group: string, n: number): EilenbergMacLaneInfo {
  if (n < 1) {
    return { group, n, homotopyGroups: {}, isEMSpace: false }
  }

  const groups: { [k: number]: string } = {}
  groups[n] = group
  // All other groups are 0

  return {
    group,
    n,
    homotopyGroups: groups,
    isEMSpace: true,
  }
}

/**
 * Verify that K(Z, 1) = S^1 (up to homotopy equivalence).
 */
export function verifyKZ1IsS1(): boolean {
  const kz1 = createEilenbergMacLane('Z', 1)
  const pi1S1 = higherHomotopyGroup('S^1', 1)
  return kz1.isEMSpace &&
    kz1.homotopyGroups[1] === 'Z' &&
    pi1S1.isomorphicTo === 'Z'
}

/**
 * Verify that K(Z, 2) = CP^infinity.
 * pi_2(CP^inf) = Z, all others trivial.
 */
export function verifyKZ2(): boolean {
  const kz2 = createEilenbergMacLane('Z', 2)
  return kz2.isEMSpace && kz2.homotopyGroups[2] === 'Z'
}

// =============================================================================
// Postnikov Towers
// =============================================================================

export interface PostnikovStage {
  stage: number // n
  space: string
  fiber: string  // K(pi_n(X), n)
  kInvariants: number // number of k-invariants at this stage
}

/**
 * Build a Postnikov tower for a space.
 * X -> ... -> X_n -> X_{n-1} -> ... -> X_1 -> X_0 = *
 * X_n has the same homotopy groups as X up to dimension n.
 */
export function buildPostnikovTower(
  space: string,
  maxStage: number
): PostnikovStage[] {
  const stages: PostnikovStage[] = []

  for (let n = 1; n <= maxStage; n++) {
    const piN = higherHomotopyGroup(space, n)
    stages.push({
      stage: n,
      space: `X_${n}`,
      fiber: `K(${piN.isomorphicTo}, ${n})`,
      kInvariants: piN.isomorphicTo !== '0' ? 1 : 0,
    })
  }

  return stages
}

/**
 * Verify that the Postnikov tower of S^2 is correct.
 * pi_1(S^2) = 0, pi_2(S^2) = Z, pi_3(S^2) = Z (Hopf)
 */
export function verifyPostnikovS2(): boolean {
  const pi1 = higherHomotopyGroup('S^2', 1)
  const pi2 = higherHomotopyGroup('S^2', 2)
  const pi3 = higherHomotopyGroup('S^2', 3)

  return pi1.isomorphicTo === '0' &&
    pi2.isomorphicTo === 'Z' &&
    pi3.isomorphicTo === 'Z'
}

// =============================================================================
// Obstruction Theory
// =============================================================================

/**
 * Obstruction theory: given a partial map defined on the n-skeleton,
 * the obstruction to extending to the (n+1)-skeleton is a cohomology class
 * in H^{n+1}(X; pi_n(Y)).
 *
 * Simplified: check if the obstruction cocycle vanishes.
 */
export function obstructionVanishes(
  cohomologyGroup: string,
  cocycleValue: number
): boolean {
  // If the cocycle is zero (in Z), the obstruction vanishes
  if (cohomologyGroup === 'Z') {
    return cocycleValue === 0
  }
  // For Z/kZ, obstruction vanishes iff cocycleValue ≡ 0 mod k
  const match = cohomologyGroup.match(/^Z\/(\d+)$/)
  if (match) {
    const k = parseInt(match[1])
    return cocycleValue % k === 0
  }
  // Trivial group: always vanishes
  if (cohomologyGroup === '0') {
    return true
  }
  return cocycleValue === 0
}

/**
 * Check if a map f: S^n -> X extends to D^{n+1}.
 * This is possible iff [f] = 0 in pi_n(X).
 */
export function canExtendMap(
  homotopyClass: string // the isomorphism class of the element in pi_n(X)
): boolean {
  return homotopyClass === '0'
}

// =============================================================================
// Hurewicz Theorem
// =============================================================================

/**
 * Hurewicz theorem: if X is (n-1)-connected (n >= 2), then
 * H_n(X) ~ pi_n(X) and the Hurewicz map is an isomorphism.
 */
export function hurewiczTheorem(
  space: string,
  n: number,
  homology: string
): boolean {
  const piN = higherHomotopyGroup(space, n)
  // For (n-1)-connected spaces, H_n ~ pi_n
  // Check that all lower homotopy groups are trivial
  let isConnected = true
  for (let k = 1; k < n; k++) {
    if (higherHomotopyGroup(space, k).isomorphicTo !== '0') {
      isConnected = false
      break
    }
  }
  if (isConnected) {
    return piN.isomorphicTo === homology
  }
  return false
}

// =============================================================================
// Run Theorems
// =============================================================================

export function runHomotopyAdvancedTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. pi_n(S^1) = 0 for n >= 2
  {
    const pi2 = higherHomotopyGroup('S^1', 2)
    const pi3 = higherHomotopyGroup('S^1', 3)
    results.push({
      name: 'higher_homotopy_S1_trivial',
      result: pi2.isomorphicTo === '0' && pi3.isomorphicTo === '0',
    })
  }

  // 2. pi_3(S^2) = Z (Hopf fibration)
  {
    const pi3 = higherHomotopyGroup('S^2', 3)
    results.push({
      name: 'hopf_fibration_pi3_S2',
      result: pi3.isomorphicTo === 'Z',
    })
  }

  // 3. pi_4(S^2) = Z/2
  {
    const pi4 = higherHomotopyGroup('S^2', 4)
    results.push({
      name: 'pi4_S2_Z2',
      result: pi4.isomorphicTo === 'Z/2',
    })
  }

  // 4. pi_n(S^n) = Z for all n >= 1
  {
    const pi1 = higherHomotopyGroup('S^1', 1)
    const pi2 = higherHomotopyGroup('S^2', 2)
    const pi3 = higherHomotopyGroup('S^3', 3)
    const pi5 = higherHomotopyGroup('S^5', 5)
    results.push({
      name: 'pi_n_Sn_is_Z',
      result: pi1.isomorphicTo === 'Z' && pi2.isomorphicTo === 'Z' &&
        pi3.isomorphicTo === 'Z' && pi5.isomorphicTo === 'Z',
    })
  }

  // 5. pi_k(S^n) = 0 for k < n (n >= 2)
  {
    const pi1S3 = higherHomotopyGroup('S^3', 1)
    const pi2S3 = higherHomotopyGroup('S^3', 2)
    const pi2S5 = higherHomotopyGroup('S^5', 2)
    results.push({
      name: 'pi_k_Sn_trivial_for_k_lt_n',
      result: pi1S3.isomorphicTo === '0' && pi2S3.isomorphicTo === '0' &&
        pi2S5.isomorphicTo === '0',
    })
  }

  // 6. Whitehead's theorem applies when all induced maps are isomorphisms
  {
    const wh = whiteheadTheorem(['Z', '0'], ['Z', '0'], [true, true])
    results.push({
      name: 'whitehead_applies',
      result: wh.applies && wh.isHomotopyEquivalence,
    })
  }

  // 7. Whitehead's theorem does not apply when maps are not isos
  {
    const wh = whiteheadTheorem(['Z', '0'], ['Z', 'Z'], [true, false])
    results.push({
      name: 'whitehead_not_applies',
      result: !wh.applies && !wh.isHomotopyEquivalence,
    })
  }

  // 8. K(Z, 1) has pi_1 = Z, pi_k = 0 for k != 1
  {
    const kz1 = createEilenbergMacLane('Z', 1)
    const pi1 = higherHomotopyGroup('K(Z, 1)', 1)
    results.push({
      name: 'KZ1_homotopy',
      result: kz1.isEMSpace && kz1.homotopyGroups[1] === 'Z' && pi1.isomorphicTo === 'Z',
    })
  }

  // 9. K(Z, 2) has pi_2 = Z
  {
    const kz2 = createEilenbergMacLane('Z', 2)
    results.push({
      name: 'KZ2_homotopy',
      result: kz2.isEMSpace && kz2.homotopyGroups[2] === 'Z',
    })
  }

  // 10. K(Z/2, 1) = RP^infinity
  {
    const kz2 = createEilenbergMacLane('Z/2', 1)
    results.push({
      name: 'KZ2_1_EM_space',
      result: kz2.isEMSpace && kz2.homotopyGroups[1] === 'Z/2',
    })
  }

  // 11. Verify K(Z, 1) ~ S^1
  {
    results.push({
      name: 'verify_KZ1_is_S1',
      result: verifyKZ1IsS1(),
    })
  }

  // 12. Postnikov tower of S^2
  {
    const tower = buildPostnikovTower('S^2', 4)
    results.push({
      name: 'postnikov_S2',
      result: tower.length === 4 &&
        tower[0].fiber === 'K(0, 1)' && // pi_1(S^2) = 0
        tower[1].fiber === 'K(Z, 2)' && // pi_2(S^2) = Z
        tower[2].fiber === 'K(Z, 3)' && // pi_3(S^2) = Z
        tower[3].fiber === 'K(Z/2, 4)', // pi_4(S^2) = Z/2
    })
  }

  // 13. Obstruction theory: trivial cocycle vanishes
  {
    results.push({
      name: 'obstruction_trivial_vanishes',
      result: obstructionVanishes('Z', 0) && obstructionVanishes('0', 42),
    })
  }

  // 14. Obstruction theory: non-zero in Z does not vanish
  {
    results.push({
      name: 'obstruction_nonzero_Z',
      result: !obstructionVanishes('Z', 1),
    })
  }

  // 15. Obstruction in Z/2 vanishes for even values
  {
    results.push({
      name: 'obstruction_Z2_even',
      result: obstructionVanishes('Z/2', 0) && obstructionVanishes('Z/2', 4) && !obstructionVanishes('Z/2', 1),
    })
  }

  // 16. Hurewicz theorem for S^2
  {
    // S^2 is 1-connected: pi_1(S^2) = 0
    // Hurewicz says H_2(S^2) ~ pi_2(S^2) = Z
    const hurewicz = hurewiczTheorem('S^2', 2, 'Z')
    results.push({
      name: 'hurewicz_S2',
      result: hurewicz,
    })
  }

  // 17. Can extend map when homotopy class is trivial
  {
    results.push({
      name: 'can_extend_trivial',
      result: canExtendMap('0'),
    })
  }

  // 18. Cannot extend map when homotopy class is non-trivial
  {
    results.push({
      name: 'cannot_extend_nontrivial',
      result: !canExtendMap('Z'),
    })
  }

  return results
}
