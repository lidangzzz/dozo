/**
 * Riemann Surfaces: branched covers, uniformization, meromorphic functions, genus computation.
 * Inspired by mathlib4's Geometry.RiemannSurfaces.*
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

export function createRiemannSurfacesEnv(): Environment {
  const env = Environment.empty()
  env.axiom('RiemannSurface', eSort(lvlSucc(lvlZero)))
  env.axiom('BranchedCover', eSort(lvlSucc(lvlZero)))
  env.axiom('Uniformization', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Riemann Surface Representation
// ============================================================================

export interface RiemannSurfaceData {
  name: string
  genus: number
  sheets: number                    // number of sheets in branched cover
  branchPoints: number[]            // branch point positions (complex plane coords as pairs)
  branchIndices: number[]           // ramification indices at each branch point
}

// ============================================================================
// Genus Computation
// ============================================================================

/**
 * Compute the genus of a compact Riemann surface using the Riemann-Hurwitz formula.
 * Given a branched cover of the Riemann sphere with degree n, branch points b_i
 * with ramification indices e_i:
 *   2g - 2 = n(2*0 - 2) + sum_i (e_i - 1)
 *   2g - 2 = -2n + sum_i (e_i - 1)
 *   g = 1 - n + (1/2) * sum_i (e_i - 1)
 */
export function genusByRiemannHurwitz(
  degree: number,
  ramificationIndices: number[]
): number {
  const totalRamification = ramificationIndices.reduce((sum, e) => sum + (e - 1), 0)
  const genus = 1 - degree + totalRamification / 2
  return Math.round(genus * 100) / 100  // Round to avoid floating point
}

/**
 * Compute genus using Euler characteristic.
 * For a triangulation of a surface: chi = V - E + F, and g = (2 - chi) / 2.
 */
export function genusFromEulerCharacteristic(
  vertices: number,
  edges: number,
  faces: number
): number {
  const chi = vertices - edges + faces
  return (2 - chi) / 2
}

/**
 * Compute genus from the degree of the canonical divisor.
 * g = (deg K + 2) / 2 where K is the canonical divisor.
 */
export function genusFromCanonicalDegree(degK: number): number {
  return (degK + 2) / 2
}

// ============================================================================
// Branched Covers
// ============================================================================

/**
 * Create a branched cover description for w^n = f(z).
 * The algebraic curve w^n = prod(z - a_i)^{m_i} defines a Riemann surface.
 */
export function algebraicBranchedCover(
  n: number,
  branchData: { point: number; multiplicity: number }[]
): RiemannSurfaceData {
  const branchPoints = branchData.map(d => d.point)
  const ramificationIndices = branchData.map(d => {
    // Ramification index: gcd of n and multiplicity determines branching
    return n / gcd(n, d.multiplicity)
  })

  const genus = genusByRiemannHurwitz(n, ramificationIndices)

  return {
    name: `w^${n} cover`,
    genus,
    sheets: n,
    branchPoints,
    branchIndices: ramificationIndices,
  }
}

function gcd(a: number, b: number): number {
  a = Math.abs(Math.round(a))
  b = Math.abs(Math.round(b))
  while (b !== 0) {
    const t = b
    b = a % b
    a = t
  }
  return a
}

// ============================================================================
// Uniformization
// ============================================================================

/**
 * Uniformization theorem: every simply connected Riemann surface is conformally
 * equivalent to one of three: the sphere, the plane, or the disc.
 *
 * For surfaces of genus g:
 *   g = 0: conformal to the Riemann sphere (universal cover: sphere)
 *   g = 1: conformal to a torus C/Lambda (universal cover: plane)
 *   g >= 2: hyperbolic (universal cover: upper half plane / disc)
 */
export function uniformizationType(genus: number): 'sphere' | 'plane' | 'disc' {
  if (genus === 0) return 'sphere'
  if (genus === 1) return 'plane'
  return 'disc'
}

/**
 * Compute the universal cover and deck transformation group.
 */
export function universalCover(genus: number): {
  cover: 'sphere' | 'plane' | 'disc'
  groupType: 'trivial' | 'lattice' | 'fuchsian'
  automorphisms: number  // order of automorphism group (for small genus)
} {
  if (genus === 0) {
    return { cover: 'sphere', groupType: 'trivial', automorphisms: Infinity }
  }
  if (genus === 1) {
    return { cover: 'plane', groupType: 'lattice', automorphisms: Infinity }
  }
  return { cover: 'disc', groupType: 'fuchsian', automorphisms: genus === 2 ? 120 : Infinity }
}

// ============================================================================
// Meromorphic Functions
// ============================================================================

/**
 * Count the dimension of the space of meromorphic functions with
 * pole divisor bounded by D. By Riemann-Roch:
 *   l(D) = deg(D) - g + 1 + l(K - D)
 * For large deg(D), l(D) = deg(D) - g + 1.
 */
export function riemannRoch(
  genus: number,
  divisorDegree: number
): number {
  if (divisorDegree < 0) return 0
  // For large divisor degree, l(D) = deg(D) - g + 1
  // (since l(K - D) = 0 when deg(D) > deg(K) = 2g - 2)
  const canonicalDegree = 2 * genus - 2
  if (divisorDegree > canonicalDegree) {
    return divisorDegree - genus + 1
  }
  // For smaller degrees, we'd need more info. Use the bound.
  return Math.max(0, divisorDegree - genus + 1)
}

/**
 * Degree of the canonical divisor K.
 */
export function canonicalDivisorDegree(genus: number): number {
  return 2 * genus - 2
}

/**
 * Space of holomorphic differentials has dimension g.
 */
export function holomorphicDifferentialDimension(genus: number): number {
  return genus
}

/**
 * Evaluate a simple meromorphic function on a Riemann surface.
 * Example: on the Riemann sphere, f(z) = (z - a) / (z - b).
 */
export function meromorphicOnSphere(
  zeros: number[],
  poles: number[],
  z: number
): number {
  let numerator = 1
  for (const a of zeros) {
    numerator *= (z - a)
  }
  let denominator = 1
  for (const b of poles) {
    if (Math.abs(z - b) < 1e-14) return Infinity
    denominator *= (z - b)
  }
  return numerator / denominator
}

// ============================================================================
// Weierstrass Points
// ============================================================================

/**
 * Compute the Weierstrass gap sequence for a generic point on a surface of genus g.
 * The gap sequence is {1, 2, ..., g} for a generic point.
 */
export function weierstrassGapSequence(genus: number): number[] {
  if (genus === 0) return []
  return Array.from({ length: genus }, (_, i) => i + 1)
}

/**
 * Check if a given integer is a Weierstrass gap at a generic point.
 */
export function isWeierstrassGap(genus: number, n: number): boolean {
  if (genus === 0) return false  // No gaps on the sphere
  return n >= 1 && n <= genus
}

/**
 * Compute the Weierstrass weight of a point (total number of non-generic gaps).
 * For a generic point, weight = 0.
 */
export function weierstrassWeight(gaps: number[], genus: number): number {
  const genericGaps = weierstrassGapSequence(genus)
  let weight = 0
  for (const gap of gaps) {
    if (!genericGaps.includes(gap)) weight++
  }
  return weight
}

// ============================================================================
// Theorems
// ============================================================================

export function runRiemannSurfacesTheorems(): { name: string; result: boolean }[] {
  const results: { name: string; result: boolean }[] = []

  // 1. Riemann-Hurwitz: w^2 = z(z-1)(z-a) -> hyperelliptic curve
  // This is a double cover (n=2) of the sphere with 4 branch points, each with index 2
  // 2g - 2 = -2*2 + 4*(2-1) = -4 + 4 = 0 -> g = 1 (elliptic curve)
  {
    const g = genusByRiemannHurwitz(2, [2, 2, 2, 2])
    results.push({
      name: 'riemann_hurwitz_elliptic_curve',
      result: g === 1,
    })
  }

  // 2. Riemann-Hurwitz: the Riemann sphere itself
  // Identity map, degree 1, no branch points -> g = 0
  {
    const g = genusByRiemannHurwitz(1, [])
    results.push({
      name: 'riemann_hurwitz_sphere',
      result: g === 0,
    })
  }

  // 3. Riemann-Hurwitz: w^2 = z^5 + 1 (5 branch points, each index 2)
  // 2g - 2 = -2*2 + 5*(2-1) = -4 + 5 = 1 -> g = 1.5? No...
  // Actually for w^2 = polynomial of degree 5, there are branch points at the 5 roots + infinity
  // That's 6 branch points, each of index 2
  // 2g - 2 = -2*2 + 6*(2-1) = -4 + 6 = 2 -> g = 2
  {
    const g = genusByRiemannHurwitz(2, [2, 2, 2, 2, 2, 2])
    results.push({
      name: 'riemann_hurwitz_genus_2',
      result: g === 2,
    })
  }

  // 4. Euler characteristic: tetrahedron
  {
    const g = genusFromEulerCharacteristic(4, 6, 4)
    results.push({
      name: 'euler_tetrahedron_sphere',
      result: g === 0,
    })
  }

  // 5. Euler characteristic: cube
  {
    const g = genusFromEulerCharacteristic(8, 12, 6)
    results.push({
      name: 'euler_cube_sphere',
      result: g === 0,
    })
  }

  // 6. Uniformization
  {
    results.push({
      name: 'uniformization_genus0_sphere',
      result: uniformizationType(0) === 'sphere',
    })
    results.push({
      name: 'uniformization_genus1_plane',
      result: uniformizationType(1) === 'plane',
    })
    results.push({
      name: 'uniformization_genus2_disc',
      result: uniformizationType(2) === 'disc',
    })
  }

  // 7. Universal cover
  {
    const uc0 = universalCover(0)
    const uc1 = universalCover(1)
    const uc2 = universalCover(2)
    results.push({
      name: 'universal_cover_sphere',
      result: uc0.cover === 'sphere' && uc0.groupType === 'trivial',
    })
    results.push({
      name: 'universal_cover_torus',
      result: uc1.cover === 'plane' && uc1.groupType === 'lattice',
    })
    results.push({
      name: 'universal_cover_hyperbolic',
      result: uc2.cover === 'disc' && uc2.groupType === 'fuchsian',
    })
  }

  // 8. Riemann-Roch: on the sphere (g=0)
  {
    // l(D) = deg(D) + 1 for g=0 when deg(D) >= 0
    const l = riemannRoch(0, 3)
    results.push({
      name: 'riemann_roch_sphere_deg3',
      result: l === 4,
    })
  }

  // 9. Riemann-Roch: on a torus (g=1)
  {
    // For g=1, K has degree 0. For D with deg(D) > 0: l(D) = deg(D)
    const l = riemannRoch(1, 3)
    results.push({
      name: 'riemann_roch_torus_deg3',
      result: l === 3,
    })
  }

  // 10. Canonical divisor degree
  {
    results.push({
      name: 'canonical_degree_g0',
      result: canonicalDivisorDegree(0) === -2,
    })
    results.push({
      name: 'canonical_degree_g1',
      result: canonicalDivisorDegree(1) === 0,
    })
    results.push({
      name: 'canonical_degree_g2',
      result: canonicalDivisorDegree(2) === 2,
    })
  }

  // 11. Holomorphic differentials dimension
  {
    results.push({
      name: 'holomorphic_diff_g0',
      result: holomorphicDifferentialDimension(0) === 0,
    })
    results.push({
      name: 'holomorphic_diff_g1',
      result: holomorphicDifferentialDimension(1) === 1,
    })
    results.push({
      name: 'holomorphic_diff_g3',
      result: holomorphicDifferentialDimension(3) === 3,
    })
  }

  // 12. Meromorphic function on sphere
  {
    const f = meromorphicOnSphere([1], [2], 3)
    // f(3) = (3-1)/(3-2) = 2/1 = 2
    results.push({
      name: 'meromorphic_sphere_value',
      result: Math.abs(f - 2) < 1e-10,
    })
  }

  // 13. Weierstrass gaps
  {
    results.push({
      name: 'weierstrass_gaps_g0_empty',
      result: weierstrassGapSequence(0).length === 0,
    })
    results.push({
      name: 'weierstrass_gaps_g1',
      result: weierstrassGapSequence(1).length === 1 && weierstrassGapSequence(1)[0] === 1,
    })
    results.push({
      name: 'weierstrass_gaps_g3',
      result: weierstrassGapSequence(3).length === 3 &&
        weierstrassGapSequence(3)[0] === 1 &&
        weierstrassGapSequence(3)[2] === 3,
    })
  }

  // 14. Algebraic branched cover: w^2 = z
  {
    const cover = algebraicBranchedCover(2, [{ point: 0, multiplicity: 1 }])
    results.push({
      name: 'branched_cover_w2_z_sheets',
      result: cover.sheets === 2,
    })
  }

  // 15. Environment check
  {
    const env = createRiemannSurfacesEnv()
    results.push({
      name: 'env_has_RiemannSurface',
      result: env.has('RiemannSurface'),
    })
    results.push({
      name: 'env_has_BranchedCover',
      result: env.has('BranchedCover'),
    })
    results.push({
      name: 'env_has_Uniformization',
      result: env.has('Uniformization'),
    })
  }

  return results
}
